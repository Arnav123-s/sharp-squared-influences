-- SPDX-License-Identifier: Apache-2.0
import Lean.Replay
import Lean

/-!
The ordinary development is in Proof. It is elaborated with Mathlib. This
module prepares its kernel declarations for replay in a separate environment.

The default-argument annotation reduces to its first argument. Four library
functions have separate compiled implementations. At every occurrence we
insert their logical bodies, instantiated at the occurrence's universes.
No result of executing a compiled implementation enters the replay. An
independent audit of the source environment runs in Proof.Prepare.

The new declarations are kernel checked, including all affected parents.
Ordinary Lean inductive declarations generate their constructors and
recursors again. The replayer checks those for equality with the input.
-/

open Lean Elab Command
namespace Expansion

/-- Include the structure label of a projection as well as its operand. -/
def exprRefs (e : Expr) (start : NameSet := {}) : NameSet := Id.run do
  let mut refs := start
  let mut pending := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !pending.isEmpty do
    let x := pending.back!
    pending := pending.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .const n _ => refs := refs.insert n
    | .proj n _ v =>
      refs := refs.insert n
      pending := pending.push v
    | .mdata _ v => pending := pending.push v
    | .app f a | .forallE _ f a _ | .lam _ f a _ =>
      pending := (pending.push a).push f
    | .letE _ t v b _ =>
      pending := ((pending.push b).push v).push t
    | .sort _ | .lit _ | .bvar _ | .mvar _ | .fvar _ => pure ()
  return refs

def refs (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := exprRefs ci.type
  if let some v := ci.value? true then s := exprRefs v s
  match ci with
  | .recInfo r =>
      for n in r.all do s := s.insert n
      for rule in r.rules do
        s := s.insert rule.ctor
        s := exprRefs rule.rhs s
  | .inductInfo i =>
      for n in i.all ++ i.ctors do s := s.insert n
  | .ctorInfo k => s := s.insert k.induct
  | _ => pure ()
  return s

def update (r : Name → Name) (f : Expr → Expr) (ci : ConstantInfo) : ConstantInfo :=
  let n := r ci.name
  let t := f ci.type
  match ci with
  | .defnInfo a => .defnInfo {a with name := n, type := t, value := f a.value, all := a.all.map r}
  | .thmInfo a => .thmInfo {a with name := n, type := t, value := f a.value, all := a.all.map r}
  | .opaqueInfo a => .opaqueInfo {a with name := n, type := t, value := f a.value, all := a.all.map r}
  | .inductInfo a => .inductInfo {a with name := n, type := t, ctors := a.ctors.map r, all := a.all.map r}
  | .ctorInfo a => .ctorInfo {a with name := n, type := t, induct := r a.induct}
  | .recInfo a =>
    let rules := a.rules.map fun j => {j with ctor := r j.ctor, rhs := f j.rhs}
    .recInfo {a with name := n, type := t, rules, all := a.all.map r}
  | z => z

def fixExpr (subst : Expr → Option Expr) (e : Expr) : Expr := Id.run do
  let mut t := e
  for _ in [:32] do
    let u := t.replace subst
    if t == u then return t
    t := u
  return t

def strip (env : Environment) (e : Expr) : Expr := fixExpr (fun x =>
  if x.isAppOfArity ``autoParam 2 then some x.appFn!.appArg!
  else match x with
  | .const n us =>
    if n == ``Nat.repr || n == ``List.attachWith || n == `List.sublists || n == ``Array.foldlM then
      match env.find? n with
      | some (.defnInfo a) => some (a.value.instantiateLevelParams a.levelParams us)
      | _ => none
    else none
  | _ => none) e

def subst (r : Name → Name) (e : Expr) : Expr := fixExpr (fun x =>
  match x with
  | .const n us => if r n != n then some (.const (r n) us) else none
  | .proj n k b => if r n != n then some (.proj (r n) k b) else none
  | _ => none) e

def same (ci zi : ConstantInfo) : Bool :=
  ci.type == zi.type && ci.value? true == zi.value? true &&
    match ci, zi with
    | .recInfo a, .recInfo b => a.rules == b.rules
    | _, _ => true


def project (env : Environment) : Array Name := Id.run do
  let mut roots := #[]
  for m in env.header.moduleNames do
    if (`Proof : Name).isPrefixOf m || (`FS : Name).isPrefixOf m then
      if let some ix := env.getModuleIdx? m then
        for c in env.header.moduleData[ix]!.constants do
          roots := roots.push c.name
  return roots

def checkBase (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial && (!ci.isAxiom ||
    [`Classical.choice, `Quot.sound, `propext].contains ci.name)

end Expansion
