-- SPDX-License-Identifier: Apache-2.0
import FS.Changes
import Expansion

/-!
Falik and Samorodnitsky, Edge-isoperimetric inequalities and influences,
Conjecture 1.3 (arXiv:math/0512636v1, pages 5 and 9). Build with Lean 4.19.0.
After fetching the pinned Mathlib dependencies, run `lake build`. The build
first elaborates Proof.Tail and checks the closure in Proof.Prepare.

Here the proof is reconstructed using the logical bodies in that separate
environment. The final statement below uses only FS.Model and Lean's basic
types. For N = 2^n let k count the true inputs and let b_i count *endpoints*
where flipping bit i changes the output. Then A = 4k(N−k), W = ∑ b_i², and
J = N ∑ b_i. On a nonconstant function the integer inequality A^A ≤ W^A 4^J
is equivalent to ∑ I_i² ≥ 4 Var(f) exp(−(log 2) ∑ I_i / (2 Var(f))).
Both sides of the integer comparison are one for a constant function.
-/
open Lean Elab Command Expansion

set_option maxHeartbeats 0 in
run_cmd do
  let base ← getEnv
  let env ← importModules #[{module := `Proof.Prepare}] {}
  let targets := project env
  unless targets.contains `Argument.Pole.counted do throwError "missing argument"
  let mut q := targets
  let mut graph : Std.HashMap Name ConstantInfo := {}
  let mut parents : NameMap (Array Name) := {}
  let mut todo := #[]
  let mut i := 0
  while i < q.size do
    let x := q[i]!
    i := i+1
    if graph.contains x then continue
    let some ci := env.find? x | throwError "missing {x}"
    let zi := update id (strip env) ci
    if !(checkBase ci) then
      throwError "disallowed dependency {x}"
    if !same ci zi || !base.contains x then todo := todo.push x
    graph := graph.insert x zi
    for name in refs zi do
      q := q.push name
      parents := parents.insert name (((parents.find? name).getD #[]).push x)
  logInfo m!"graph {graph.size} initial changes {todo.size}"
  i := 0
  let mut changed : NameSet := {}
  while i < todo.size do
    let x := todo[i]!
    i := i+1
    if changed.contains x then continue
    changed := changed.insert x
    todo := todo ++ ((parents.find? x).getD #[])
  let r := fun n => if changed.contains n then (`Logical : Name) ++ n else n
  let mut news : Std.HashMap Name ConstantInfo := {}
  for n in changed do
    let ci := graph[n]!
    if ci.isAxiom then throwError "unexpected base declaration {n}"
    let zi := update r (subst r) ci
    for k in refs zi do
      if changed.contains k then throwError "untranslated {k} referenced in {zi.name}"
    news := news.insert zi.name zi
  logInfo m!"rebuilding {news.size}"
  let clean ← base.replay news
  let mut walk := targets.map r
  let mut ax := #[]
  let mut visited : NameSet := {}
  while !walk.isEmpty do
    let x := walk.back!
    walk := walk.pop
    if visited.contains x then continue
    visited := visited.insert x
    let some ci := clean.find? x | throwError "unresolved {x}"
    if ci.isAxiom then ax := ax.push x
    if !(checkBase ci) || (Compiler.getImplementedBy? clean x).isSome then
      throwError "unacceptable {x}"
    for k in refs ci do walk := walk.push k
  unless graph.size == visited.toList.length do throwError "dependency count changed"
  logInfo m!"checked roots {targets.size}, graph {visited.toList.length}, base {ax}, forbidden 0"
  setEnv clean

namespace FS

local notation "ℕ" => Nat

theorem sharp (n : ℕ) (f : (Fin n → Bool) → Bool) :
    varianceNum f ^ varianceNum f ≤
      squareNum f ^ varianceNum f * 4 ^ totalNum f :=
  Logical.Argument.Pole.counted n f

end FS

#print axioms FS.sharp
#print axioms FS.Examples.emptyIndex
#print axioms FS.Examples.singleBit
#print axioms FS.Examples.allCross
#print axioms FS.Examples.biasedSubcube
#print axioms FS.Examples.unequalDirections
#print axioms FS.Examples.majorityData
#print axioms FS.Examples.genuineGap
#print axioms FS.Examples.nonemptyProblem
#print axioms FS.Changes.realRangeData
#print axioms FS.Changes.realRange
#print axioms FS.Changes.binaryControl
#print axioms FS.Changes.weightedData
#print axioms FS.Changes.twoPointMeasure
#print axioms FS.Changes.missingOrientation
#print axioms FS.Changes.exponentData
#print axioms FS.Changes.baseTwoFails
#print axioms FS.Changes.baseFourHolds
