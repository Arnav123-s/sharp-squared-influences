-- SPDX-License-Identifier: Apache-2.0
import Proof.Tail
import Expansion

/-!
Audit every mathematical source module with the original library attributes
loaded. Expand the same transparent bodies as in Sharp, then follow all
type and proof references, including opaque bodies and recursor rules.
-/
open Lean Elab Command Expansion

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := project env
  unless roots.contains ``Argument.Pole.counted do throwError "missing end of argument"
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut changes := 0
  while !pending.isEmpty do
    let x := pending.back!
    pending := pending.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some ci := env.find? x | throwError "missing {x}"
    if !(checkBase ci) || (Compiler.getImplementedBy? env x).isSome then
      throwError "excluded dependency {x}"
    let zi := update id (strip env) ci
    if !same ci zi then changes := changes+1
    for k in refs zi do pending := pending.push k
  logInfo m!"source roots {roots.size}, logical graph {seen.toList.length}, expanded in {changes}, forbidden 0"
