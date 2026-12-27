-- SPDX-License-Identifier: Apache-2.0
import FS.Model

/-! Small functions with different cut geometries. Each count below reduces in the kernel. -/

namespace FS.Examples

noncomputable def point {n : Nat} (b : Bool) : Cube n := fun _ => b
noncomputable def dictator (x : Cube 1) : Bool := x 0
noncomputable def parity (x : Cube 3) : Bool := (x 0 ^^ x 1) ^^ x 2
noncomputable def corner (x : Cube 3) : Bool := x 0 && x 1 && x 2
noncomputable def uneven (x : Cube 3) : Bool := x 0 || (x 1 && x 2)
noncomputable def majority (x : Cube 3) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

noncomputable def counts {n : Nat} (f : Cube n → Bool) : Nat × Nat × Nat × Nat :=
  (ones f, varianceNum f, squareNum f, totalNum f)

noncomputable def edges (f : Cube 3 → Bool) : Nat × Nat × Nat :=
  (crossings f 0, crossings f 1, crossings f 2)

theorem emptyIndex :
    (counts (fun _ : Cube 0 => false), counts (fun _ : Cube 0 => true)) =
    ((0,0,0,0), (1,0,0,0)) := rfl

theorem singleBit :
    (counts dictator, crossings dictator 0) = ((1,4,4,4),2) := rfl

theorem allCross :
    (counts parity, edges parity) = ((4,64,192,192),(8,8,8)) := rfl

theorem biasedSubcube :
    (counts corner, edges corner) = ((1,28,12,48),(2,2,2)) := rfl

theorem unequalDirections :
    (counts uneven, edges uneven) = ((5,60,44,80),(6,2,2)) := rfl

theorem majorityData :
    (counts majority, edges majority) = ((4,64,48,96),(4,4,4)) := rfl

theorem genuineGap :
    squareNum uneven < varianceNum uneven ∧
    varianceNum uneven ^ varianceNum uneven <
      squareNum uneven ^ varianceNum uneven * 4 ^ totalNum uneven := by
  change 44 < 60 ∧ (60 : Nat)^60 < 44^60 * 4^80
  decide +kernel

theorem nonemptyProblem :
    ∃ f : Cube 3 → Bool, f (point false) ≠ f (point true) ∧
      crossings f 0 > crossings f 1 ∧ crossings f 1 > 0 ∧
      squareNum f < varianceNum f := by
  exact ⟨uneven, by decide +kernel, by decide, by decide, by decide⟩

end FS.Examples
