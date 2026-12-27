-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
Directed flip counts on the binary cube. Each sum builds an assignment by
prepending one coordinate. Both children have unit multiplicity.
-/

namespace FS

noncomputable abbrev Cube (n : Nat) := Fin n → Bool

noncomputable def prepend {n : Nat} (b : Bool) (x : Cube n) : Cube (n + 1) :=
  Fin.cases b x

noncomputable def flip {n : Nat} (i : Fin n) (x : Cube n) : Cube n :=
  fun j => if j.val = i.val then !(x j) else x j

noncomputable def vertices {n : Nat} : (Cube n → Nat) → Nat :=
  Nat.rec (motive := fun j => (Cube j → Nat) → Nat)
    (fun g => g (fun i => Fin.elim0 i))
    (fun _ prev g =>
      prev (fun x => g (prepend false x)) +
      prev (fun x => g (prepend true x))) n

noncomputable def directions {n : Nat} : (Fin n → Nat) → Nat :=
  Nat.rec (motive := fun j => (Fin j → Nat) → Nat)
    (fun _ => 0)
    (fun _ prev g => g 0 + prev (fun i => g i.succ)) n

variable {n : Nat}

noncomputable def ones (f : Cube n → Bool) : Nat :=
  vertices (fun x => if f x then 1 else 0)

noncomputable def crossings (f : Cube n → Bool) (i : Fin n) : Nat :=
  vertices (fun x => if f x = f (flip i x) then 0 else 1)

noncomputable def varianceNum (f : Cube n → Bool) : Nat :=
  4 * ones f * (2 ^ n - ones f)

noncomputable def squareNum (f : Cube n → Bool) : Nat :=
  directions (fun i => (crossings f i)^2)

noncomputable def totalNum (f : Cube n → Bool) : Nat :=
  2 ^ n * directions (crossings f)

end FS
