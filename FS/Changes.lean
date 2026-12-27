-- SPDX-License-Identifier: Apache-2.0
import FS.Examples

/-!
Changes of convention. The probability of x is its integer weight divided by
the mass M. Values are a(x)/r. With common denominator H=(rM)^2, the sign
variance is A/H and the squared-difference influence in direction i is X_i/H.
After multiplication by H² and raising to power A, the proposed comparison
would require (A H)^A ≤ (Σ X_i²)^A 4^(Σ X_i). The strict reverse witnesses
below use positive masses, positive scales and nonconstant functions.
-/

namespace FS.Changes

open FS.Examples

variable {n : Nat}

noncomputable def numeric (f : Cube n → Bool) (x : Cube n) : Nat := if f x then 1 else 0

noncomputable def massVar (w a : Cube n → Nat) : Nat :=
  4 * (vertices w * vertices (fun x => w x * (a x)^2) -
         (vertices (fun x => w x * a x))^2)

noncomputable def massFlip (w a : Cube n → Nat) (i : Fin n) : Nat :=
  vertices w * vertices (fun x =>
    let b := a (flip i x)
    w x * (a x - b + (b - a x))^2)

noncomputable def fails (r : Nat) (w a : Cube n → Nat) : Prop :=
  let A := massVar w a
  let H := (r * vertices w)^2
  let X := massFlip w a
  directions (fun i => (X i)^2) ^ A * 4 ^ directions X < (A * H) ^ A

noncomputable def flat (_ : Cube 1) : Nat := 1

noncomputable def poles (x : Cube 3) : Nat :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

theorem realRangeData :
    (vertices flat, massVar flat (numeric dictator),
      massFlip flat (numeric dictator) 0) = (2,4,4) := rfl

theorem realRange : fails 4 flat (numeric dictator) := by
  change (16 : Nat)^4 * 4^4 < (4 * 64)^4
  decide +kernel

theorem binaryControl : ¬ fails 1 flat (numeric dictator) := by
  change ¬ (16 : Nat)^4 * 4^4 < (4 * 4)^4
  decide +kernel

theorem weightedData :
    (vertices poles, massVar poles (numeric majority),
      directions (massFlip poles (numeric majority))) = (2,4,0) := rfl

theorem twoPointMeasure : fails 1 poles (numeric majority) := by
  change (0 : Nat)^4 * 4^0 < (4 * 4)^4
  decide +kernel

noncomputable def singleSide {m : Nat} (f : Cube m → Bool) (i : Fin m) : Nat :=
  vertices (fun x => if f x && !(f (flip i x)) then 1 else 0)

theorem missingOrientation :
    directions (fun i => (singleSide dictator i)^2) ^ varianceNum dictator *
      4 ^ (2^1 * directions (singleSide dictator)) <
      varianceNum dictator ^ varianceNum dictator := by
  change (1 : Nat)^4 * 4^2 < 4^4
  decide +kernel

noncomputable def tip (x : Cube 6) : Bool := x 0 && x 1 && x 2 && x 3 && x 4 && x 5

theorem exponentData : counts tip = (1,252,24,768) := rfl

set_option exponentiation.threshold 800 in
theorem baseTwoFails :
    squareNum tip ^ varianceNum tip * 2 ^ totalNum tip <
      varianceNum tip ^ varianceNum tip := by
  change (24 : Nat)^252 * 2^768 < 252^252
  decide +kernel

set_option exponentiation.threshold 800 in
theorem baseFourHolds :
    varianceNum tip ^ varianceNum tip <
      squareNum tip ^ varianceNum tip * 4 ^ totalNum tip := by
  change (252 : Nat)^252 < 24^252 * 4^768
  decide +kernel

end FS.Changes
