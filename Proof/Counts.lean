-- SPDX-License-Identifier: Apache-2.0
import FS.Changes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
The edge convention, the variance recursion, and the logarithmic cost.
A bound on the sum of the gains in B implies the claimed count inequality.
Both counts and real averages use the full, uniformly weighted binary cube.
-/

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable abbrev Event (n : ℕ) := Cube n → Bool

noncomputable def split : Bool × Cube n ≃ Cube (n+1) where
  toFun y := FS.prepend y.1 y.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨b,x⟩; simp [FS.prepend]
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [FS.prepend]

theorem vertices_eq (g : Cube n → ℕ) : vertices g = ∑ x, g x := by
  induction n with
  | zero =>
    change g (fun i : Fin 0 => Fin.elim0 i) = ∑ x, g x
    rw [Fintype.sum_unique]
    congr 1
  | succ n ih =>
    change vertices (fun x => g (prepend false x)) +
      vertices (fun x => g (prepend true x)) = _
    rw [ih, ih, ← split.sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

theorem directions_eq (g : Fin n → ℕ) : directions g = ∑ i, g i := by
  induction n with
  | zero => simp [directions]
  | succ n ih =>
    change g 0 + directions (fun i => g i.succ) = _
    rw [ih, Fin.sum_univ_succ]

noncomputable def bit (a : Bool) : ℝ := if a then 1 else 0
noncomputable def mean (g : Cube n → ℝ) : ℝ := (∑ x, g x) / 2^n
noncomputable def prob (f : Event n) : ℝ := mean (fun x => bit (f x))
noncomputable def bdry (f : Event n) (i : Fin n) : Event n :=
  fun x => if f x = f (flip i x) then false else true
noncomputable def infl (f : Event n) (i : Fin n) : ℝ := prob (bdry f i)
noncomputable def variance (f : Event n) : ℝ := 4 * prob f * (1 - prob f)
noncomputable def squares (f : Event n) : ℝ := ∑ i, infl f i ^ 2
noncomputable def total (f : Event n) : ℝ := ∑ i, infl f i

theorem count_prob (f : Event n) : prob f = (ones f : ℝ) / 2^n := by
  simp [prob, mean, bit, ones, vertices_eq, Nat.cast_sum]

theorem count_infl (f : Event n) (i : Fin n) :
    infl f i = (crossings f i : ℝ) / 2^n := by
  simp [infl, prob, mean, bit, bdry, crossings, vertices_eq, Nat.cast_sum, apply_ite]

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, Fintype.card_fun]

theorem max_ones (f : Event n) : ones f ≤ 2^n := by
  rw [ones, vertices_eq]
  calc
    _ ≤ ∑ _x : Cube n, 1 := Finset.sum_le_sum (by intros; split <;> simp)
    _ = _ := by simp [card_cube]

theorem prob_mem (f : Event n) : prob f ∈ Set.Icc (0:ℝ) 1 := by
  rw [count_prob]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
    (by rw [one_mul]; exact_mod_cast max_ones f)⟩

theorem count_variance (f : Event n) : variance f = (varianceNum f : ℝ) / (2^n : ℝ)^2 := by
  rw [variance, count_prob, varianceNum, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (max_ones f)]
  push_cast
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hp]
  ring_nf
  simp

theorem count_squares (f : Event n) : squares f = (squareNum f : ℝ) / (2^n : ℝ)^2 := by
  simp only [squares, count_infl, div_pow, squareNum, directions_eq, Nat.cast_sum, Nat.cast_pow,
    div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul]

theorem count_total (f : Event n) : total f = (totalNum f : ℝ) / (2^n : ℝ)^2 := by
  rw [total, totalNum, directions_eq, Nat.cast_mul, Nat.cast_sum]
  simp only [count_infl, div_eq_mul_inv, ← Finset.sum_mul]
  push_cast
  have hp : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hp]
  ring

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def put (i : Fin n) (a : Bool) (x : Cube n) : Cube n :=
  fun k => if k = i then a else x k

noncomputable def sectionAt (f : Event n) (i : Fin n) (a : Bool) : Event n :=
  fun x => f (put i a x)

theorem flip_at (i : Fin n) (x : Cube n) :
    flip i x = put i (!(x i)) x := by
  funext j
  by_cases t : j = i
  · subst j
    simp [FS.flip, put]
  · have q : j.val ≠ i.val := fun u => t (Fin.ext u)
    simp [FS.flip, put, t, q]

theorem put_self (i : Fin n) (x : Cube n) :
    put i (x i) x = x := by
  funext j
  by_cases q : j = i <;> simp [put, q]

theorem twice (i : Fin n) (x : Cube n) :
    flip i (flip i x) = x := by
  funext j
  by_cases q : j.val = i.val <;> simp [FS.flip, q]

noncomputable def flipE (i : Fin n) : Cube n ≃ Cube n :=
  ⟨flip i, flip i, twice i, twice i⟩

theorem avg_flip (i : Fin n) (g : Cube n → ℝ) :
    mean (fun x => g (flip i x)) = mean g := by
  unfold mean
  exact congrArg (fun z : ℝ => z / 2^n) ((flipE i).sum_comp g)

theorem mean_add (u v : Cube n → ℝ) :
    mean (fun x => u x + v x) = mean u + mean v := by
  simp [mean, sum_add_distrib, add_div]

theorem mean_sub (u v : Cube n → ℝ) :
    mean (fun x => u x - v x) = mean u - mean v := by
  simp [mean, sum_sub_distrib, sub_div]

theorem mean_le (u v : Cube n → ℝ) (h : ∀ x, u x ≤ v x) :
    mean u ≤ mean v :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem half_sum (f : Event n) (i : Fin n) :
    prob (sectionAt f i true) + prob (sectionAt f i false) = 2 * prob f := by
  have a : (fun x => bit (sectionAt f i true x) + bit (sectionAt f i false x)) =
      (fun x => bit (f x) + bit (f (flip i x))) := by
    funext x
    have h := put_self i x
    rw [flip_at]
    cases t : x i <;> rw [t] at h <;> simp [sectionAt, h, add_comm]
  unfold prob
  rw [← mean_add, a, mean_add, avg_flip i (fun x => bit (f x)), two_mul]

theorem put_flip (i j : Fin n) (h : j ≠ i) (a : Bool) (x : Cube n) :
    put i a (flip j x) = flip j (put i a x) := by
  funext k
  by_cases t : k = i
  · subst k
    have y : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [put, FS.flip, y]
  · simp [put, FS.flip, t]

theorem bdry_section (f : Event n) (i j : Fin n) (h : j ≠ i) (a : Bool) :
    bdry (sectionAt f i a) j = sectionAt (bdry f j) i a := by
  funext x
  simp [bdry, sectionAt, put_flip i j h]

theorem jump_bound (f : Event n) (i : Fin n) :
    |prob (sectionAt f i true) - prob (sectionAt f i false)| ≤ infl f i := by
  have h (x : Cube n) :
      |bit (sectionAt f i true x) - bit (sectionAt f i false x)| ≤ bit (bdry f i x) := by
    have hx := put_self i x
    rw [bdry, flip_at]
    cases t : x i <;> rw [t] at hx <;>
      simp only [sectionAt, Bool.not_true, Bool.not_false, hx] <;>
      cases f x <;> cases f (put i false x) <;> cases f (put i true x) <;>
      norm_num [bit]
  rw [infl, prob, prob, prob, ← mean_sub]
  refine abs_le.mpr ⟨?_, mean_le _ _ (fun x => (abs_le.mp (h x)).2)⟩
  rw [neg_le]
  have neg (u : Cube n → ℝ) : -mean u = mean (fun x => -u x) := by
    simp [mean, sum_neg_distrib, neg_div]
  rw [neg]
  exact mean_le _ _ (fun x => neg_le.mp (abs_le.mp (h x)).1)

theorem variance_step (f : Event n) (i : Fin n) :
    variance f ≤ infl f i ^ 2 +
      (variance (sectionAt f i true) + variance (sectionAt f i false))/2 := by
  have d := jump_bound f i
  have t := sq_le_sq.mpr (d.trans (le_abs_self _))
  have r := half_sum f i
  unfold variance
  rw [show prob f = (prob (sectionAt f i true) + prob (sectionAt f i false))/2 by linarith]
  linarith only [t]

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def On (S : Finset (Fin n)) (f : Event n) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem On.smaller {f : Event n} {S : Finset (Fin n)} (h : On S f)
    (i : Fin n) (b : Bool) : On (S.erase i) (sectionAt f i b) := by
  intro x y he
  apply h
  intro j hj
  by_cases u : j = i
  · simp [put, u]
  · simp [put, u, he j (mem_erase.mpr ⟨u,hj⟩)]

theorem prob_const (b : Bool) : prob (fun _ : Cube n => b) = bit b := by
  have h2 : (2:ℝ)^n ≠ 0 := by positivity
  rw [prob, mean, sum_const, card_univ, card_cube, nsmul_eq_mul]
  push_cast
  field_simp

theorem zero_variance {f : Event n} (h : On ∅ f) : variance f = 0 := by
  let y : Cube n := fun _ => false
  have eq : f = (fun _ => f y) := funext fun x => h x y (by simp)
  calc
    variance f = variance (fun _ => f y) := congrArg variance eq
    _ = 0 := by rw [variance, prob_const]; cases f y <;> norm_num [bit]

theorem exchange (S : Finset (Fin n)) (a : Fin n → Fin n → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, a i j) = ∑ j ∈ S, ∑ i ∈ S.erase j, a i j := by
  calc
    _ = ∑ i ∈ S, ((∑ j ∈ S, a i j) - a i i) :=
      sum_congr rfl fun i hi => sum_erase_eq_sub hi
    _ = ∑ j ∈ S, ((∑ i ∈ S, a i j) - a j j) := by
      simp only [sum_sub_distrib]
      rw [Finset.sum_comm]
    _ = _ := sum_congr rfl fun j hj => (sum_erase_eq_sub hj).symm

noncomputable def gain (B : ℝ → ℝ) (f : Event n) (i : Fin n) : ℝ :=
  (B (prob (sectionAt f i true)) + B (prob (sectionAt f i false)))/2 - B (prob f)

noncomputable def LocalBound (B : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)) (f : Event n), (∑ i ∈ S, gain B f i) ≤ B (prob f) - prob f ^ 2

theorem row (B : ℝ → ℝ) (f : Event n) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ S)
    (h : ∀ b, variance (sectionAt f i b) ≤
      ∑ j ∈ S.erase i, B (infl (sectionAt f i b) j)) :
    variance f - ∑ j ∈ S, B (infl f j) ≤
      infl f i ^ 2 - B (infl f i) + ∑ j ∈ S.erase i, gain B (bdry f j) i := by
  have hg : (∑ j ∈ S.erase i, gain B (bdry f j) i) =
    ∑ j ∈ S.erase i, ((B (infl (sectionAt f i true) j) +
      B (infl (sectionAt f i false) j))/2 - B (infl f j)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    simp only [infl, gain, bdry_section f i j hj']
  rw [hg, sum_sub_distrib]
  have el : (∑ j ∈ S.erase i, (B (infl (sectionAt f i true) j) +
      B (infl (sectionAt f i false) j))/2) =
      ((∑ j ∈ S.erase i, B (infl (sectionAt f i true) j)) +
      ∑ j ∈ S.erase i, B (infl (sectionAt f i false) j))/2 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [el, sum_erase_eq_sub (f := fun j => B (infl f j)) hi]
  linarith only [variance_step f i, h true, h false]

theorem transfer (B : ℝ → ℝ) (loc : LocalBound B n)
    (S : Finset (Fin n)) (f : Event n) (hs : On S f) :
    variance f ≤ ∑ j ∈ S, B (infl f j) := by
  induction S using Finset.strongInductionOn generalizing f
  · rename_i S ih
    by_cases e : S = ∅
    · subst S
      rw [zero_variance hs, sum_empty]
    have hn : (0:ℝ) < S.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have rr (i : Fin n) (hi : i ∈ S) := row B f S i hi
      (fun b => ih _ (erase_ssubset hi) _ (hs.smaller i b))
    have bound := sum_le_sum rr
    rw [sum_const, nsmul_eq_mul, sum_add_distrib,
      exchange S (fun i j => gain B (bdry f j) i), ← sum_add_distrib] at bound
    have neg : (∑ j ∈ S, (infl f j ^ 2 - B (infl f j) +
        ∑ i ∈ S.erase j, gain B (bdry f j) i)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      have u := loc (S.erase j) (bdry f j)
      unfold infl
      linarith only [u]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (bound.trans neg) hn)

theorem variance_profile (B : ℝ → ℝ) (loc : LocalBound B n) (f : Event n) :
    variance f ≤ ∑ i, B (infl f i) :=
  transfer B loc univ f (fun _ _ e => congrArg f (funext fun i => e i (mem_univ i)))

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def logTwo : ℝ := Real.log 2
theorem logTwo_pos : 0 < logTwo := Real.log_pos (by norm_num)

noncomputable def B (x : ℝ) : ℝ := (2*x-x^2)*logTwo / Real.log (2/x)

theorem B_zero : B 0 = 0 := by simp [B]

theorem logtwo_le {x : ℝ} (a : 0 < x) (b : x ≤ 1) :
    logTwo ≤ Real.log (2/x) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ a]
  linarith

theorem B_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ B x ∧ B x ≤ 2*x := by
  rcases hx with ⟨a,b⟩
  rcases a.eq_or_lt with h|h
  · rw [← h, B_zero]; norm_num
  have h1 := logtwo_le h b
  have h2 := logTwo_pos.trans_le h1
  constructor
  · exact div_nonneg (mul_nonneg (by nlinarith) logTwo_pos.le) h2.le
  · rw [B, div_le_iff₀ h2]
    exact (mul_le_mul_of_nonneg_right (sub_le_self (2*x) (sq_nonneg _)) logTwo_pos.le).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem log_cost {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 < y) :
    B x * (1 + Real.log y) ≤ x * (2*logTwo) + y * x^2 := by
  obtain ⟨h0,h1⟩ := B_bounds hx
  rcases hx.1.eq_or_lt with he|hp
  · rw [← he, B_zero]; norm_num
  have hd := logTwo_pos.trans_le (logtwo_le hp hx.2)
  have eq : B x * Real.log (2/x) = (2*x-x^2)*logTwo :=
    div_mul_cancel₀ _ hd.ne'
  have hc : Real.log y = Real.log (2/x) + Real.log (y*x/2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < y*x/2 by positivity)) h0
  have h₃ := mul_le_mul_of_nonneg_right h1 (show 0 ≤ y*x/2 by positivity)
  rw [hc]
  linarith only [h₂,h₃,eq,mul_nonneg (sq_nonneg x) logTwo_pos.le]

theorem weighted_log (f : Event n) {y : ℝ} (hy : 0 < y) :
    (∑ i, B (infl f i)) * (1+Real.log y) ≤ total f * (2*logTwo) + y * squares f := by
  rw [squares,total,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => log_cost (prob_mem (bdry f i)) hy

theorem pos_squares (f : Event n)
    (prof : variance f ≤ ∑ i, B (infl f i)) (hv : 0 < variance f) : 0 < squares f := by
  have h : 0 ≤ squares f := sum_nonneg fun _ _ => sq_nonneg _
  by_contra! bad
  have eq := h.antisymm' bad
  unfold squares at eq
  have he := (sum_eq_zero_iff_of_nonneg fun (i : Fin n) _ => sq_nonneg (infl f i)).mp eq
  have hsum : ∑ i, B (infl f i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [sq_eq_zero_iff.mp (he i hi), B_zero]
  exact (hv.trans_le prof).ne' hsum

theorem log_result (f : Event n)
    (prof : variance f ≤ ∑ i, B (infl f i)) (h : squares f < variance f) :
    variance f * Real.log (variance f / squares f) ≤ total f * (2 * logTwo) := by
  have hv : 0 < variance f := lt_of_le_of_lt (sum_nonneg fun _ _ => sq_nonneg _) h
  have hs := pos_squares f prof hv
  have hy : 0 < variance f / squares f := div_pos hv hs
  have hlog := Real.log_nonneg ((one_le_div hs).mpr h.le)
  have d := (mul_le_mul_of_nonneg_right prof (by linarith : 0 ≤ 1 +
    Real.log (variance f / squares f))).trans (weighted_log f hy)
  rw [div_mul_cancel₀ _ hs.ne'] at d
  linarith only [d]

theorem to_counts (f : Event n) (prof : variance f ≤ ∑ i, B (infl f i))
    (h : squareNum f < varianceNum f) :
    0 < squareNum f ∧
    (varianceNum f : ℝ) * Real.log ((varianceNum f : ℝ) / squareNum f) ≤
      totalNum f * Real.log 4 := by
  have h2 : (0:ℝ) < (2^n : ℝ)^2 := by positivity
  have q : squares f < variance f := by
    rw [count_squares, count_variance]
    exact (div_lt_div_iff_of_pos_right h2).mpr (by exact_mod_cast h)
  have hv : 0 < variance f := lt_of_le_of_lt (sum_nonneg fun _ _ => sq_nonneg _) q
  have s := pos_squares f prof hv
  have p := log_result f prof q
  rw [count_squares] at s
  rw [count_variance,count_squares,count_total,div_div_div_cancel_right₀ h2.ne',
    div_mul_eq_mul_div,div_mul_eq_mul_div] at p
  have z : Real.log 4 = 2 * logTwo := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num), two_mul]
    rfl
  rw [z]
  exact ⟨by exact_mod_cast (div_pos_iff_of_pos_right h2).mp s, (div_le_div_iff_of_pos_right h2).mp p⟩

theorem exp_counts (a w j : ℕ) (hw : 0 < w) (ha : 0 < a)
    (h : (a:ℝ) * Real.log ((a:ℝ)/w) ≤ (j:ℝ)*Real.log 4) :
    a^a ≤ w^a * 4^j := by
  have wa : (0:ℝ) < w := by exact_mod_cast hw
  have aa : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (a:ℝ)^a ≤ (w:ℝ)^a * (4:ℝ)^j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    rw [Real.log_div aa.ne' wa.ne'] at h
    linarith only [h]
  exact_mod_cast h'

theorem from_local (loc : LocalBound B n) (f : Event n) :
    varianceNum f ^ varianceNum f ≤ squareNum f ^ varianceNum f * 4 ^ totalNum f := by
  rcases le_or_gt (varianceNum f) (squareNum f) with h|h
  · exact (Nat.pow_le_pow_left h _).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 4 ^ totalNum f))
  · obtain ⟨hw,e⟩ := to_counts f (variance_profile B loc f) h
    exact exp_counts _ _ _ hw (hw.trans h) e

end Argument
end
