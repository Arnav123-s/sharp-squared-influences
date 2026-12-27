-- SPDX-License-Identifier: Apache-2.0
import Proof.Counts

/-!
Conditional biases. For an event of probability p and a set of remaining
directions, the sum of the charges K(−log p, xᵢ) is at most −log p.
The proof conditions on a direction of largest bias. Split is the two-child
comparison needed for the induction. Pays bounds the gain in B.
-/

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def moment (f : Event n) (i : Fin n) : ℝ :=
  (prob (sectionAt f i true) - prob (sectionAt f i false))/2

noncomputable def bias (f : Event n) (i : Fin n) : ℝ := |moment f i| / prob f

theorem prob_pair (f : Event n) (i : Fin n) :
    prob (sectionAt f i true) = prob f + moment f i ∧
    prob (sectionAt f i false) = prob f - moment f i := by
  unfold moment
  constructor <;> linarith only [half_sum f i]

theorem moment_bound (f : Event n) (i : Fin n) :
    |moment f i| ≤ prob f := by
  rw [abs_le]
  obtain ⟨a,b⟩ := prob_pair f i
  constructor
  · linarith only [a, (prob_mem (sectionAt f i true)).1]
  · linarith only [b, (prob_mem (sectionAt f i false)).1]

theorem bias_bound (f : Event n) (i : Fin n) : bias f i ∈ Set.Icc (0:ℝ) 1 := by
  have h := (prob_mem f).1
  refine ⟨div_nonneg (abs_nonneg _) h, ?_⟩
  rcases h.eq_or_lt with t|t
  · simp [bias, ← t]
  · rw [bias, div_le_iff₀ t, one_mul]; exact moment_bound _ _

theorem abs_moment (f : Event n) (i : Fin n) :
    |moment f i| = prob f * bias f i := by
  rcases (prob_mem f).1.eq_or_lt with t|t
  · rw [← t,zero_mul]
    exact le_antisymm ((moment_bound f i).trans_eq t.symm) (abs_nonneg _)
  · rw [bias, mul_div_cancel₀ _ t.ne']

theorem flip_section (f : Event n) (i : Fin n) (b : Bool) :
    prob (sectionAt f i b) + prob (sectionAt f i (!b)) = 2 * prob f := by
  cases b
  · rw [Bool.not_false, add_comm]; exact half_sum _ _
  · exact half_sum _ _

theorem orient (f : Event n) (i : Fin n) :
    ∃ b, prob (sectionAt f i b) = prob f * (1 + bias f i) ∧
      prob (sectionAt f i (!b)) = prob f * (1 - bias f i) := by
  obtain ⟨r,s⟩ := prob_pair f i
  have t := abs_moment f i
  rcases le_total 0 (moment f i) with a|a
  · rw [abs_of_nonneg a] at t
    refine ⟨true,?_,?_⟩
    · linarith only [r,t]
    · rw [Bool.not_true]; linarith only [s,t]
  · rw [abs_of_nonpos a] at t
    refine ⟨false,?_,?_⟩
    · linarith only [s,t]
    · rw [Bool.not_false]; linarith only [r,t]

theorem restrict_pair (f : Event n) (i j : Fin n) (h : j ≠ i) (a b : Bool) :
    sectionAt (sectionAt f i a) j b = sectionAt (sectionAt f j b) i a := by
  funext x
  apply congrArg f
  funext k
  by_cases t : k = j
  · simp [put,t,h]
  · simp [put,t]

theorem moment_avg (f : Event n) (i j : Fin n) (h : j ≠ i) (a : Bool) :
    moment (sectionAt f i a) j + moment (sectionAt f i (!a)) j = 2 * moment f j := by
  simp only [moment, restrict_pair f i j h]
  linarith only [flip_section (sectionAt f j true) i a, flip_section (sectionAt f j false) i a]

theorem mixed_bias (f : Event n) (i j : Fin n) (h : j ≠ i) (a : Bool)
    (hp : 0 < prob f) (hx : prob (sectionAt f i a) = prob f * (1 + bias f i))
    (hy : prob (sectionAt f i (!a)) = prob f * (1 - bias f i)) :
    bias f j ≤ (1 + bias f i)/2 * bias (sectionAt f i a) j +
      (1 - bias f i)/2 * bias (sectionAt f i (!a)) j := by
  have u := abs_add_le (moment (sectionAt f i a) j) (moment (sectionAt f i (!a)) j)
  rw [moment_avg f i j h a, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_moment, abs_moment, abs_moment, hx, hy] at u
  apply le_of_mul_le_mul_left _ hp
  linarith only [u]

theorem moment_energy (S : Finset (Fin n)) (f : Event n) :
    (∑ i ∈ S, moment f i ^ 2) ≤ prob f * (1 - prob f) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [sum_empty]
    exact mul_nonneg (prob_mem f).1 (sub_nonneg.mpr (prob_mem f).2)
  | @insert i S hi ih =>
    rw [sum_insert hi]
    have hp : (∑ j ∈ S, moment f j ^ 2) ≤
        ∑ j ∈ S, (moment (sectionAt f i true) j ^ 2 +
        moment (sectionAt f i false) j ^ 2) * (1/2) := by
      refine sum_le_sum fun j hj => ?_
      have d : j ≠ i := fun e => hi (e ▸ hj)
      have v := moment_avg f i j d true
      rw [Bool.not_true] at v
      rw [show moment f j = (moment (sectionAt f i true) j +
          moment (sectionAt f i false) j)/2 by linarith only [v]]
      linarith only [sq_nonneg (moment (sectionAt f i true) j - moment (sectionAt f i false) j)]
    rw [← sum_mul, sum_add_distrib] at hp
    have z := add_le_add (ih (sectionAt f i true)) (ih (sectionAt f i false))
    rw [(prob_pair f i).1, (prob_pair f i).2] at z
    linarith only [z,hp]

theorem bias_energy (S : Finset (Fin n)) (f : Event n) (hp : 0 < prob f) :
    (∑ i ∈ S, bias f i ^ 2) ≤ (1 - prob f) / prob f := by
  have u := moment_energy S f
  have m (i : Fin n) : moment f i ^ 2 = prob f ^ 2 * bias f i ^ 2 := by
    rw [← mul_pow, ← abs_moment, sq_abs]
  simp only [m, ← mul_sum] at u
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [u]

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def rate (p : ℝ) := -Real.log p

theorem rate_zero : rate 0 = 0 := by simp [rate]

theorem rate_nonneg {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ rate p := by
  rcases h.1.eq_or_lt with r|r
  · simp [← r, rate_zero]
  · exact neg_nonneg.mpr (by simpa using Real.log_le_log r h.2)

theorem rate_pos {p : ℝ} (u : 0 < p) (v : p < 1) : 0 < rate p := by
  exact neg_pos.mpr (Real.log_neg u v)

theorem log_half : 1/2 ≤ logTwo := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at a
  unfold logTwo
  linarith

theorem below_B {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) : p^2 ≤ B p := by
  obtain ⟨v,w⟩ := h
  rcases v.eq_or_lt with t|t
  · simp [← t, B_zero]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr t)
  rw [Real.log_inv] at a
  have k := mul_le_mul_of_nonneg_left a v
  rw [mul_sub, mul_inv_cancel₀ t.ne',mul_one] at k
  have l := mul_le_mul_of_nonneg_left log_half (sub_nonneg.mpr w)
  have m := logTwo_pos.trans_le (logtwo_le t w)
  rw [B, le_div_iff₀ m, Real.log_div (by norm_num) t.ne', ← show logTwo = Real.log 2 from rfl]
  linarith only [mul_le_mul_of_nonneg_left k v, mul_le_mul_of_nonneg_left l v]

theorem chord {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x * logTwo ≤ Real.log (1+x) := by
  obtain ⟨u,v⟩ := hx
  have hn : 0 < 1+x := by linarith
  have a := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<2) hn)
  have c := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1) hn)
  rw [Real.log_div (by norm_num) hn.ne'] at a c
  rw [Real.log_one] at c
  have t := add_le_add (mul_le_mul_of_nonneg_left a u)
    (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr v))
  have eq : x*(2/(1+x)-1)+(1-x)*(1/(1+x)-1)=0 := by
    field_simp
    ring
  unfold logTwo
  linarith only [eq,t]

theorem dense_cost {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1) :
    (1-p)/p * logTwo ≤ rate p := by
  have a : 0 < p := by linarith
  have b := chord (x := (1-p)/p) ⟨div_nonneg (sub_nonneg.mpr hu) a.le,
    (div_le_iff₀ a).mpr (by linarith)⟩
  rw [show 1 + (1-p)/p = p⁻¹ by field_simp, Real.log_inv] at b
  exact b

structure Shape (K : ℝ → ℝ → ℝ) : Prop where
  zero (L : ℝ) (h : 0 ≤ L) : K L 0 = 0
  upper (L x : ℝ) (h : 0 ≤ L) (t : x ∈ Set.Icc (0:ℝ) 1) : K L x ≤ x^2 * logTwo
  mono (L x y : ℝ) (h : 0 ≤ L) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ 1) : K L x ≤ K L y

noncomputable def spent (K : ℝ → ℝ → ℝ) (S : Finset (Fin n)) (f : Event n) : ℝ :=
  ∑ i ∈ S, K (rate (prob f)) (bias f i)

theorem dense {K : ℝ → ℝ → ℝ} (s : Shape K)
    (S : Finset (Fin n)) (f : Event n) (h : 1/2 ≤ prob f) :
    spent K S f ≤ rate (prob f) := by
  have a := prob_mem f
  calc
    _ ≤ ∑ i ∈ S, (bias f i ^ 2 * logTwo) :=
      sum_le_sum fun i _ => s.upper _ _ (rate_nonneg a) (bias_bound f i)
    _ = (∑ i ∈ S, bias f i ^ 2) * logTwo := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (bias_energy S f (by linarith)) logTwo_pos.le).trans (dense_cost h a.2)

theorem spent_empty {K : ℝ → ℝ → ℝ} (s : Shape K) (S : Finset (Fin n))
    (f : Event n) (h : prob f = 0) : spent K S f ≤ rate (prob f) := by
  have e : ∀ i, bias f i = 0 := fun i => by simp [bias,h]
  simp [spent,h,e,rate_zero,s.zero 0 (le_refl _)]

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def Split (K : ℝ → ℝ → ℝ) (p d : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    K (rate p) d + a * rate (p*(1+d)) + b * rate (p*(1-d)) ≤ rate p ∧
    ∀ v w : ℝ, v ∈ Set.Icc (0:ℝ) 1 → w ∈ Set.Icc (0:ℝ) 1 →
      (1+d)/2*v + (1-d)/2*w ≤ d →
      K (rate p) ((1+d)/2*v + (1-d)/2*w) ≤
        a*K (rate (p*(1+d))) v + b*K (rate (p*(1-d))) w

theorem contract {u v m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (h : m ≤ u + v) : ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ u*t + v*t = m := by
  rcases (add_nonneg hu hv).eq_or_lt with x|x
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by linarith⟩
  · refine ⟨m/(u+v), ⟨div_nonneg hm x.le,(div_le_iff₀ x).mpr (by simpa using h)⟩,?_⟩
    rw [← add_mul, mul_div_cancel₀ _ x.ne']

theorem smaller_cost {K : ℝ → ℝ → ℝ} (s : Shape K) {p d a b m v w : ℝ}
    (hp : 0 < p) (hu : p < 1/2) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ v w : ℝ, v ∈ Set.Icc (0:ℝ) 1 → w ∈ Set.Icc (0:ℝ) 1 →
      (1+d)/2*v + (1-d)/2*w ≤ d →
      K (rate p) ((1+d)/2*v + (1-d)/2*w) ≤
        a*K (rate (p*(1+d))) v + b*K (rate (p*(1-d))) w)
    (hm : 0 ≤ m) (hmd : m ≤ d)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (h : m ≤ (1+d)/2*v + (1-d)/2*w) :
    K (rate p) m ≤ a*K (rate (p*(1+d))) v + b*K (rate (p*(1-d))) w := by
  obtain ⟨d0,d1⟩ := hd
  have pd : p * (1+d) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have md : p * (1-d) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hp.le (by linarith), by nlinarith⟩
  obtain ⟨t,⟨t0,t1⟩,eq⟩ := contract (mul_nonneg (by positivity) hv.1)
    (mul_nonneg (by linarith) hw.1) hm h
  have tv := mul_le_of_le_one_right hv.1 t1
  have tw := mul_le_of_le_one_right hw.1 t1
  rw [mul_assoc,mul_assoc ((1-d)/2)] at eq
  have z := hs (v*t) (w*t) ⟨mul_nonneg hv.1 t0,tv.trans hv.2⟩
    ⟨mul_nonneg hw.1 t0,tw.trans hw.2⟩ (eq.trans_le hmd)
  rw [eq] at z
  exact z.trans (add_le_add
    (mul_le_mul_of_nonneg_left (s.mono _ _ _ (rate_nonneg pd) (mul_nonneg hv.1 t0) tv hv.2) ha)
    (mul_le_mul_of_nonneg_left (s.mono _ _ _ (rate_nonneg md) (mul_nonneg hw.1 t0) tw hw.2) hb))

theorem split_step {K : ℝ → ℝ → ℝ} (s : Shape K)
    (S : Finset (Fin n)) (f : Event n) (i : Fin n) (hi : i ∈ S)
    (hp : 0 < prob f) (hu : prob f < 1/2)
    (maxi : ∀ j ∈ S, bias f j ≤ bias f i)
    (br : Split K (prob f) (bias f i))
    (ih : ∀ g, spent K (S.erase i) g ≤ rate (prob g)) :
    spent K S f ≤ rate (prob f) := by
  obtain ⟨a,b,ha,hb,hc,hs⟩ := br
  obtain ⟨u,r,t⟩ := orient f i
  have loc (j : Fin n) (hj : j ∈ S.erase i) :
      K (rate (prob f)) (bias f j) ≤
        a*K (rate (prob (sectionAt f i u))) (bias (sectionAt f i u) j) +
        b*K (rate (prob (sectionAt f i (!u)))) (bias (sectionAt f i (!u)) j) := by
    obtain ⟨hji,hj'⟩ := mem_erase.mp hj
    rw [r,t]
    exact smaller_cost s hp hu (bias_bound f i) ha hb hs (bias_bound f j).1
      (maxi j hj') (bias_bound _ _) (bias_bound _ _) (mixed_bias f i j hji u hp r t)
  have y := sum_le_sum loc
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at y
  have z := y.trans (add_le_add (mul_le_mul_of_nonneg_left (ih (sectionAt f i u)) ha)
    (mul_le_mul_of_nonneg_left (ih (sectionAt f i (!u))) hb))
  rw [r,t] at z
  rw [spent, ← sum_erase_add _ _ hi]
  linarith only [z,hc]

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def Pays (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ p x : ℝ, 0 < p → p < 1 → x ∈ Set.Icc (0:ℝ) 1 → p*(1+x) ≤ 1 →
    rate p * ((B (p*(1+x)) + B (p*(1-x)))/2 - B p) ≤ (B p - p^2)*K (rate p) x

noncomputable def SplitRange (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ p d : ℝ, 0 < p → p < 1/2 → 0 < d → d ≤ 1 → Split K p d

theorem account {K : ℝ → ℝ → ℝ} (s : Shape K) (r : SplitRange K)
    (S : Finset (Fin n)) (f : Event n) : spent K S f ≤ rate (prob f) := by
  induction S using Finset.strongInductionOn generalizing f
  · rename_i S ih
    have hp := prob_mem f
    by_cases h : S = ∅
    · simp [spent,h,rate_nonneg hp]
    rcases hp.1.eq_or_lt with he|he
    · exact spent_empty s S f he.symm
    rcases lt_or_ge (prob f) (1/2) with d|d
    · obtain ⟨i,hi,largest⟩ := S.exists_max_image (bias f) (nonempty_iff_ne_empty.mpr h)
      rcases (bias_bound f i).1.eq_or_lt with e|e
      · have hz : spent K S f = 0 := by
          apply sum_eq_zero
          intro j hj
          have v := (bias_bound f j).1.antisymm' ((largest j hj).trans_eq e.symm)
          rw [v,s.zero _ (rate_nonneg hp)]
        rw [hz]; exact rate_nonneg hp
      exact split_step s S f i hi he d largest (r _ _ he d e (bias_bound _ _).2)
        (ih _ (erase_ssubset hi))
    · exact dense s S f d

theorem gain_edge (f : Event n) (i : Fin n) (h : prob f = 0 ∨ prob f = 1) :
    gain B f i = 0 := by
  have k := half_sum f i
  have u := prob_mem (sectionAt f i true)
  have w := prob_mem (sectionAt f i false)
  have a : prob (sectionAt f i true) = prob f := by
    rcases h with e|e <;> linarith only [k,u.1,u.2,w.1,w.2,e]
  have b : prob (sectionAt f i false) = prob f := by linarith only [k,a]
  rw [gain,a,b]
  ring

theorem pay_gain {K : ℝ → ℝ → ℝ} (q : Pays K) (f : Event n)
    (h : 0 < prob f) (u : prob f < 1) (i : Fin n) :
    rate (prob f)*gain B f i ≤ (B (prob f) - prob f ^ 2)*K (rate (prob f)) (bias f i) := by
  obtain ⟨b,x,y⟩ := orient f i
  have p := (prob_mem (sectionAt f i b)).2
  rw [x] at p
  have z := q _ _ h u (bias_bound f i) p
  rw [← x,← y] at z
  unfold gain
  cases b
  · rw [add_comm (B (prob (sectionAt f i true)))]
    exact z
  · exact z

theorem pay_local {K : ℝ → ℝ → ℝ} (s : Shape K) (q : Pays K)
    (r : SplitRange K) : LocalBound B n := by
  intro S f
  have hp := prob_mem f
  by_cases e : prob f = 0 ∨ prob f = 1
  · rw [sum_eq_zero (fun i _ => gain_edge f i e)]
    exact sub_nonneg.mpr (below_B hp)
  obtain ⟨e₀,e₁⟩ := not_or.mp e
  have h := lt_of_le_of_ne hp.1 (Ne.symm e₀)
  have u := lt_of_le_of_ne hp.2 e₁
  apply le_of_mul_le_mul_left _ (rate_pos h u)
  have a := sum_le_sum (s:=S) fun i _ => pay_gain q f h u i
  rw [← mul_sum,← mul_sum] at a
  rw [mul_comm (rate (prob f)) (B (prob f)-_)]
  exact a.trans (mul_le_mul_of_nonneg_left (account s r S f) (sub_nonneg.mpr (below_B hp)))

theorem conditional_count {K : ℝ → ℝ → ℝ} (s : Shape K) (q : Pays K)
    (r : SplitRange K) (f : Event n) :
    varianceNum f ^ varianceNum f ≤ squareNum f ^ varianceNum f * 4 ^ totalNum f :=
  from_local (pay_local s q r) f

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

noncomputable def gainAt (p x : ℝ) := (B (p*(1+x)) + B (p*(1-x)))/2 - B p

noncomputable def H (L x : ℝ) := L * gainAt (Real.exp (-L)) x /
  (B (Real.exp (-L)) - Real.exp (-L)^2)

theorem log_bound : 1/2 < logTwo := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
  have c := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
  have t := Real.log_mul (by norm_num : (3:ℝ)/4 ≠ 0) (by norm_num : (2:ℝ)/3 ≠ 0)
  rw [show (3:ℝ)/4 * (2/3) = 2⁻¹ by norm_num, Real.log_inv] at t
  unfold logTwo
  linarith

theorem B_gt_sq {p : ℝ} (a : 0 < p) (b : p < 1) : p^2 < B p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [Real.log_inv] at h
  have k := mul_le_mul_of_nonneg_left h a.le
  rw [mul_sub, mul_inv_cancel₀ a.ne', mul_one] at k
  have m := logTwo_pos.trans_le (logtwo_le a b.le)
  rw [B,lt_div_iff₀ m,Real.log_div (by norm_num) a.ne',← show logTwo = Real.log 2 from rfl]
  have l := mul_lt_mul_of_pos_left log_bound (sub_pos.mpr b)
  linarith only [mul_le_mul_of_nonneg_left k a.le,mul_lt_mul_of_pos_left l a]

theorem B_id {p : ℝ} (a : 0 < p) (b : p ≤ 1) :
    (rate p + logTwo) * B p = (2*p-p^2)*logTwo := by
  have h := logTwo_pos.trans_le (logtwo_le a b)
  have e : rate p + logTwo = Real.log (2/p) := by
    rw [Real.log_div (by norm_num) a.ne', rate, logTwo]; ring
  rw [e, B, mul_div_cancel₀ _ h.ne']

theorem B_twice {p : ℝ} (a : 0 < p) (b : p < 1) :
    rate p * B (2*p) = 4*p*(1-p)*logTwo := by
  have t : Real.log (2/(2*p)) = rate p := by
    rw [show (2:ℝ)/(2*p) = p⁻¹ by field_simp,Real.log_inv,rate]
  rw [B,t,mul_div_cancel₀ _ (rate_pos a b).ne']
  ring

theorem gain_one {p : ℝ} (a : 0 < p) (b : p < 1) :
    rate p * gainAt p 1 = logTwo*(B p-p^2) := by
  rw [gainAt, show p * (1 + 1) = 2*p by ring,sub_self,mul_zero,B_zero]
  linarith only [B_id a b.le,B_twice a b]

theorem H_zero (L : ℝ) : H L 0 = 0 := by
  have q (p : ℝ) : gainAt p 0 = 0 := by
    simp [gainAt]
  simp [H,q]

theorem exp_rate {p : ℝ} (hp : 0 < p) : Real.exp (-(rate p)) = p := by
  rw [rate,neg_neg,Real.exp_log hp]

theorem H_rate {p : ℝ} (a : 0 < p) (b : p < 1) (x : ℝ) :
    (B p-p^2) * H (rate p) x = rate p * gainAt p x := by
  rw [H,exp_rate a,mul_div_cancel₀ _ (sub_pos.mpr (B_gt_sq a b)).ne']

theorem H_one (L : ℝ) (h : 0 < L) : H L 1 = logTwo := by
  let p := Real.exp (-L)
  have a : 0 < p := Real.exp_pos _
  have b : p < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have k : rate p = L := by simp [rate,p]
  have x := H_rate a b 1
  rw [gain_one a b,k,mul_comm logTwo] at x
  exact mul_left_cancel₀ (sub_pos.mpr (B_gt_sq a b)).ne' x

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

structure Supports (F : ℝ → ℝ) (m g z : ℝ) : Prop where
  nonneg : 0 ≤ g
  tangent : ∀ x ∈ Set.Icc (0:ℝ) 1, F m + g*(x^2-m^2) ≤ F x
  rising : ∀ x ∈ Set.Icc m 1, F m + 2*m*g*(x-m) + z*(x-m)^2 ≤ F x

theorem discriminant {p d q : ℝ} (hq : 0 < q) (u : d^2 ≤ p*q) (t : ℝ) :
    0 ≤ p - 2*d*t + q*t^2 := by
  apply nonneg_of_mul_nonneg_left _ hq
  linarith only [sq_nonneg (d-q*t),u]

theorem Supports.line {F : ℝ → ℝ} {m g z : ℝ} (s : Supports F m g z)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : F m + 2*m*g*(x-m) ≤ F x := by
  linarith only [s.tangent x hx, mul_nonneg s.nonneg (sq_nonneg (x-m))]

theorem combine_supports {F G : ℝ → ℝ} {m g h z r a b w v p e U : ℝ}
    (sf : Supports F m g r) (sg : Supports G m h z)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (sum : p + e = 1)
    (meq : p*v + e*w = m) (hm : 0 ≤ m)
    (d : 0 ≤ a*e*g-b*p*h) (q : 0 < a*e^2*g+b*p^2*z)
    (det : (m*(a*e*g-b*p*h))^2 ≤ (a*F m+b*G m-U)*(a*e^2*g+b*p^2*z)) :
    U ≤ a*F v + b*G w := by
  have w0 : w-m = p*(w-v) := by linarith only [meq,congrArg (fun x => x*w) sum]
  have v0 : v-m = -(e*(w-v)) := by linarith only [meq,congrArg (fun x => x*v) sum]
  rcases le_total v w with rise|fall
  · have u := sf.tangent v hv
    have l : m ≤ w := sub_nonneg.mp (by rw [w0]; exact mul_nonneg hp (sub_nonneg.mpr rise))
    have y := sg.rising w ⟨l,hw.2⟩
    rw [w0] at y
    have eq : v^2-m^2 = -2*m*e*(w-v)+e^2*(w-v)^2 := by
      rw [show v^2-m^2 = 2*m*(v-m)+(v-m)^2 by ring,v0]
      ring
    rw [eq] at u
    linarith only [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left y hb,
      discriminant q det (w-v)]
  · have u := sf.line hv
    have y := sg.line hw
    rw [v0] at u
    rw [w0] at y
    have j := mul_nonneg (mul_nonneg hm d) (sub_nonneg.mpr fall)
    have k := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans det) q
    linarith only [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left y hb,j,k]

end Argument
end

noncomputable section
open Finset
namespace Argument
open FS
variable {n : ℕ}

theorem series_window {x : ℝ} (h : 0 ≤ x) (top : x ≤ 8) :
    Real.exp x ≤ (∑ i ∈ range 16, x^i / i.factorial) + x^16 / (Nat.factorial 16) * 2 := by
  have a : ‖(x:ℂ)‖ / (↑(Nat.succ 16) : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
    norm_num
    linarith
  have u := Complex.exp_bound' a
  have t : ‖((Real.exp x - ∑ i ∈ range 16, x^i / (i.factorial:ℝ) : ℝ) : ℂ)‖ ≤
      ‖(x:ℂ)‖ ^16 / ((Nat.factorial 16:ℕ):ℝ) * 2 := by
    push_cast
    exact u
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at t
  linarith only [(abs_le.mp t).2]

theorem series_bottom {x : ℝ} (h : 0 ≤ x) :
    (∑ i ∈ range 16, x^i / i.factorial) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg h 16

set_option maxHeartbeats 1600000 in
theorem precise_two : 0.693147 ≤ logTwo ∧ logTwo ≤ 0.693148 := by
  constructor
  · apply Real.exp_le_exp.mp
    rw [logTwo, Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply le_trans (Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.693147)
      (by norm_num) (by norm_num : 0 < 11))
    norm_num [sum_range_succ, Nat.factorial]
  · apply Real.exp_le_exp.mp
    rw [logTwo, Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.693148) 11)
    norm_num [sum_range_succ, Nat.factorial]

end Argument
end
