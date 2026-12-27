-- SPDX-License-Identifier: Apache-2.0
import Proof.Conditioning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Bound

/-!
Comparison of derivatives and the normalized gain H.
Continuity suffices at the right endpoint.
-/

noncomputable section
open Set Filter Topology
namespace Argument

theorem compare_increments {f g df dg : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (fd : ∀ x ∈ Ico a b, HasDerivAt f (df x) x)
    (gd : ∀ x ∈ Ico a b, HasDerivAt g (dg x) x)
    (le : ∀ x ∈ Ico a b, df x ≤ dg x) : f b - f a ≤ g b - g a := by
  have h := image_le_of_deriv_right_le_deriv_boundary
    (f' := df) (B' := dg) (fc.sub continuousOn_const)
    (fun x hx => ((fd x hx).sub_const (f a)).hasDerivWithinAt)
    (show f a - f a ≤ g a - g a by simp)
    (gc.sub continuousOn_const)
    (fun x hx => ((gd x hx).sub_const (g a)).hasDerivWithinAt) le
  exact h (show b ∈ Icc a b from ⟨ab,le_rfl⟩)

theorem grow {f df : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (fc : ContinuousOn f (Icc a b))
    (fd : ∀ x ∈ Ico a b, HasDerivAt f (df x) x)
    (le : ∀ x ∈ Ico a b, 0 ≤ df x) : f a ≤ f b := by
  have h := compare_increments (f:=fun _ => 0) (df:=fun _ => 0) ab continuousOn_const fc
    (fun x _ => hasDerivAt_const x 0) fd le
  linarith only [h]

theorem continuous_to {f df : ℝ → ℝ} {a b : ℝ}
    (fd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x) : ContinuousOn f (Icc a b) :=
  fun x hx => (fd x hx).continuousAt.continuousWithinAt

theorem compare_core {f g df dg : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (fd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (gd : ∀ x ∈ Icc a b, HasDerivAt g (dg x) x)
    (le : ∀ x ∈ Ico a b, df x ≤ dg x) : f b - f a ≤ g b - g a :=
  compare_increments ab (continuous_to fd) (continuous_to gd)
    (fun x h => fd x (Ico_subset_Icc_self h)) (fun x h => gd x (Ico_subset_Icc_self h)) le

theorem grow_core {f df : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (fd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (le : ∀ x ∈ Ico a b, 0 ≤ df x) : f a ≤ f b :=
  grow ab (continuous_to fd) (fun x h => fd x (Ico_subset_Icc_self h)) le

-- A sign-preserving form of monotonicity for ratios, allowing both slopes to vanish.
theorem integrate_cross {f g df dg : ℝ → ℝ} {x y : ℝ}
    (f0 : f 0 = 0) (g0 : g 0 = 0) (hx : 0 ≤ x) (xy : x ≤ y)
    (fc : ContinuousOn f (Icc 0 y)) (gc : ContinuousOn g (Icc 0 y))
    (fd : ∀ u ∈ Ico 0 y, HasDerivAt f (df u) u)
    (gd : ∀ u ∈ Ico 0 y, HasDerivAt g (dg u) u)
    (h : ∀ u v, 0 ≤ u → u ≤ v → v < y → df u * dg v ≤ dg u * df v) :
    f x * g y ≤ g x * f y := by
  rcases xy.eq_or_lt with eq|lt
  · rw [eq,mul_comm]
  have v1 (v : ℝ) (hv : v ∈ Ico x y) : f x * dg v ≤ g x * df v := by
    have s : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right xy
    have t : Ico 0 x ⊆ Ico 0 y := Ico_subset_Ico_right xy
    have z := compare_increments (df := fun u => df u * dg v) (dg := fun u => dg u * df v)
      hx ((fc.mono s).mul continuousOn_const) ((gc.mono s).mul continuousOn_const)
      (fun u hu => (fd u (t hu)).mul_const (dg v))
      (fun u hu => (gd u (t hu)).mul_const (df v))
      (fun u hu => h u v hu.1 (hu.2.le.trans hv.1) hv.2)
    simpa [f0,g0] using z
  have s : Icc x y ⊆ Icc 0 y := Icc_subset_Icc_left hx
  have t : Ico x y ⊆ Ico 0 y := Ico_subset_Ico_left hx
  have z := compare_increments (df := fun v => f x * dg v) (dg := fun v => g x * df v)
    xy (continuousOn_const.mul (gc.mono s)) (continuousOn_const.mul (fc.mono s))
    (fun v hv => (gd v (t hv)).const_mul (f x))
    (fun v hv => (fd v (t hv)).const_mul (g x)) v1
  simp only [Pi.mul_apply] at z
  linarith only [z]

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

structure Arc (F f g : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Icc 0 1)
  deriv : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt F (f x) x
  second : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt f (g x) x
  zero : F 0 = 0
  flat : f 0 = 0
  nonneg : 0 ≤ g 0
  up : MonotoneOn g (Ico 0 1)

namespace Arc
variable {F f g : ℝ → ℝ} (s : Arc F f g)
include s

theorem slope_cross {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < 1) :
    f x * y ≤ x * f y := by
  have e : Icc 0 y ⊆ Ico (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.trans_lt hy⟩
  exact integrate_cross (g := fun a => a) (df := g) (dg := fun _ => 1)
    s.flat rfl hx xy (continuous_to (df := g) (fun _ h => s.second _ (e h))) continuousOn_id
    (fun _ u => s.second _ (e (Ico_subset_Icc_self u)))
    (fun a _ => hasDerivAt_id' a)
    (fun u v hu huv hv => by
      simpa only [mul_one,one_mul] using
        s.up (e ⟨hu,huv.trans hv.le⟩) (e ⟨hu.trans huv,hv.le⟩) huv)

theorem upper {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : F x ≤ x^2 * F 1 := by
  have der (u : ℝ) : HasDerivAt (fun a : ℝ => a^2) (2*u) u := by
    simpa using (hasDerivAt_id' u).pow 2
  have z := integrate_cross (f := F) (g:=fun a => a^2) (df := f) (dg:=fun a => 2*a)
    s.zero (by simp) hx.1 hx.2 s.continuous (continuous_id.pow 2).continuousOn s.deriv
    (fun u _ => der u) (fun u v hu huv hv => by
      change f u * (2*v) ≤ 2*u * f v
      linarith only [s.slope_cross hu huv hv])
  simpa using z

end Arc

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

noncomputable def Z (x : ℝ) := Real.log (2/x)
noncomputable def B1 (x : ℝ) := ((2-2*x)*Z x+(2-x))*logTwo / (Z x)^2
noncomputable def B2 (x : ℝ) := (2*(Z x+2)-x*(2*Z x^2+3*Z x+2))*logTwo / (x*Z x^3)
noncomputable def B3 (x : ℝ) := (2*(6-Z x^2)-x*(6+6*Z x+2*Z x^2))*logTwo / (x^2*Z x^4)
noncomputable def leading4 (z : ℝ) := 24-12*z-2*z^2+2*z^3
noncomputable def trailing4 (z : ℝ) := 24+12*z-2*z^2-2*z^3
noncomputable def B4 (x : ℝ) := (2*leading4 (Z x)-x*trailing4 (Z x))*logTwo / (x^3*Z x^5)

theorem z_pos {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : 0 < Z x :=
  Real.log_pos ((one_lt_div t.1).mpr t.2)

theorem dZ {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : HasDerivAt Z (-(1/x)) x := by
  have p := t.1
  have a := ((hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id' x) p.ne').log
    (show (2:ℝ)/x ≠ 0 by positivity)
  apply a.congr_deriv
  change ((0*x-2*1)/x^2)/(2/x) = _
  field_simp
  ring

theorem dB {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : HasDerivAt B (B1 x) x := by
  have xp := t.1
  have zp := z_pos t
  have a := hasDerivAt_id' x
  have u := ((((a.const_mul 2).sub (a.pow 2)).mul_const logTwo).div (dZ t) zp.ne')
  apply u.congr_deriv
  unfold B1
  field_simp
  ring

theorem dB1 {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : HasDerivAt B1 (B2 x) x := by
  have xp := t.1
  have zp := z_pos t
  have a := hasDerivAt_id' x
  have z := dZ t
  have u := (((((a.const_mul 2).const_sub 2).mul z).add (a.const_sub 2)).mul_const logTwo).div
    (z.pow 2) (show Z x ^ 2 ≠ 0 by positivity)
  apply u.congr_deriv
  unfold B2
  field_simp
  ring

theorem dB2 {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : HasDerivAt B2 (B3 x) x := by
  have xp := t.1
  have zp := z_pos t
  have a := hasDerivAt_id' x
  have z := dZ t
  have w := (((z.pow 2).const_mul 2).add (z.const_mul 3)).add_const 2
  have u := ((((z.add_const 2).const_mul 2).sub (a.mul w)).mul_const logTwo).div
    (a.mul (z.pow 3)) (show x * Z x ^ 3 ≠ 0 by positivity)
  apply u.congr_deriv
  unfold B3
  field_simp
  ring

theorem dB3 {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : HasDerivAt B3 (B4 x) x := by
  have xp := t.1
  have zp := z_pos t
  have a := hasDerivAt_id' x
  have z := dZ t
  have w := ((z.const_mul 6).const_add 6).add ((z.pow 2).const_mul 2)
  have u := (((((z.pow 2).const_sub 6).const_mul 2).sub (a.mul w)).mul_const logTwo).div
    ((a.pow 2).mul (z.pow 4)) (show x^2 * Z x ^ 4 ≠ 0 by positivity)
  apply u.congr_deriv
  unfold B4 leading4 trailing4
  field_simp
  ring

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

theorem Z_compare {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) {p q : ℝ}
    (h : q ≤ Real.exp (Z x) * p) : 0 ≤ 2*p-x*q := by
  have xp := t.1
  rw [Z,Real.exp_log (by positivity),div_mul_eq_mul_div] at h
  linarith only [(le_div_iff₀ xp).mp h]

theorem B2_pos {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : 0 ≤ B2 x := by
  have xp := t.1
  have zp := z_pos t
  have h := Real.sum_le_exp_of_nonneg zp.le 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have e : 2*Z x^2+3*Z x+2 ≤ Real.exp (Z x)*(Z x+2) := by
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ Z x+2 by positivity),
      show 0 ≤ Z x ^ 3 by positivity]
  exact div_nonneg (mul_nonneg (Z_compare t e) logTwo_pos.le) (by positivity)

theorem B4_pos {x : ℝ} (t : x ∈ Ioo (0:ℝ) 2) : 0 ≤ B4 x := by
  have xp := t.1
  have zp := z_pos t
  have hp : 0 ≤ leading4 (Z x) := by
    rw [show leading4 (Z x) = (Z x-2)^2*(2*Z x+6)+4*Z x by unfold leading4; ring]
    positivity
  have h := Real.sum_le_exp_of_nonneg zp.le 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have e : trailing4 (Z x) ≤ Real.exp (Z x)*leading4 (Z x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h hp)
    unfold trailing4 leading4
    linarith only [show 0 ≤ Z x ^ 5 by positivity,show 0 ≤ Z x ^ 6 by positivity,
      show 0 ≤ Z x ^ 7 by positivity]
  exact div_nonneg (mul_nonneg (Z_compare t e) logTwo_pos.le) (by positivity)

theorem B_continuous : ContinuousOn B (Ico (0:ℝ) 2) := by
  intro x h
  rcases h.1.eq_or_lt with y|y
  · subst x
    rw [Metric.continuousWithinAt_iff]
    intro eps he
    refine ⟨min (eps/2) 1, by positivity, ?_⟩
    intro z hz t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1, lt_min_iff] at t
    obtain ⟨u,v⟩ := B_bounds (x:=z) ⟨hz.1,t.2.le⟩
    rw [Real.dist_eq,B_zero,sub_zero,abs_of_nonneg u]
    linarith only [v,t.1]
  · exact (dB ⟨y,h.2⟩).continuousAt.continuousWithinAt

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

noncomputable def density (L : ℝ) := Real.exp (-L)
noncomputable def scale (L : ℝ) := L / (2*(B (density L) - density L ^ 2))
noncomputable def rightArg (L x : ℝ) := density L * (1+x)
noncomputable def leftArg (L x : ℝ) := density L * (1-x)

variable {L x : ℝ}

theorem den_pos (L : ℝ) : 0 < density L := Real.exp_pos _
theorem den_lt (hl : 0 < L) : density L < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos hl)
theorem den_rate (L : ℝ) : rate (density L) = L := by simp [density,rate]
theorem scale_pos (hl : 0 < L) : 0 < scale L := by
  have a := sub_pos.mpr (B_gt_sq (den_pos L) (den_lt hl))
  unfold scale
  positivity

theorem right_mem (hl : 0 < L) (hx : x ∈ Icc (0:ℝ) 1) :
    rightArg L x ∈ Ioo (0:ℝ) 2 := by
  have l := den_pos L
  have e := hx.1
  exact ⟨mul_pos l (by positivity),lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show 1+x ≤ 2 by linarith only [hx.2]) l.le)
    (by linarith only [den_lt hl])⟩

theorem left_mem (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) :
    leftArg L x ∈ Ioo (0:ℝ) 2 := by
  have l := den_pos L
  exact ⟨mul_pos l (sub_pos.mpr hx.2),lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show 1-x ≤ 1 by linarith only [hx.1]) l.le)
    (by linarith only [den_lt hl])⟩

theorem dright (L x : ℝ) : HasDerivAt (rightArg L) (density L) x := by
  simpa using ((hasDerivAt_id' x).const_add 1).const_mul (density L)
theorem dleft (L x : ℝ) : HasDerivAt (leftArg L) (-density L) x := by
  simpa using ((hasDerivAt_id' x).const_sub 1).const_mul (density L)

theorem H_scale (L : ℝ) :
    H L = fun x => scale L * (B (rightArg L x)+B (leftArg L x)-2*B (density L)) := by
  ext x
  unfold H gainAt rightArg leftArg scale density
  rw [div_mul_eq_div_div]
  ring

theorem H_continuous (hl : 0 < L) : ContinuousOn (H L) (Icc 0 1) := by
  rw [H_scale]
  have u : ContinuousOn (B ∘ rightArg L) (Icc 0 1) :=
    B_continuous.comp (fun x _ => (dright L x).continuousAt.continuousWithinAt)
      (fun _ hx => Ioo_subset_Ico_self (right_mem hl hx))
  have v : ContinuousOn (B ∘ leftArg L) (Icc 0 1) := by
    apply B_continuous.comp (fun x _ => (dleft L x).continuousAt.continuousWithinAt)
    intro x hx
    rcases hx.2.eq_or_lt with h|h
    · simp [h,leftArg]
    exact Ioo_subset_Ico_self (left_mem hl ⟨hx.1,h⟩)
  exact continuousOn_const.mul ((u.add v).sub continuousOn_const)

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

noncomputable def h1 (L x : ℝ) := scale L * density L ^ 1 * (B1 (rightArg L x)-B1 (leftArg L x))
noncomputable def h2 (L x : ℝ) := scale L * density L ^ 2 * (B2 (rightArg L x)+B2 (leftArg L x))
noncomputable def h3 (L x : ℝ) := scale L * density L ^ 3 * (B3 (rightArg L x)-B3 (leftArg L x))
noncomputable def h4 (L x : ℝ) := scale L * density L ^ 4 * (B4 (rightArg L x)+B4 (leftArg L x))

variable {L x : ℝ}

theorem dH (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (H L) (h1 L x) x := by
  have u := (dB (right_mem hl (Ico_subset_Icc_self hx))).comp x (dright L x)
  have v := (dB (left_mem hl hx)).comp x (dleft L x)
  rw [H_scale]
  apply (((u.add v).sub_const (2*B (density L))).const_mul (scale L)).congr_deriv
  unfold h1
  ring

theorem dh1 (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (h1 L) (h2 L x) x := by
  have u := (dB1 (right_mem hl (Ico_subset_Icc_self hx))).comp x (dright L x)
  have v := (dB1 (left_mem hl hx)).comp x (dleft L x)
  apply ((u.sub v).const_mul (scale L * density L ^ 1)).congr_deriv
  unfold h2
  ring

theorem dh2 (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (h2 L) (h3 L x) x := by
  have u := (dB2 (right_mem hl (Ico_subset_Icc_self hx))).comp x (dright L x)
  have v := (dB2 (left_mem hl hx)).comp x (dleft L x)
  apply ((u.add v).const_mul (scale L * density L ^ 2)).congr_deriv
  unfold h3
  ring

theorem dh3 (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (h3 L) (h4 L x) x := by
  have u := (dB3 (right_mem hl (Ico_subset_Icc_self hx))).comp x (dright L x)
  have v := (dB3 (left_mem hl hx)).comp x (dleft L x)
  apply ((u.sub v).const_mul (scale L * density L ^ 3)).congr_deriv
  unfold h4
  ring

end Argument
end

noncomputable section
open Set Filter Topology
namespace Argument

variable {L x : ℝ}

theorem h4_pos (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ h4 L x :=
  mul_nonneg (mul_nonneg (scale_pos hl).le (pow_nonneg (den_pos L).le 4))
    (add_nonneg (B4_pos (right_mem hl (Ico_subset_Icc_self hx))) (B4_pos (left_mem hl hx)))

theorem h3_pos (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ h3 L x := by
  have u := grow_core (f:=h3 L) (df:=h4 L) hx.1
    (fun _ h => dh3 hl ⟨h.1,h.2.trans_lt hx.2⟩)
    (fun _ h => h4_pos hl ⟨h.1,h.2.trans hx.2⟩)
  simpa [h3,rightArg,leftArg] using u

theorem h2_pos (hl : 0 < L) (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ h2 L x :=
  mul_nonneg (mul_nonneg (scale_pos hl).le (pow_nonneg (den_pos L).le 2))
    (add_nonneg (B2_pos (right_mem hl (Ico_subset_Icc_self hx))) (B2_pos (left_mem hl hx)))

theorem arcH (hl : 0 < L) : Arc (H L) (h1 L) (h2 L) := by
  refine ⟨H_continuous hl,fun _ h => dH hl h,fun _ h => dh1 hl h,H_zero L,?_,
    h2_pos hl (by simp),?_⟩
  · simp [h1,rightArg,leftArg]
  · intro a ha b hb ab
    exact grow_core (df:=h3 L) ab (fun _ h => dh2 hl ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩)
      (fun _ h => h3_pos hl ⟨ha.1.trans h.1,h.2.trans hb.2⟩)

theorem big_L {p : ℝ} (a : 0 < p) (b : p < 1/2) : logTwo < rate p := by
  have h := Real.log_lt_log a b
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
  unfold logTwo rate
  linarith

end Argument
end
