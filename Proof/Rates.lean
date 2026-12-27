-- SPDX-License-Identifier: Apache-2.0
import Proof.Boundary

/-!
Logarithmic coordinates for one split and the cutoff on the unbounded region.
-/

noncomputable section
open Set Filter Topology
namespace Argument

namespace Rate

noncomputable def j (x : ℝ) := Real.log (1+x)
noncomputable def k (x : ℝ) := -Real.log (1-x)
noncomputable def t (x : ℝ) := (j x+k x)/2
noncomputable def D (x : ℝ) := j x-(1-x)*t x

variable {x y L : ℝ}

theorem j0 : j 0 = 0 := by simp [j]
theorem k0 : k 0 = 0 := by simp [k]
theorem t0 : t 0 = 0 := by simp [t,j0,k0]
theorem D0 : D 0 = 0 := by simp [D,j0,t0]

theorem hpos (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^2 := by
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  exact mul_pos (x_right hx) (x_left hx)

theorem dj (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt j (1/(1+x)) x := by
  exact ((hasDerivAt_id' x).const_add 1).log (x_right hx).ne'

theorem dk (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt k (1/(1-x)) x := by
  apply (((hasDerivAt_id' x).const_sub 1).log (x_left hx).ne').neg.congr_deriv
  ring

theorem dt (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt t (1/(1-x^2)) x := by
  apply (((dj hx).add (dk hx)).div_const 2).congr_deriv
  have a := x_left hx
  have b := x_right hx
  have c := hpos hx
  field_simp
  ring

theorem dD (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt D (t x) x := by
  apply ((dj hx).sub (((hasDerivAt_id' x).const_sub 1).mul (dt hx))).congr_deriv
  have b := x_right hx
  have c := hpos hx
  field_simp
  ring

theorem t_lower (hx : x ∈ Ico (0:ℝ) 1) : x ≤ t x := by
  have a := compare_core (f:=fun y => y) (df:=fun _ => 1) (g:=t)
    (dg:=fun y => 1/(1-y^2)) hx.1 (fun y _ => hasDerivAt_id' y)
    (fun _ z => dt ⟨z.1,z.2.trans_lt hx.2⟩)
    (fun y z => (le_div_iff₀ (hpos ⟨z.1,z.2.trans hx.2⟩)).mpr (by change 1*(1-y^2) ≤ (1:ℝ); linarith only [sq_nonneg y]))
  simpa [t0] using a

theorem D_lower (hx : x ∈ Ico (0:ℝ) 1) : x^2/2 ≤ D x := by
  have a := compare_core (f:=fun y => y^2/2) (df:=fun y => y) (dg:=t)
    hx.1 (fun y _ => by
      apply (((hasDerivAt_id' y).pow 2).div_const 2).congr_deriv
      norm_num)
    (fun _ z => dD ⟨z.1,z.2.trans_lt hx.2⟩)
    (fun _ z => t_lower ⟨z.1,z.2.trans hx.2⟩)
  simpa [D0] using a

noncomputable def p (d : ℝ) := (1+d)/2
noncomputable def e (d : ℝ) := (1-d)/2
noncomputable def q (L d : ℝ) := L-j d
noncomputable def r (L d : ℝ) := L+k d

variable {x y d L : ℝ}
theorem total (d : ℝ) : p d+e d = 1 := by unfold p e; ring
theorem p_pos (hd : 0 < d) : 0 < p d := by unfold p; positivity
theorem e_pos (hd : d < 1) : 0 < e d := half_pos (sub_pos.mpr hd)
theorem k_pos (hd : d ∈ Ioo (0:ℝ) 1) : 0 < k d := by
  exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hd.2) (by linarith only [hd.1]))
theorem j_pos (hd : 0 < d) : 0 < j d :=
  Real.log_pos (by linarith)
theorem j_lt (hd : d ∈ Ioo (0:ℝ) 1) : j d < logTwo :=
  Real.log_lt_log (by linarith only [hd.1]) (by linarith only [hd.2])
theorem gap (d : ℝ) : j d+k d = 2*t d := by unfold t; ring
theorem width (L d : ℝ) : r L d-q L d = 2*t d := by unfold q r t; ring

theorem D_eq (d : ℝ) : D d = p d*j d-e d*k d := by
  unfold D t p e
  ring

noncomputable def cutoff (x : ℝ) := 11*logTwo+3*Real.log (1+x)

theorem log129 : Real.log 129 < 5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 129)).mpr
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cutoff_small (b : 128 < L) : cutoff L ≤ 9/50*L := by
  have p : 0 < 1+L := by linarith only [b]
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+L)/129 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h
  unfold cutoff
  linarith only [h,log129,precise_two.2,b]

theorem cutoff_log (a : 0 < L) (b : d < 1) (z : 1 < 2048*(1-d)*(1+L)^3) :
    k d < cutoff L := by
  have p := Real.log_pos z
  rw [Real.log_mul (by have := sub_pos.mpr b; positivity) (by positivity),
    Real.log_mul (by norm_num) (sub_pos.mpr b).ne',
    show (2048:ℝ) = 2^11 by norm_num,Real.log_pow,Real.log_pow] at p
  norm_num at p
  unfold cutoff k logTwo
  linarith only [p]

end Rate
end Argument
end
