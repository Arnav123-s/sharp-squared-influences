-- SPDX-License-Identifier: Apache-2.0
import Proof.Envelopes

/-!
Estimates for a split whose smaller child has very small probability.
-/

noncomputable section
open Set Filter Topology
namespace Argument

variable {x L d p e q r b : ℝ}

theorem x_left (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x := sub_pos.mpr hx.2
theorem x_right (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1+x := by linarith only [hx.1]

theorem small_er (hl : 0 < L) (he : 0 < e) (cut : 4096*e*(1+L)^3 ≤ 1)
    (hr : r = L-Real.log (2*e)) : e*r*(1+L)^2 ≤ 1/512 := by
  let t : ℝ := 2048*(1+L)^3
  have hp : 0 < t := by unfold t; positivity
  have k : 0 < 2*e*t := by positivity
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr k)
  rw [Real.log_inv,Real.log_mul (by positivity) hp.ne'] at z
  have v := mul_le_mul_of_nonneg_left z k.le
  rw [mul_sub,mul_inv_cancel₀ k.ne',mul_one] at v
  have eq : Real.log t = 11*logTwo+3*Real.log (1+L) := by
    rw [show t = 2^11*(1+L)^3 by unfold t; norm_num,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,logTwo]
    norm_num
  have low : 1 ≤ Real.log t := by
    rw [eq]
    linarith only [Real.log_nonneg (show 1 ≤ 1+L by linarith),precise_two.1]
  have up : L+Real.log t ≤ 8*(1+L) := by
    rw [eq]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+L by positivity),hl,precise_two.2]
  have a : 2*e*t ≤ 1 := by unfold t; linarith only [cut]
  have f : 2*e*t*r ≤ 8*(1+L) := by
    rw [hr]
    linarith only [v,up,mul_nonneg (sub_nonneg.mpr a)
      (show 0 ≤ L+Real.log t-1 by linarith only [low,hl])]
  unfold t at f
  apply le_of_mul_le_mul_right _ (show 0 < 1+L by positivity)
  linarith only [f]

theorem cut_quad (hl : 0 < L) (hr : 0 < r) (he : 0 ≤ e)
    (bx : e ≤ b*r) (er : e*r*(1+L)^2 ≤ 1/512) :
    (128*(1+L)^2+2)*e^2 ≤ b/2 := by
  have z : 1 ≤ (1+L)^2 := by nlinarith
  have h : (128*(1+L)^2+2)*e*r ≤ 1/2 := by
    linarith only [er,mul_le_mul_of_nonneg_left z (mul_nonneg he hr.le)]
  apply le_of_mul_le_mul_right _ hr
  linarith only [bx,mul_le_mul_of_nonneg_right h he]

theorem split_logs (hp : 0 < p) (hu : p < 1/2) (a : 0 < d) (b : d < 1) :
    0 < rate (p*(1+d)) ∧ 0 < rate (p*(1-d)) ∧
    rate (p*(1+d)) = rate p-Real.log (1+d) ∧
    rate (p*(1-d)) = rate p-Real.log (1-d) := by
  have e : 0 < 1-d := sub_pos.mpr b
  refine ⟨rate_pos (by positivity) ?_, rate_pos (by positivity) ?_, ?_,?_⟩
  · nlinarith
  · nlinarith
  · rw [rate,rate,Real.log_mul hp.ne' (by positivity)]
    ring
  · rw [rate,rate,Real.log_mul hp.ne' (by positivity)]
    ring

theorem cut_size (hl : 0 < L) (he : 0 ≤ e) (cut : 4096*e*(1+L)^3 ≤ 1) :
    e ≤ 1/4096 := by
  have u := pow_le_pow_left₀ zero_le_one (show 1 ≤ 1+L by linarith) 3
  rw [one_pow] at u
  linarith only [cut,mul_le_mul_of_nonneg_left u he]

end Argument
end
