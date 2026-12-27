-- SPDX-License-Identifier: Apache-2.0
import Proof.Compact

/-!
The remaining range −log(1−d) ≥ 24. The cutoff forces L > 128.
The last two results combine all ranges and return to the integer counts.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

structure Extreme (L d : ℝ) extends SplitDomain false L d where
  edge : Far d
  inside : 1 < 2048*(1-d)*(1+L)^3

theorem V_mono (m0 : m ∈ Ioc (0:ℝ) d) (u : d < 1) : V m ≤ V d := by
  apply grow_core (df:=fun x => x*Ux x/E x) m0.2
  · exact fun x h => dV ⟨m0.1.trans_le h.1,h.2.trans_lt u⟩
  · intro x h
    have t : x ∈ Ioo (0:ℝ) 1 := ⟨m0.1.trans_le h.1,h.2.trans u⟩
    exact div_nonneg (mul_nonneg t.1.le (Up t)) (Ep t).le

noncomputable def tilt (L d : ℝ) := 2*(F d*N d)/(X L d*V d)

namespace Extreme
variable (a : Extreme L d)
include a

theorem long : k d < cutoff L := cutoff_log a.l a.bias.2 a.inside

theorem large : 128 < L := by
  by_contra! v
  have l := a.l
  have b := Real.log_le_log (show 0 < 1+L by positivity) (show 1+L ≤ 129 by linarith)
  have m := a.long
  rw [cutoff] at m
  linarith only [m,a.edge.long,b,log129,precise_two.2]

theorem limit : V d ≤ L/10 := by
  apply (div_le_iff₀ a.bias.1).mpr
  rw [t]
  have c := a.long.le.trans (cutoff_small a.large)
  linarith only [a.large,c,j_lt a.bias,precise_two.2,
    mul_le_mul_of_nonneg_left a.edge.big a.l.le]

theorem spanN : N d ≤ 16/5*V d := by
  unfold N
  linarith only [a.edge.large]

theorem slab : N d ≤ 8/25*L := by linarith only [a.spanN,a.limit]
theorem maxN (m0 : m ∈ Ioc (0:ℝ) d) : N m ≤ 8/25*L := by
  have s0 := a.slab
  unfold N at *
  linarith only [s0,V_mono m0 a.bias.2]

theorem largeF : 3/8*V d ≤ F d := by
  have u := a.bias
  have dn := u.1
  have b : 0 < 1+d := by positivity
  have c : F d*(d^2*(1+d)) = bp d+d*V d-(1+d)*logTwo := by
    rw [Fform u]
    field_simp
    ring_nf
    simp
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos dn 2) b)
  rw [c]
  have s1 : d^2*(1+d) ≤ 2 := by
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dn.le u.2.le 2) b.le
    linarith only [p,u.2]
  have v := (Vp u).le
  linarith only [mul_le_mul_of_nonneg_left s1 v,a.edge.ratio.1,
    mul_le_mul_of_nonneg_right a.edge.big v,
    mul_le_mul_of_nonneg_right u.2.le logTwo_pos.le,precise_two.2,a.edge.large]

theorem mass : 3/4 ≤ p d := by unfold p;linarith only [a.edge.big]

theorem tilt_pos : 0 < tilt L d :=
  _root_.div_pos (mul_pos (by norm_num) (mul_pos (Fp a.bias) (Np a.bias)))
    (mul_pos a.xp (Vp a.bias))

theorem tilt_upper : tilt L d * L ≤ N d := by
  rw [tilt,div_mul_eq_mul_div,div_le_iff₀ (mul_pos a.xp (Vp a.bias))]
  have n := Np a.bias
  have t := Vp a.bias
  have p := mul_le_mul_of_nonneg_right (F_bounds a.bias).2 (mul_nonneg n.le a.l.le)
  unfold X
  linarith only [p,mul_nonneg (sq_nonneg (N d)) t.le]

theorem tilt_lower : 3/2*V d ≤ tilt L d*L := by
  have n := Np a.bias
  have t := Vp a.bias
  have p : 3*V d ≤ N d := by unfold N;linarith
  have v := mul_le_mul a.largeF p (by positivity) (Fp a.bias).le
  rw [tilt,div_mul_eq_mul_div _ (X L d*V d) L,le_div_iff₀ (mul_pos a.xp t)]
  unfold X
  linarith only [mul_le_mul_of_nonneg_right v a.l.le,
    mul_le_mul_of_nonneg_right a.slab (sq_nonneg (V d)),
    mul_nonneg (sq_nonneg (V d)) a.l.le]

theorem discount : 2/3 ≤ 1-d*p d*tilt L d := by
  have p0 := mul_le_of_le_one_left (p_pos a.bias.1).le a.bias.2.le
  have p1 : p d ≤ 1 := by unfold p;linarith only [a.bias.2]
  have t : tilt L d ≤ 8/25 := le_of_mul_le_mul_right (a.tilt_upper.trans a.slab) a.l
  linarith only [mul_le_of_le_one_left a.tilt_pos.le (p0.trans p1),t]
end Extreme

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

namespace Extreme
variable (a : Extreme L d) (i : m ∈ Ioc (0:ℝ) d)

include a in
theorem left_weight :
    left false L d = p d*(1+d*e d*tilt L d) := by
  have c := a.xp
  have q1 := Vp a.bias
  simp only [left,an,bot,plus,divisor,ramp,Bool.false_eq_true,↓reduceIte,
    zero_mul,mul_zero,mul_one,add_zero,tilt]
  field_simp

include a in
theorem right_weight :
    right false L d = e d*(1-d*p d*tilt L d) := by
  have c := a.xp
  have q1 := Vp a.bias
  simp only [right,bn,bot,minus,divisor,ramp,Bool.false_eq_true,↓reduceIte,
    zero_mul,mul_zero,mul_one,add_zero,tilt]
  field_simp

include a in
theorem right_nonneg : 0 ≤ right false L d := by
  rw [a.right_weight]
  exact mul_nonneg (e_pos a.bias.2).le ((by norm_num : (0:ℝ) ≤ 2/3).trans a.discount)

include a i

theorem x_low : L ≤ qx L d m := by
  unfold qx X q N
  linarith only [j_lt a.bias,precise_two.2,V1 (a.core i)]
theorem y_low : L ≤ rx L d m := by
  unfold rx X r
  linarith only [k_pos a.bias,Np (a.core i)]
theorem x_high : qx L d m ≤ 33/25*L := by
  unfold qx X q
  linarith only [j_pos a.bias.1,a.maxN i]
theorem y_high : rx L d m ≤ 3/2*L := by
  unfold rx X r
  linarith only [a.long.le.trans (cutoff_small a.large),a.maxN i]

theorem r_ratio : 2*rx L d m ≤ 3*r L d := by
  unfold rx X
  have b : L ≤ r L d := le_add_of_nonneg_right (k_pos a.bias).le
  linarith only [b,a.l,a.maxN i]

theorem Vsmall : V m ≤ L/10 := (V_mono i a.bias.2).trans a.limit

theorem G_min : V m/3 ≤ G (r L d) m := by
  have h := a.core i
  have p := a.rpos
  have b := Xp p.le h
  have v := Vp h
  have y : 2*X (r L d) m ≤ 3*r L d := a.r_ratio i
  rw [gform p.le h,le_div_iff₀ (pow_pos b 2),gx]
  linarith only [mul_le_mul_of_nonneg_right y (mul_pos v b).le,
    mul_nonneg p.le (W_fit h).1,mul_pos (mul_pos logTwo_pos (Np h)) b]

theorem Z_min : 1/6 ≤ E m*C2 (r L d) m := by
  have h := a.core i
  have p := a.rpos
  have t := Ep h
  have b := Xp p.le h
  have y : 2*X (r L d) m ≤ 3*r L d := a.r_ratio i
  have u : L ≤ r L d := le_add_of_nonneg_right (k_pos a.bias).le
  have v : 8*MB m ≤ r L d*X (r L d) m := by
    have m1 : 4 ≤ X (r L d) m := by
      change 4 ≤ rx L d m
      linarith only [a.large,a.y_low i]
    linarith only [(MB_range h).2,a.Vsmall i,u,mul_le_mul_of_nonneg_left m1 p.le,a.l]
  have w := pow_le_pow_left₀ (show 0 ≤ 2*X (r L d) m by positivity) y 2
  rw [eform p.le h,← mul_div_assoc,le_div_iff₀ (mul_pos t (pow_pos b 3)),ey]
  have z := mul_nonneg (mul_nonneg (mul_nonneg p.le (KD_nonneg h)) b.le) t.le
  have o := mul_nonneg (mul_nonneg (mul_nonneg (mul_pos logTwo_pos (Np h)).le t.le)
    (mul_self_nonneg (X (r L d) m))) t.le
  linarith only [z,o,mul_le_mul_of_nonneg_right w (mul_pos b t).le,
    mul_le_mul_of_nonneg_right v (mul_pos p t).le]
end Extreme

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

namespace Extreme
variable (a : Extreme L d) (i : m ∈ Ioc (0:ℝ) d)
include a i

theorem shift_min :
    -(V m/2*N m)*(qx L d m*rx L d m) ≤ shiftPart L d m := by
  have h := a.core i
  have n := a.maxN i
  have r0 := W_fit h
  have x := a.l.trans_le (a.x_low i)
  have y := a.l.trans_le (a.y_low i)
  have z : 0 ≤ qx L d m*rx L d m-N m*(qx L d m+rx L d m) := by
    have b : 2*N m ≤ qx L d m := by linarith only [n,a.x_low i,a.l]
    have c : 2*N m ≤ rx L d m := by linarith only [n,a.y_low i,a.l]
    linarith only [mul_le_mul_of_nonneg_right b y.le,mul_le_mul_of_nonneg_right c x.le]
  unfold shiftPart
  linarith only [mul_nonneg r0.1 z,mul_pos (mul_pos logTwo_pos (Np h)) (mul_pos x y)]

theorem shift_max :
    shiftPart L d m ≤ 4*V m*(qx L d m*rx L d m) := by
  have h := a.core i
  have n := Np h
  have r0 := (W_fit h).1
  have x := a.l.trans_le (a.x_low i)
  have y := a.l.trans_le (a.y_low i)
  have p : logTwo*N m+FW m ≤ 4*V m := by
    have t := mul_le_mul_of_nonneg_right precise_two.2 n.le
    unfold N at *
    linarith only [t,(W_fit h).2,V1 h]
  have u : 0 ≤ V m*(1/2)*N m*qx L d m*rx L d m+FW m*N m*(qx L d m+rx L d m) := by
    have := Vp h
    positivity
  unfold shiftPart
  linarith only [u,mul_le_mul_of_nonneg_right p (mul_pos x y).le]

theorem diff_balance :
    (G (q L d) m-G (r L d) m)*(qx L d m*rx L d m)^2 =
      2*d*V d*shiftPart L d m := by
  have h := a.core i
  have u : G (q L d) m*qx L d m^2 = gx (q L d) m := G_eq a.qpos.le h
  have v : G (r L d) m*rx L d m^2 = gx (r L d) m := G_eq a.rpos.le h
  have w := gx_delta L d m
  rw [width,← Vt a.bias] at w
  linear_combination rx L d m^2*u-qx L d m^2*v+w

theorem spread :
    -(d*V d*V m*N m) ≤ (G (q L d) m-G (r L d) m)*(qx L d m*rx L d m) ∧
    (G (q L d) m-G (r L d) m)*(qx L d m*rx L d m) ≤ 8*d*V d*V m := by
  have u := a.l.trans_le (a.x_low i)
  have v := a.l.trans_le (a.y_low i)
  have b := mul_pos u v
  have t := (mul_pos a.bias.1 (Vp a.bias)).le
  constructor
  · apply le_of_mul_le_mul_right _ b
    linarith only [a.diff_balance i,mul_le_mul_of_nonneg_left (a.shift_min i) t]
  · apply le_of_mul_le_mul_right _ b
    linarith only [a.diff_balance i,mul_le_mul_of_nonneg_left (a.shift_max i) t]

theorem spread_scaled :
    -(8/25)*(d*V d*V m) ≤ (G (q L d) m-G (r L d) m)*L ∧
    (G (q L d) m-G (r L d) m)*L ≤ (1/16)*(d*V d*V m) := by
  have u := a.l.trans_le (a.x_low i)
  have v := a.l.trans_le (a.y_low i)
  have b := mul_pos u v
  have t := (mul_pos (mul_pos a.bias.1 (Vp a.bias)) (Vp (a.core i))).le
  have z := mul_le_mul (a.x_low i) (a.y_low i) a.l.le u.le
  have e : L*L ≤ qx L d m*rx L d m := z
  have s := a.spread i
  constructor
  · apply le_of_mul_le_mul_right _ b
    have m1 := mul_le_mul_of_nonneg_left (a.maxN i) a.l.le
    linarith only [mul_le_mul_of_nonneg_right s.1 a.l.le,
      mul_le_mul_of_nonneg_left m1 t,mul_le_mul_of_nonneg_left e t]
  · apply le_of_mul_le_mul_right _ b
    have y : 128*L ≤ qx L d m*rx L d m :=
      (mul_le_mul_of_nonneg_right a.large.le a.l.le).trans z
    linarith only [mul_le_mul_of_nonneg_right s.2 a.l.le,mul_le_mul_of_nonneg_left y t]
end Extreme

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

namespace Extreme
variable (a : Extreme L d) (i : m ∈ Ioc (0:ℝ) d)
include a i

theorem weighted :
    V m/4 ≤ e d*G (q L d) m+p d*G (r L d) m ∧
    e d*G (q L d) m+p d*G (r L d) m ≤ V m := by
  have h := a.core i
  have p0 := (p_pos a.bias.1).le
  have e0 := (e_pos a.bias.2).le
  constructor
  · have u := mul_le_mul a.mass (a.G_min i)
      (div_nonneg (Vp h).le (by norm_num)) p0
    linarith only [u,mul_nonneg e0 (Gpos a.qpos.le h).le]
  · have v := congrArg (fun x : ℝ => x*V m) (Rate.total d)
    dsimp only at v
    linarith only [v,mul_le_mul_of_nonneg_left (Gcap a.qpos.le h) e0,
      mul_le_mul_of_nonneg_left (Gcap a.rpos.le h) p0]

theorem offset :
    3/8*(d*V d*V m) ≤ d*(tilt L d*L)*(e d*G (q L d) m+p d*G (r L d) m) ∧
    d*(tilt L d*L)*(e d*G (q L d) m+p d*G (r L d) m) ≤ 16/5*(d*V d*V m) := by
  have p := Vp (a.core i)
  have u := a.weighted i
  have b := (mul_pos a.tilt_pos a.l).le
  have w := a.tilt_upper.trans a.spanN
  constructor
  · have x := mul_le_mul a.tilt_lower u.1 (by positivity) b
    linarith only [mul_le_mul_of_nonneg_left x a.bias.1.le]
  · have x := mul_le_mul w u.2 (le_trans (by positivity) u.1) (b.trans w)
    linarith only [mul_le_mul_of_nonneg_left x a.bias.1.le]

theorem drift_bounds :
    0 ≤ drift false L d m ∧
    drift false L d m*L ≤ 4*p d*e d*d*V d*V m := by
  have z := a.spread_scaled i
  have c := a.offset i
  have u := (mul_pos (p_pos a.bias.1) (e_pos a.bias.2)).le
  have v := (mul_pos (mul_pos a.bias.1 (Vp a.bias)) (Vp (a.core i))).le
  have k : drift false L d m*L =
      p d*e d*((G (q L d) m-G (r L d) m)*L +
        d*(tilt L d*L)*(e d*G (q L d) m+p d*G (r L d) m)) := by
    rw [drift,a.left_weight,a.right_weight]
    ring
  constructor
  · apply nonneg_of_mul_nonneg_left _ a.l
    rw [k]
    exact mul_nonneg u (by linarith only [z.1,c.1,v])
  · rw [k]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add z.2 c.2) u,mul_nonneg u v]

theorem quad_floor :
    p d*e d/12 ≤ E m*quad false L d m := by
  have p0 := p_pos a.bias.1
  have e0 := e_pos a.bias.2
  have h := a.core i
  have j := mul_le_mul a.discount (a.Z_min i) (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 2/3).trans a.discount)
  have y := mul_le_mul a.mass j (by norm_num) p0.le
  have z := mul_le_mul_of_nonneg_left y (mul_pos p0 e0).le
  have r := mul_nonneg (Ep h).le
    (mul_nonneg (mul_nonneg a.left_pos.le (sq_nonneg (e d))) (Gpos a.qpos.le h).le)
  rw [quad,a.right_weight]
  linarith only [z,r]
end Extreme

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

namespace Extreme
variable (a : Extreme L d) (i : m ∈ Ioc (0:ℝ) d)
include a i

theorem pp_floor :
    E m * V m^2 * X L d * X L m /4 ≤ pp false L d m (E m) := by
  have h := a.core i
  have z := Xp a.l.le h
  have t := Ep h
  have v := Vp h
  have g : 3*V m ≤ N m := by unfold N;linarith
  have j : V m^2/2 ≤ F m*N m := by
    linarith only [mul_le_mul (F_bounds h).1 g (by positivity) (Fp h).le]
  have b : X L d/2 ≤ L*y d+logTwo*N d := by
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (y_lower a.bias) a.l.le,
      mul_le_mul_of_nonneg_right log_half (Np a.bias).le]
  have u := mul_le_mul j b (half_pos a.xp).le (mul_pos (Fp h) (Np h)).le
  have k := mul_pos (mul_pos (mul_pos t (Fp h)) (Np h))
    (mul_pos (div_pos (mul_pos (j_pos a.bias.1) (k_pos a.bias)) (sp a.bias)) a.xp)
  simp only [pp,ramp,divisor,Bool.false_eq_true,↓reduceIte,zero_mul,zero_add,mul_one]
  linarith only [mul_le_mul_of_nonneg_left u (mul_pos t z).le,k]

theorem surplus_floor :
    s m*s d*E m*V m^2/8 ≤ L^2*surplus false L d m := by
  have h := a.core i
  have sm := sp h
  have sd := sp a.bias
  have g := Ep h
  have v := Vp h
  have c := Xp a.l.le h
  have u := a.xp
  have p : s m*s d*E m*V m^2/4 ≤ surplus false L d m*(qx L d m*rx L d m) := by
    apply le_of_mul_le_mul_right _ (mul_pos u c)
    have k := surplus_eq a.toSplitDomain i
    rw [show divisor false L = 1 from rfl] at k
    linarith only [k,mul_le_mul_of_nonneg_left (a.pp_floor i) (mul_pos sm sd).le]
  have x := a.l.trans_le (a.x_low i)
  have y := a.l.trans_le (a.y_low i)
  have z := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ s m*s d*E m*V m^2/4).trans p)
    (mul_pos x y)
  have w : qx L d m*rx L d m ≤ 2*L^2 := by
    linarith only [mul_le_mul (a.x_high i) (a.y_high i) y.le (x.le.trans (a.x_high i)),
      sq_nonneg L]
  linarith only [mul_le_mul_of_nonneg_left w z,p]
end Extreme

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

namespace Extreme
variable (a : Extreme L d) (i : m ∈ Ioc (0:ℝ) d)

include a i

theorem small_square : (m*drift false L d m)^2*L^2 ≤ s m*s d*p d*e d*V m^2/96 := by
  have sm := sp (a.core i)
  have sd := sp a.bias
  have u := p_pos a.bias.1
  have v := e_pos a.bias.2
  have t : 1536*p d*e d*V d^2 ≤ 1 := by
    have k := a.edge.small
    rw [pe d] at k
    linarith only [k]
  have b := a.drift_bounds i
  have c := pow_le_pow_left₀ (mul_nonneg b.1 a.l.le) b.2 2
  have y := mul_le_mul_of_nonneg_left t
    (show 0 ≤ s m*s d*p d*e d*V m^2 by positivity)
  have z := mul_le_mul_of_nonneg_left c sm.le
  unfold s at *
  linarith only [z,y]

theorem main_square : (m*drift false L d m)^2 ≤
    surplus false L d m*quad false L d m := by
  have h := a.core i
  have m1 := sp h
  have d1 := sp a.bias
  have t := Ep h
  have u := p_pos a.bias.1
  have v := e_pos a.bias.2
  have z := a.surplus_floor i
  have g : 0 ≤ L^2*surplus false L d m :=
    (by positivity : 0 ≤ s m*s d*E m*V m^2/8).trans z
  have k := mul_le_mul z (a.quad_floor i) (by positivity) g
  apply le_of_mul_le_mul_right _ (pow_pos a.l 2)
  apply le_trans (a.small_square i)
  apply le_of_mul_le_mul_right _ t
  linarith only [k]

theorem test : TestAt L (q L d) (r L d) (p d) (e d) (left false L d) (right false L d) m := by
  have h := a.core i
  refine ⟨_,_,_,_,supportsJ a.qpos.le h,supportsJ a.rpos.le h,(a.drift_bounds i).1,?_,
    a.main_square i⟩
  have z := div_pos (mul_pos (p_pos a.bias.1) (e_pos a.bias.2)) (show (0:ℝ) < 12 by norm_num)
  exact pos_of_mul_pos_right (z.trans_le (a.quad_floor i)) (Ep h).le

end Extreme

theorem outer_split {z : ℝ} (hz : 0 < z) (hu : z < 1/2)
    (a : Extreme (rate z) d) : Split J z d := by
  have p0 := a.bias.1
  have e0 := a.bias.2
  obtain ⟨_,_,g,v⟩ := split_logs hz hu p0 e0
  have t : rate (z*(1-d)) = r (rate z) d := by rw [v,r,Rate.k,sub_eq_add_neg]
  refine from_tests ⟨p0.le,e0.le⟩ e0 a.left_pos.le a.right_nonneg ?_ ?_
  · rw [g,t]
    exact a.pay.le
  · intro m m0
    rw [g,t]
    exact a.test m0

theorem all_split {z : ℝ} (hz : 0 < z) (hu : z < 1/2)
    (hd : 0 < d) (hi : d ≤ 1) : Split J z d := by
  rcases hi.eq_or_lt with e|e
  · rw [e];exact fixed_split hz hu
  rcases le_or_gt (2048*(1-d)*(1+rate z)^3) 1 with c|c
  · exact cut_split hz hu hd e c
  rcases le_total (k d) 24 with j|j
  · exact table_split hz hu ⟨hd,e⟩ j
  · exact outer_split hz hu ⟨⟨⟨hd,e⟩,(big_L hz hu).le,by simp⟩,⟨⟨hd,e⟩,j⟩,c⟩

end Division

end Argument.Pole
end

namespace Argument.Pole

theorem allRates : SplitRange J :=
  fun _ _ hp hu hd hi => Division.all_split hp hu hd hi

open FS in
theorem counted (n : ℕ) (f : (Fin n → Bool) → Bool) :
    varianceNum f ^ varianceNum f ≤ squareNum f ^ varianceNum f * 4 ^ totalNum f :=
  conditional_count shapeJ paysJ allRates f

end Argument.Pole
