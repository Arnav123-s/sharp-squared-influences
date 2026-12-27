-- SPDX-License-Identifier: Apache-2.0
import Proof.Supports

/-!
Comparing J with H. The degree-twelve polynomial estimate is uniform in the rate.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

noncomputable def u (x : ℝ) := logTwo-j x
noncomputable def v (x : ℝ) := logTwo+k x
noncomputable def b (L : ℝ) := Real.exp L-1
noncomputable def eta (L : ℝ) := 2*logTwo*b L-L
noncomputable def prod (L x : ℝ) := (L+u x)*(L+v x)
noncomputable def c (x : ℝ) := Eval.c (datum x)

theorem uv_pos (h : x ∈ Ioo (0:ℝ) 1) : 0 < u x ∧ 0 < v x :=
  ⟨sub_pos.mpr (j_lt h),add_pos logTwo_pos (k_pos h)⟩

theorem uv_z (x : ℝ) (h : x ∈ Ioo (0:ℝ) 1) : u x * v x = E x*Z x :=
  (mul_div_cancel₀ _ (Ep h).ne').symm

theorem uv_c (h : x ∈ Ioo (0:ℝ) 1) : u x+v x = 2*c x := by
  change logTwo-j x+(logTwo+k x) = 2*(logTwo+s x*(V x-y x))
  rw [jval h,kval h]
  ring

theorem uv_a (h : x ∈ Ioo (0:ℝ) 1) :
    p x*u x+e x*v x = E x*a0 x := by
  rw [p,u,e,v,jval h,kval h,yval h,E,a0,s]
  ring

theorem prod_expand (L : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    prod L x = L^2+2*L*c x+E x*Z x := by
  rw [prod,← uv_z x h]
  have e := congrArg (fun z : ℝ => L*z) (uv_c h)
  dsimp only at e
  linarith only [e]

theorem prod_pos (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    0 < prod L x := mul_pos (add_pos l (uv_pos h).1) (add_pos l (uv_pos h).2)

theorem eta_pos (l : 0 < L) : 0 < eta L := by
  have a := Real.add_one_le_exp L
  unfold eta b
  linarith only [mul_le_mul_of_nonneg_left a logTwo_pos.le,
    mul_lt_mul_of_pos_right log_bound l]

theorem drho (L : ℝ) : density L^2 * Real.exp L = density L := by
  rw [sq,mul_assoc,density,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem base_b (l : 0 < L) :
    (L+logTwo)*B (density L) = (2*density L-density L^2)*logTwo := by
  simpa only [den_rate] using B_id (Argument.den_pos L) (den_lt l).le

theorem denom_b (l : 0 < L) :
    (L+logTwo)*(B (density L)-density L^2) = density L^2*eta L := by
  rw [mul_sub,base_b l,eta,b]
  have g := congrArg (fun t : ℝ => 2*t*logTwo) (drho L)
  dsimp only at g
  linarith only [g]

theorem binomial (l : 0 < L) {z : ℝ} (pz : 0 < z) (hz : z < 1) :
    (L-Real.log z)*B (density L*(2*z)) =
      4*density L^2*logTwo*(z*b L+z*(1-z)) := by
  have d := Argument.den_pos L
  have k : Real.log (2/(density L*(2*z))) = L-Real.log z := by
    rw [show 2/(density L*(2*z)) = (density L*z)⁻¹ by field_simp;ring,
      Real.log_inv,Real.log_mul d.ne' pz.ne']
    simp [density]
    ring
  have p := (Real.log_neg pz hz)
  have g : L-Real.log z ≠ 0 := by linarith
  rw [B,k,mul_div_cancel₀ _ g,b]
  have w := congrArg (fun t : ℝ => 4*t*logTwo*z) (drho L)
  dsimp only at w
  linarith only [w]

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

theorem right_b (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    (L+u x)*B (rightArg L x) =
      4*density L^2*logTwo*(p x*b L+p x*e x) := by
  have i := binomial l (p_pos h.1) (by unfold p; linarith only [h.2])
  have g : Real.log (p x) = -u x := by
    rw [p,Real.log_div (x_right ⟨h.1.le,h.2⟩).ne' (by norm_num),u,logTwo,j]; ring
  rwa [g,sub_neg_eq_add,show 2*p x=1+x by unfold p;ring,
    show 1-p x=e x by linarith only [Rate.total x]] at i

theorem left_b (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    (L+v x)*B (leftArg L x) =
      4*density L^2*logTwo*(e x*b L+p x*e x) := by
  have i := binomial l (e_pos h.2) (by unfold e; linarith only [h.1])
  have g : Real.log (e x) = -v x := by
    rw [e,Real.log_div (sub_pos.mpr h.2).ne' (by norm_num),v,logTwo,k]; ring
  rwa [g,sub_neg_eq_add,show 2*e x=1-x by unfold e;ring,
    show 1-e x=p x by linarith only [Rate.total x],mul_comm (e x) (p x)] at i

theorem h_base (l : 0 < L) (x : ℝ) :
    (logTwo-H L x)*eta L*density L^2 =
    (L+logTwo)*(2*logTwo*density L^2*b L -
      L/2*(B (rightArg L x)+B (leftArg L x))) := by
  have t := H_rate (Argument.den_pos L) (den_lt l) x
  rw [den_rate,gainAt] at t
  change (B (density L)-density L^2)*H L x =
    L*((B (rightArg L x)+B (leftArg L x))/2 - B (density L)) at t
  rw [mul_assoc,mul_comm (eta L),← denom_b l]
  have r := base_b l
  have g : 2*logTwo*density L^2*b L = (L+logTwo)*B (density L)-logTwo*density L^2 := by
    rw [b,r]
    have j := congrArg (fun z : ℝ => 2*logTwo*z) (drho L)
    dsimp only at j
    linarith only [j]
  rw [g]
  have i := congrArg (fun z : ℝ => (L+logTwo)*z) t
  dsimp only at i
  linarith only [i]

theorem mixed (h : x ∈ Ioo (0:ℝ) 1) (L : ℝ) :
    2*b L*prod L x - 2*L*((p x*b L+p x*e x)*(L+v x)+
      (e x*b L+p x*e x)*(L+u x)) =
    E x*(2*b L*(L*a0 x+Z x)-L*(L+c x)) := by
  have pe : E x = 4*p x*e x := by unfold E s p e;ring
  have z := uv_z x h
  have a := uv_a h
  have j := uv_c h
  have w := Rate.total x
  unfold prod
  linear_combination 2*b L*z + 2*L*b L*a - 2*L*b L*(L+u x+v x)*w +
    L*(L+c x)*pe - 2*L*p x*e x*j

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

set_option maxHeartbeats 1500000 in
theorem h_expression (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    (logTwo-H L x)*eta L*prod L x =
    E x*logTwo*(L+logTwo)*(2*b L*(L*a0 x+Z x)-L*(L+c x)) := by
  apply mul_right_cancel₀ (pow_pos (Argument.den_pos L) 2).ne'
  have m := mixed h L
  unfold prod at *
  linear_combination
    (L+u x)*(L+v x)*h_base l x -
    (L+logTwo)*(L/2)*(L+v x)*right_b l h -
    (L+logTwo)*(L/2)*(L+u x)*left_b l h +
    (L+logTwo)*logTwo*density L^2*m

theorem j_expression (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    (logTwo-J L x)*X L x = E x*(L*a0 x+logTwo*N x) := by
  rw [J,w0,mrep h,sub_sub_eq_add_sub,sub_mul,add_mul,mul_assoc L,div_mul_cancel₀ _
    (Xp l.le h).ne']
  rw [X,E,a0]
  ring

noncomputable def P (x L : ℝ) := Eval.P0 (datum x)+Eval.P1 (datum x)*L+Eval.P2 (datum x)*L^2
noncomputable def Q0 (x : ℝ) := -logTwo*N x*Eval.uu (datum x)
noncomputable def Q (x L : ℝ) := Q0 x+Eval.Q1 (datum x)*L+Eval.Q2 (datum x)*L^2+F x*L^3
noncomputable def target (x L : ℝ) := 2*logTwo*b L*P x L+L*Q x L

theorem uu_eq (h : x ∈ Ioo (0:ℝ) 1) :
    Eval.uu (datum x) = V x^2-(V x-y x)*c x := by
  change E x*V x*(V x-a0 x)+y x*c x = _
  rw [c,Asym.c_eq h,E]
  ring

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

set_option maxHeartbeats 2500000 in
theorem combine_poly (L : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    logTwo*(L+logTwo)*(2*b L*(L*a0 x+Z x)-L*(L+c x))*X L x -
      (L*a0 x+logTwo*N x)*eta L*prod L x = s x*target x L := by
  have a : Eval.al (datum x) = a0 x := rfl
  have d : Eval.N (datum x) = N x := rfl
  have g : Eval.c (datum x) = c x := rfl
  have cv : c x = logTwo+s x*(V x-y x) := rfl
  rw [prod_expand L h,target,P,Q,Q0]
  simp only [Eval.P0,Eval.P1,Eval.P2,Eval.Q1,Eval.Q2,uu_eq h,a,d,g]
  dsimp only [datum]
  rw [cv,Zval h,yval h,a0,E,X,eta]
  ring

theorem comparison (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    (J L x-H L x)*eta L*prod L x*X L x = E x*s x*target x L := by
  linear_combination X L x * h_expression l h - eta L*prod L x * j_expression l h +
    E x * combine_poly L h

theorem corrected (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ target x L + L*F x*eta L*prod L x := by
  have g := (arcH l).upper (show x ∈ Icc (0:ℝ) 1 from ⟨h.1.le,h.2.le⟩)
  rw [H_one L l] at g
  have m : 0 ≤ logTwo*s x-H L x :=
    sub_nonneg.mpr (g.trans_eq (mul_comm _ _))
  apply nonneg_of_mul_nonneg_right _ (mul_pos (Ep h) (sp h))
  have k := mul_nonneg (mul_nonneg (mul_nonneg m (eta_pos l).le)
    (prod_pos l h).le) (Xp l.le h).le
  have u : (logTwo*s x-J L x)*X L x = L*(s x*E x*F x) := by
    rw [J,w0,sub_sub_cancel,mrep h,mul_assoc,div_mul_cancel₀ _ (Xp l.le h).ne']
  apply k.trans_eq
  linear_combination comparison l h + eta L*prod L x*u

theorem diff_poly (x : ℝ) :
    DifferentiableAt ℝ (P x) 0 ∧ DifferentiableAt ℝ (Q x) 0 ∧
      DifferentiableAt ℝ (prod · x) 0 := by
  unfold P Q prod
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem linear_floor (h : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ 2*logTwo*Eval.P0 (datum x) + Q0 x := by
  let f := fun L => target x L + L*F x*eta L*prod L x
  obtain ⟨a,c,m⟩ := diff_poly x
  have t : HasDerivAt b 1 0 := by
    simpa only [b,Real.exp_zero] using (Real.hasDerivAt_exp 0).sub_const 1
  have j := hasDerivAt_id' (0:ℝ)
  have z := ((t.const_mul (2*logTwo)).sub j)
  have k : HasDerivAt f (2*logTwo*Eval.P0 (datum x) + Q0 x) 0 := by
    apply ((((t.const_mul (2*logTwo)).mul a.hasDerivAt).add (j.mul c.hasDerivAt)).add
      (((j.mul_const (F x)).mul z).mul m.hasDerivAt)).congr_deriv
    simp [b,P,Q]
  have n := k.tendsto_slope_zero_right
  refine ge_of_tendsto n ?_
  have e : f 0 = 0 := by simp [f,target,b]
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [smul_eq_mul,zero_add,e,sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (show 0 < y from hy))) (corrected hy h)

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

noncomputable def tail : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) Real.exp
    (fun n prev z => prev z-z^n/(n.factorial : ℝ))

theorem tail_z : tail 0 = Real.exp := rfl
theorem tail_s (n : ℕ) : tail (n+1) = fun z => tail n z-z^n/(n.factorial : ℝ) := rfl

noncomputable def adjacent (n : ℕ) (z : ℝ) := z*tail n z-((n:ℝ)+1)*tail (n+1) z

theorem tail_zero (n : ℕ) : tail (n+1) 0 = 0 := by
  induction n with
  | zero => simp [tail_z,tail_s]
  | succ n ih => simp [tail_s (n+1),ih]

theorem dtail (n : ℕ) (z : ℝ) :
    HasDerivAt (tail (n+1)) (tail n z) z := by
  induction n with
  | zero =>
    simpa only [tail_z,tail_s,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using
      (Real.hasDerivAt_exp z).sub_const 1
  | succ n ih =>
    apply (ih.sub (((hasDerivAt_id' z).pow (n+1)).div_const
      ((n+1).factorial:ℝ))).congr_deriv
    rw [tail_s,Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel,mul_one]
    have k : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ k]

theorem tail_nonneg (n : ℕ) (l : 0 ≤ L) : 0 ≤ tail n L := by
  induction n generalizing L with
  | zero => exact (Real.exp_pos _).le
  | succ n ih =>
    rw [← tail_zero n]
    exact grow_core (df:=tail n) l (fun z _ => dtail n z) (fun z t => ih t.1)

theorem adjacent_zero (n : ℕ) : adjacent n 0 = 0 := by simp [adjacent,tail_zero]

theorem d_adjacent (n : ℕ) (z : ℝ) :
    HasDerivAt (adjacent (n+1)) (adjacent n z) z := by
  apply (((hasDerivAt_id' z).mul (dtail n z)).sub
    ((dtail (n+1) z).const_mul ((↑(n+1:ℕ):ℝ)+1))).congr_deriv
  rw [adjacent,Nat.cast_add,Nat.cast_one]
  ring

theorem d_zeroth (z : ℝ) :
    HasDerivAt (adjacent 0) (z*Real.exp z) z := by
  apply (((hasDerivAt_id' z).mul (Real.hasDerivAt_exp z)).sub
    ((dtail 0 z).const_mul ((↑(0:ℕ):ℝ)+1))).congr_deriv
  norm_num [tail_z,tail_s]

theorem adjacent_nonneg (n : ℕ) (l : 0 ≤ L) : 0 ≤ adjacent n L := by
  rw [← adjacent_zero n]
  induction n generalizing L with
  | zero =>
    exact grow_core (df:=fun z => z*Real.exp z) l (fun z _ => d_zeroth z)
      (fun z t => mul_nonneg t.1 (Real.exp_pos _).le)
  | succ n ih =>
    apply grow_core (df:=adjacent n) l (fun z _ => d_adjacent n z)
    intro z t
    simpa only [adjacent_zero] using ih t.1

theorem tail_combined (p a r : ℝ) (l : 0 ≤ L)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (har : 0 ≤ a+14*r) :
    0 ≤ p*tail 15 L + a*L*tail 14 L + r*L^2*tail 13 L := by
  have e := adjacent_nonneg 13 l
  rw [adjacent] at e
  norm_num at e
  linarith only [mul_nonneg hp (tail_nonneg 15 l),
    mul_nonneg (mul_nonneg har l) (tail_nonneg 14 l),mul_le_mul_of_nonneg_left e (mul_nonneg hr l)]

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}
noncomputable def floorPoly (L : ℝ) :=
  (159/1000)+
  (53/250)*L^1+
  (3/40)*L^2+
  (-1820669/80000000)*L^3+
  (-3505943/1200000000)*L^4+
  (-678889/3600000000)*L^5+
  (8129/450000000)*L^6+
  (651743/80640000000)*L^7+
  (188767/120960000000)*L^8+
  (180179/806400000000)*L^9+
  (320717/12096000000000)*L^10+
  (233621/85536000000000)*L^11+
  (7800181/31135104000000000)*L^12

noncomputable def quotientPoly (L : ℝ) :=
  (9684704108829942708137/1402038963287359488000000)+
  (750003170522321376329/58418290136973312000000)*L^1+
  (717545222183561216761/81136514079129600000000)*L^2+
  (5488203868433407783/2535516064972800000000)*L^3+
  (649862397924099349/1690344043315200000000)*L^4+
  (87250858525043/1565133373440000000)*L^5+
  (16162395209011/2347700060160000000)*L^6+
  (179769023737/244552089600000000)*L^7+
  (1306980697/19408896000000000)*L^8+
  (939238219/186810624000000000)*L^9+
  (7800181/31135104000000000)*L^10

set_option maxHeartbeats 1600000 in
theorem floor_pos (l : 0 ≤ L) : 0 < floorPoly L := by
  have f : floorPoly L = (L-55/12)^2*quotientPoly L+(112194166968672245805343/8075744428535190650880000)+(1576423215238198476277/280407792657471897600000)*L := by
    unfold floorPoly quotientPoly
    ring
  rw [f]
  unfold quotientPoly
  positivity

noncomputable def coeffAt (p a r : ℝ) (i : ℕ) :=
  2*logTwo*(p/((i:ℝ)+1)+a+i*r)

structure Floors (p a r w : ℝ) : Prop where
  scale : 0 ≤ w
  p0 : 0 ≤ p
  p2 : 0 ≤ r-w*(1896/10000)
  back : 0 ≤ r-p*(1/30)-w*(1411/10000)
  down : 0 ≤ p*(1/5)+a+4*r+w*(394/1000)

namespace Floors
variable {p a r w : ℝ} (g : Floors p a r w)
include g

theorem sign : 0 ≤ a+14*r := by
  linarith only [g.p2,g.back,g.down,g.scale]

theorem rpos : 0 ≤ r := by linarith only [g.p2,g.scale]

theorem bound {m : ℝ} {i : ℕ}
    (u : m*w ≤ p/((i:ℝ)+1)+a+i*r) {y : ℝ}
    (d : y ≤ 2*logTwo*m) : w*y ≤ coeffAt p a r i := by
  unfold coeffAt
  linarith only [mul_le_mul_of_nonneg_left u logTwo_pos.le,
    mul_le_mul_of_nonneg_left d g.scale]

theorem c4 : w*(-5462007/10000000) ≤ coeffAt p a r 4 := by
  apply g.bound (m:=(-394/1000 + (0*(-1)/5)*(1896/10000) + (0/5)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.2]

theorem c5 : w*(-3505943/10000000) ≤ coeffAt p a r 5 := by
  apply g.bound (m:=(-394/1000 + (1*(0)/6)*(1896/10000) + (6/6)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.2]

theorem c6 : w*(-678889/5000000) ≤ coeffAt p a r 6 := by
  apply g.bound (m:=(-394/1000 + (2*(1)/7)*(1896/10000) + (12/7)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.2]

theorem c7 : w*(56903/625000) ≤ coeffAt p a r 7 := by
  apply g.bound (m:=(-394/1000 + (3*(2)/8)*(1896/10000) + (18/8)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c8 : w*(651743/2000000) ≤ coeffAt p a r 8 := by
  apply g.bound (m:=(-394/1000 + (4*(3)/9)*(1896/10000) + (24/9)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c9 : w*(566301/1000000) ≤ coeffAt p a r 9 := by
  apply g.bound (m:=(-394/1000 + (5*(4)/10)*(1896/10000) + (30/10)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c10 : w*(1621611/2000000) ≤ coeffAt p a r 10 := by
  apply g.bound (m:=(-394/1000 + (6*(5)/11)*(1896/10000) + (36/11)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c11 : w*(10583661/10000000) ≤ coeffAt p a r 11 := by
  apply g.bound (m:=(-394/1000 + (7*(6)/12)*(1896/10000) + (42/12)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c12 : w*(1635347/1250000) ≤ coeffAt p a r 12 := by
  apply g.bound (m:=(-394/1000 + (8*(7)/13)*(1896/10000) + (48/13)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]

theorem c13 : w*(7800181/5000000) ≤ coeffAt p a r 13 := by
  apply g.bound (m:=(-394/1000 + (9*(8)/14)*(1896/10000) + (54/14)*(1411/10000)))
  · push_cast
    linarith only [g.p2,g.back,g.down]
  · linarith only [precise_two.1]
end Floors
end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

noncomputable def remaining (p a r L : ℝ) :=
  coeffAt p a r 4*L^3/24 +
  coeffAt p a r 5*L^4/120 +
  coeffAt p a r 6*L^5/720 +
  coeffAt p a r 7*L^6/5040 +
  coeffAt p a r 8*L^7/40320 +
  coeffAt p a r 9*L^8/362880 +
  coeffAt p a r 10*L^9/3628800 +
  coeffAt p a r 11*L^10/39916800 +
  coeffAt p a r 12*L^11/479001600 +
  coeffAt p a r 13*L^12/6227020800

set_option maxHeartbeats 4000000 in
theorem floor_estimate {p a r w A B C : ℝ} (g : Floors p a r w)
    (ha : 0 ≤ A-w*(159/1000)) (hb : 0 ≤ B-w*(212/1000))
    (hc : 0 ≤ C-w*(75/1000)) (l : 0 ≤ L) :
    w*floorPoly L ≤ A+B*L+C*L^2+remaining p a r L := by
  unfold floorPoly remaining
  linarith only [ha,mul_nonneg hb l,mul_nonneg hc (sq_nonneg L),
    mul_le_mul_of_nonneg_right g.c4 (pow_nonneg l 3),
    mul_le_mul_of_nonneg_right g.c5 (pow_nonneg l 4),
    mul_le_mul_of_nonneg_right g.c6 (pow_nonneg l 5),
    mul_le_mul_of_nonneg_right g.c7 (pow_nonneg l 6),
    mul_le_mul_of_nonneg_right g.c8 (pow_nonneg l 7),
    mul_le_mul_of_nonneg_right g.c9 (pow_nonneg l 8),
    mul_le_mul_of_nonneg_right g.c10 (pow_nonneg l 9),
    mul_le_mul_of_nonneg_right g.c11 (pow_nonneg l 10),
    mul_le_mul_of_nonneg_right g.c12 (pow_nonneg l 11),
    mul_le_mul_of_nonneg_right g.c13 (pow_nonneg l 12)]

set_option maxHeartbeats 5000000 in
theorem exact_series (L x : ℝ) :
    target x L = (2*logTwo*Eval.P0 (datum x)+Q0 x)*L +
    L^2*(Eval.firstA (datum x)+Eval.secondA (datum x)*L+Eval.thirdA (datum x)*L^2+
      remaining (Eval.P0 (datum x)) (Eval.P1 (datum x)) (Eval.P2 (datum x)) L) +
    2*logTwo*(Eval.P0 (datum x)*tail 15 L+Eval.P1 (datum x)*L*tail 14 L+
      Eval.P2 (datum x)*L^2*tail 13 L) := by
  unfold target P Q b remaining Eval.firstA Eval.secondA Eval.thirdA
  rw [show (datum x).h = logTwo from rfl, show (datum x).F = F x from rfl]
  norm_num [tail_z,tail_s,Nat.factorial,coeffAt]
  ring

end Major

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Major
open Filter Topology
variable {L x : ℝ}

theorem positive_floors (h : x ∈ Ioo (0:ℝ) 1) :
    Floors (Eval.P0 (datum x)) (Eval.P1 (datum x)) (Eval.P2 (datum x))
      (Eval.WW (datum x)) := by
  have c := universal_good h
  refine ⟨?_,?_,c.c10,c.c11,c.c12⟩
  · change 0 ≤ V x*(3+2*V x)*(1/5)
    have := Vp h
    positivity
  · change 0 ≤ N x*logTwo*Z x
    have e := mul_pos (Np h) logTwo_pos
    exact (mul_pos e (div_pos (mul_pos (uv_pos h).1 (uv_pos h).2) (Ep h))).le

theorem combined_sign (l : 0 < L) (h : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ target x L := by
  have g := positive_floors h
  have c := universal_good h
  have e := floor_estimate (A:=Eval.firstA (datum x)) (B:=Eval.secondA (datum x))
    (C:=Eval.thirdA (datum x)) g c.c07 c.c08 c.c09 l.le
  have a := (mul_nonneg g.scale (floor_pos l.le).le).trans e
  have b := tail_combined _ _ _ l.le g.p0 g.rpos g.sign
  rw [exact_series]
  exact add_nonneg (add_nonneg (mul_nonneg (linear_floor h) l.le)
    (mul_nonneg (sq_nonneg L) a)) (mul_nonneg (mul_pos (by norm_num) logTwo_pos).le b)

theorem bound_H (l : 0 < L) (h : x ∈ Icc (0:ℝ) 1) :
    H L x ≤ J L x := by
  rcases h.1.eq_or_lt with a|a
  · simp [← a,H_zero,Jzero]
  rcases h.2.eq_or_lt with d|d
  · rw [d,H_one L l,Jone]
  have u : x ∈ Ioo (0:ℝ) 1 := ⟨a,d⟩
  have y := comparison l u
  have v := mul_nonneg (mul_pos (Ep u) (sp u)).le (combined_sign l u)
  rw [← y] at v
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left v (Xp l.le u)) (prod_pos l u)) (eta_pos l)

end Major

theorem paysJ : Pays J := by
  intro p x h v u _
  have t := Major.bound_H (rate_pos h v) u
  change rate p * gainAt p x ≤ _
  rw [← H_rate h v]
  exact mul_le_mul_of_nonneg_left t (sub_nonneg.mpr (B_gt_sq h v).le)

end Argument.Pole
end
