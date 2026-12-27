-- SPDX-License-Identifier: Apache-2.0
import Proof.Signs

/-!
Derivatives of the rational majorant J as a function of bias.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x L : ℝ}

noncomputable def M (x : ℝ) := logTwo*s x-D x
noncomputable def X (L x : ℝ) := L+N x
noncomputable def M1 (x : ℝ) := 2*logTwo*x-t x
noncomputable def M2 (x : ℝ) := 2*logTwo-1/E x
noncomputable def M3 (x : ℝ) := -(2*x/E x^2)
noncomputable def X1 (x : ℝ) := 3*(x*Ux x/E x)
noncomputable def X2 (x : ℝ) := 6*R x/E x^2
noncomputable def X3 (x : ℝ) := 6*(4*s x+E x*(1-3*R x))/(x*E x^3)

theorem Xp (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    0 < X L x := add_pos_of_nonneg_of_pos hl (Np h)

theorem dM (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt M (M1 x) x := by
  apply ((((hasDerivAt_id' x).pow 2).const_mul logTwo).sub
    (dD ⟨h.1.le,h.2⟩)).congr_deriv
  simp [M1]
  ring

theorem dM1 (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt M1 (M2 x) x := by
  apply (((hasDerivAt_id' x).const_mul (2*logTwo)).sub
    (Argument.Rate.dt ⟨h.1.le,h.2⟩)).congr_deriv
  rw [mul_one]
  rfl

theorem dE (x : ℝ) : HasDerivAt E (-(2*x)) x := by
  simpa [E,s] using ((hasDerivAt_id' x).pow 2).const_sub 1

theorem dM2 (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt M2 (M3 x) x := by
  apply (((hasDerivAt_const x (1:ℝ)).div (dE x) (Ep h).ne').const_sub
    (2*logTwo)).congr_deriv
  rw [M3]
  ring

theorem dV (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt V (x*Ux x/E x) x := by
  apply ((Argument.Rate.dt ⟨h.1.le,h.2⟩).div (hasDerivAt_id' x) h.1.ne').congr_deriv
  change (1/E x*x-t x*1)/x^2 = _
  rw [← Vt h,Ux,W,s]
  have e := Ep h
  have p := h.1
  field_simp
  ring

theorem dX (L : ℝ) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (X L) (X1 x) x :=
  (((dV h).const_mul 3).add_const (699/512)).const_add L

theorem dW (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt W (2*x*V x-x*Ux x) x := by
  apply (((dE x).mul (dV h)).const_sub 1).congr_deriv
  rw [mul_div_cancel₀ _ (Ep h).ne']
  ring

theorem dUx (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Ux ((2*V x-3*Ux x)/x) x := by
  apply ((dW h).div ((hasDerivAt_id' x).pow 2) (sp h).ne').congr_deriv
  rw [← sU h,s]
  have := h.1
  norm_num
  field_simp
  ring

theorem dX1 (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt X1 (X2 x) x := by
  apply ((((hasDerivAt_id' x).mul (dUx h)).div (dE x)
    (Ep h).ne').const_mul 3).congr_deriv
  rw [mul_div_cancel₀ _ h.1.ne',X2,R]
  have := Ep h
  have k : x^2*Ux x = 1-E x*V x := sU h
  field_simp
  linarith only [k]

theorem dR (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt R (2*x*Ux x-E x*((2*V x-3*Ux x)/x)) x := by
  apply (((dE x).mul (dUx h)).const_sub 1).congr_deriv
  ring

theorem dX2 (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt X2 (X3 x) x := by
  apply (((dR h).const_mul 6).div ((dE x).pow 2) (pow_pos (Ep h) 2).ne').congr_deriv
  rw [X3,R,s]
  have a := Ep h
  have b := h.1
  have k : x^2*Ux x = 1-E x*V x := sU h
  have k1 := congrArg (fun u : ℝ => E x*u) k
  dsimp only at k1
  norm_num
  field_simp
  linear_combination -12*x*E x^4*k1

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

noncomputable def w0 (L x : ℝ) := M x/X L x
noncomputable def w1 (L x : ℝ) := (M1 x-w0 L x*X1 x)/X L x
noncomputable def w2 (L x : ℝ) := (M2 x-w0 L x*X2 x-2*w1 L x*X1 x)/X L x
noncomputable def w3 (L x : ℝ) := (M3 x-w0 L x*X3 x-3*w1 L x*X2 x-3*w2 L x*X1 x)/X L x

noncomputable def J (L x : ℝ) := logTwo*s x-L*w0 L x
noncomputable def J1 (L x : ℝ) := 2*logTwo*x-L*w1 L x
noncomputable def J2 (L x : ℝ) := 2*logTwo-L*w2 L x
noncomputable def J3 (L x : ℝ) := -L*w3 L x

variable {x L : ℝ}

theorem div_alt {u v : ℝ → ℝ} {a b : ℝ}
    (f : HasDerivAt u a x) (g : HasDerivAt v b x) (p : 0 < v x) :
    HasDerivAt (fun z => u z/v z) ((a-u x/v x*b)/v x) x := by
  apply (f.div g p.ne').congr_deriv
  field_simp
  ring_nf
  exact Or.inl trivial

theorem dw0 (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (w0 L) (w1 L x) x := div_alt (dM h) (dX L h) (Xp hl h)

theorem dw1 (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (w1 L) (w2 L x) x := by
  apply (div_alt ((dM1 h).sub ((dw0 hl h).mul (dX1 h))) (dX L h)
    (Xp hl h)).congr_deriv
  change (M2 x-(w1 L x*X1 x+w0 L x*X2 x)-w1 L x*X1 x)/X L x = _
  rw [w2]
  ring

theorem dw2 (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (w2 L) (w3 L x) x := by
  apply (div_alt (((dM2 h).sub ((dw0 hl h).mul (dX2 h))).sub
    (((dw1 hl h).const_mul 2).mul (dX1 h))) (dX L h) (Xp hl h)).congr_deriv
  change (M3 x-(w1 L x*X2 x+w0 L x*X3 x)-
    (2*w2 L x*X1 x+2*w1 L x*X2 x)-w2 L x*X1 x)/X L x = _
  rw [w3]
  ring

theorem dJ (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (J L) (J1 L x) x := by
  apply ((((hasDerivAt_id' x).pow 2).const_mul logTwo).sub
    ((dw0 hl h).const_mul L)).congr_deriv
  simp [J1]
  ring

theorem dJ1 (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (J1 L) (J2 L x) x := by
  apply (((hasDerivAt_id' x).const_mul (2*logTwo)).sub
    ((dw1 hl h).const_mul L)).congr_deriv
  rw [mul_one]
  rfl

theorem dJ2 (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (J2 L) (J3 L x) x := by
  apply (((dw2 hl h).const_mul L).const_sub (2*logTwo)).congr_deriv
  rw [J3,neg_mul]

theorem Jzero (L : ℝ) : J L 0 = 0 := by simp [J,w0,M,s,D0]
theorem J1zero (L : ℝ) : J1 L 0 = 0 := by simp [J1,w1,M1,w0,M,s,D0,t0]
theorem Jone (L : ℝ) : J L 1 = logTwo := by
  simp [J,w0,M,s,D,j,logTwo,show (1:ℝ)+1=2 by norm_num]

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x L : ℝ}

theorem F_bounds (h : x ∈ Ioo (0:ℝ) 1) : V x/6 ≤ F x ∧ F x ≤ V x/2 := by
  have c := universal_good h
  have u : 0 ≤ F x-V x*(1/6) := c.c02
  have v : 0 ≤ V x*(1/2)-F x := c.c03
  constructor <;> linarith only [u,v]
theorem Fp (h : x ∈ Ioo (0:ℝ) 1) : 0 < F x :=
  lt_of_lt_of_le (div_pos (Vp h) (by norm_num)) (F_bounds h).1
theorem Up (h : x ∈ Ioo (0:ℝ) 1) : 0 ≤ Ux x := (universal_good h).c04
theorem Wp (h : x ∈ Ioo (0:ℝ) 1) : 0 ≤ W x := by
  rw [← sU h]
  exact mul_nonneg (sp h).le (Up h)
theorem Wl (h : x ∈ Ioo (0:ℝ) 1) : W x ≤ 1 :=
  sub_le_self _ (mul_nonneg (Ep h).le (Vp h).le)
theorem y_lower (h : x ∈ Ioo (0:ℝ) 1) : 1/2 ≤ y x := by
  rw [y,le_div_iff₀ (sp h),s]
  linarith only [D_lower ⟨h.1.le,h.2⟩]

theorem mrep (h : x ∈ Ioo (0:ℝ) 1) : M x = s x*E x*F x := by
  rw [mul_assoc,EF h,mul_sub,sD h,M,mul_comm logTwo]
theorem Mp (h : x ∈ Ioo (0:ℝ) 1) : 0 < M x := by
  rw [mrep h]
  exact mul_pos (mul_pos (sp h) (Ep h)) (Fp h)

theorem Jplus (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    J L x = D x+M x*N x/X L x := by
  rw [J,w0,← mul_div_assoc]
  have u := Xp hl h
  field_simp
  rw [X,M]
  ring

theorem J_bounds (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    D x ≤ J L x ∧ J L x ≤ logTwo*s x := by
  constructor
  · rw [Jplus hl h]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Mp h).le (Np h).le) (Xp hl h).le)
  · exact sub_le_self _ (mul_nonneg hl (div_nonneg (Mp h).le (Xp hl h).le))

theorem Jin (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    J L x = s x*(y x+E x*F x*N x/X L x) := by
  rw [Jplus hl h,mrep h,mul_add,sD h]
  ring

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {L x : ℝ}

noncomputable def lead (L x : ℝ) := (2*logTwo-V x)*X L x-3*F x*W x
noncomputable def bend (L x : ℝ) := (2*logTwo*E x-1)*X L x^2-
  6*(s x*F x*R x*X L x+lead L x*W x)
noncomputable def cube (L x : ℝ) := X L x^3+3*F x*(4*s x+E x*(1-3*R x))*X L x^2+
  9*lead L x*R x*X L x+9/2*bend L x*Ux x

theorem lead_eq (l : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    w1 L x = x*lead L x / X L x^2 := by
  rw [w1,M1,w0,mrep h,X1,← Vt h,lead,← sU h]
  have g := Xp l h
  have p := Ep h
  field_simp
  ring_nf

theorem bend_eq (l : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    w2 L x = bend L x / (E x * X L x^3) := by
  rw [w2,M2,w0,mrep h,X2,X1,lead_eq l h,bend,← sU h,s]
  have g := Xp l h
  have p := Ep h
  field_simp
  ring_nf

set_option maxHeartbeats 1000000 in
theorem cube_eq (l : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    w3 L x = -2*x*cube L x / (E x^2 * X L x^4) := by
  rw [w3,M3,w0,mrep h,X3,X2,X1,lead_eq l h,bend_eq l h,cube,s]
  have g := Xp l h
  have p := Ep h
  have a := h.1
  field_simp
  ring_nf

set_option maxHeartbeats 900000 in
theorem cube_expand (h : x ∈ Ioo (0:ℝ) 1) :
    cube L x = X L x * (L * (X L x+Eval.delta (datum x)) +
      Eval.gamma (datum x)) + 81*s x^2*F x*Ux x^3 := by
  let A := 9/2*(2*logTwo*E x-1)*Ux x + 9*(2*logTwo-V x)*R x+
    3*F x*(4*s x+E x*(1-3*R x))
  let B := 27*s x*Ux x*((2*logTwo-V x)*Ux x+2*F x*R x)
  have de : Eval.delta (datum x) = N x+A := by
    change N x+9/2*(2*logTwo*E x-1)*Ux x+9*(2*logTwo-V x)*R x+
      3*F x*(4*s x+E x*(1-3*R x)) = _
    unfold A;ring
  have ga : Eval.gamma (datum x) = N x*Eval.delta (datum x)-B := rfl
  have r : cube L x = X L x*(X L x^2+A*X L x-B) + 81*s x^2*F x*Ux x^3 := by
    rw [cube,bend,lead,← sU h]
    unfold A B
    ring
  rw [r,ga,de]
  unfold X
  ring

theorem J3pos (l : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ J3 L x := by
  have a := Xp l h
  have b := Ep h
  have c := Fp h
  have d := Up h
  have z := h.1
  have f : 0 ≤ Eval.delta (datum x) := (universal_good h).c05
  have g : 0 ≤ Eval.gamma (datum x) := (universal_good h).c06
  rw [J3,cube_eq l h,cube_expand h,neg_mul,neg_mul,neg_mul,neg_div,mul_neg,neg_neg]
  positivity

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

noncomputable def G (L x : ℝ) := J1 L x/(2*x)
noncomputable def C2 (L x : ℝ) := J2 L x/2
noncomputable def FW (x : ℝ) := (3/2)*F x*W x
noncomputable def KD (x : ℝ) := N x*(1/2)+3*((2*logTwo-V x)*W x+F x*(s x-E x*W x))
noncomputable def MB (x : ℝ) := 9*F x*W x*W x
noncomputable def gx (L x : ℝ) := logTwo*N x*X L x+L*(V x*(1/2)*X L x+FW x)
noncomputable def ey (L x : ℝ) := logTwo*N x*E x*(X L x*X L x)+L*(1/2)*L*X L x+
  L*KD x*X L x-L*MB x

variable {x L : ℝ}

theorem gform (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    G L x = gx L x / X L x^2 := by
  rw [G,J1,lead_eq hl h,lead,gx,FW]
  have a := Xp hl h
  have b := h.1
  field_simp
  unfold X
  ring

set_option maxHeartbeats 800000 in
theorem eform (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    C2 L x = ey L x/(E x*X L x^3) := by
  have s1 : s x*R x = s x-E x*W x := by rw [R,← sU h];ring
  have b : s x*F x*R x = F x*(s x-E x*W x) := by rw [← s1];ring
  rw [C2,J2,bend_eq hl h,bend,b,lead,ey,MB,KD]
  have a := Xp hl h
  have c := Ep h
  field_simp
  unfold X
  ring

theorem W_fit (h : x ∈ Ioo (0:ℝ) 1) : 0 ≤ FW x ∧ FW x ≤ (3/4)*V x := by
  have g := Fp h
  have w := Wp h
  have b := mul_le_of_le_one_right (show 0 ≤ (3/2)*F x by positivity) (Wl h)
  unfold FW
  exact ⟨by positivity,by linarith only [b,(F_bounds h).2]⟩

theorem KD_nonneg (h : x ∈ Ioo (0:ℝ) 1) : 0 ≤ KD x := (universal_good h).c01

theorem MB_range (h : x ∈ Ioo (0:ℝ) 1) : 0 ≤ MB x ∧ MB x ≤ 9/2*V x := by
  have u := Wl h
  have g := Fp h
  have v := Wp h
  unfold MB
  refine ⟨by positivity,?_⟩
  have b := mul_le_of_le_one_right (show 0 ≤ 9*F x*W x by positivity) u
  linarith only [b,(F_bounds h).2,mul_le_of_le_one_right (show 0 ≤ 9*F x by positivity) u]

theorem gx_pos (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : 0 < gx L x := by
  have a := Xp hl h
  have b := Np h
  have c := Vp h
  have w := (W_fit h).1
  have t := logTwo_pos
  unfold gx
  positivity

theorem Gpos (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : 0 < G L x := by
  rw [gform hl h]
  exact div_pos (gx_pos hl h) (pow_pos (Xp hl h) 2)

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {L x : ℝ}

theorem gterm (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    V x*(1/2)*X L x+FW x ≤ 11/16*V x*X L x := by
  have p : 4 ≤ X L x := by unfold X N;linarith only [hl,V1 h]
  linarith only [(W_fit h).2,mul_le_mul_of_nonneg_left p (Vp h).le]

theorem hmix (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) :
    G L x*X L x ≤ logTwo*N x+L*(11/16*V x) := by
  have g := Xp hl h
  rw [gform hl h,gx,sq,← div_div]
  rw [div_mul_cancel₀ _ g.ne',div_le_iff₀ g]
  linarith only [mul_le_mul_of_nonneg_left (gterm hl h) hl]

theorem genv (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) {u : ℝ}
    (u1 : logTwo ≤ u) (u2 : 11/16*V x ≤ u) : G L x ≤ u := by
  apply le_of_mul_le_mul_right _ (Xp hl h)
  refine (hmix hl h).trans ?_
  rw [X]
  linarith only [mul_le_mul_of_nonneg_right u1 (Np h).le,mul_le_mul_of_nonneg_left u2 hl]

theorem Gcap (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : G L x ≤ V x :=
  genv hl h (by linarith only [precise_two.2,V1 h]) (by linarith only [V1 h])

theorem Grate (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) : G L x ≤ 1+L := by
  apply le_of_mul_le_mul_right _ (Xp hl h)
  refine (hmix hl h).trans ?_
  have v : 11/16*V x ≤ X L x := by unfold X N; linarith only [hl,V1 h]
  have a := mul_le_mul_of_nonneg_left v hl
  have b := mul_le_mul_of_nonneg_right precise_two.2 (Np h).le
  have r := Np h
  unfold X at *
  linarith only [a,b,r,hl]

theorem Gsmall (hl : 0 ≤ L) (h : x ∈ Ioo (0:ℝ) 1) (k : x ≤ 51/100) :
    G L x ≤ 1 := by
  have p : 11/16 ≤ E x := by
    unfold E s
    linarith only [pow_le_pow_left₀ h.1.le k 2]
  exact genv hl h (by linarith only [precise_two.2])
    ((mul_le_mul_of_nonneg_right p (Vp h).le).trans (sub_nonneg.mp (Wp h)))

theorem J1G (L : ℝ) (h : x ∈ Ioo (0:ℝ) 1) : J1 L x = 2*x*G L x :=
  (mul_div_cancel₀ _ (mul_pos (by norm_num) h.1).ne').symm

theorem Jbound (hl : 0 ≤ L) (h : x ∈ Ico (0:ℝ) 1) :
    0 ≤ J1 L x ∧ J1 L x ≤ 2*t x := by
  rcases h.1.eq_or_lt with e|e
  · simp [← e,J1zero,t0]
  have u : x ∈ Ioo (0:ℝ) 1 := ⟨e,h.2⟩
  rw [J1G L u,← Vt u,← mul_assoc]
  exact ⟨(mul_pos (by positivity) (Gpos hl u)).le,
    mul_le_mul_of_nonneg_left (Gcap hl u) (by positivity)⟩

end Argument.Pole
end
