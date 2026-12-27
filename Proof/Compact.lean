-- SPDX-License-Identifier: Apache-2.0
import Proof.Comparison
import Proof.Combine00
import Proof.Combine01
import Proof.Combine02
import Proof.Combine10
import Proof.Combine11
import Proof.Combine12
import Proof.Combine20
import Proof.Combine21
import Proof.Combine22

/-!
The split inequality for −log(1−d) ≤ 24, obtained from all nine sectors.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

noncomputable def qx (L d m : ℝ) := X (q L d) m
noncomputable def rx (L d m : ℝ) := X (r L d) m
noncomputable def ramp (fin : Bool) (L : ℝ) := if fin then 5-L else 0
noncomputable def divisor (fin : Bool) (L : ℝ) := if fin then 16*L*L else 1
noncomputable def bot (f : Bool) (L d : ℝ) := X L d * V d * divisor f L
noncomputable def plus (f : Bool) (L d : ℝ) := 2*(F d*N d)*divisor f L+2*ramp f L*r L d*X L d
noncomputable def minus (f : Bool) (L d : ℝ) := 2*(F d*N d)*divisor f L+2*ramp f L*q L d*X L d
noncomputable def an (f : Bool) (L d : ℝ) := bot f L d + d*e d*plus f L d
noncomputable def bn (f : Bool) (L d : ℝ) := bot f L d - d*p d*minus f L d
noncomputable def left (f : Bool) (L d : ℝ) := p d*an f L d/bot f L d
noncomputable def right (f : Bool) (L d : ℝ) := e d*bn f L d/bot f L d
noncomputable def pp (f : Bool) (L d m w : ℝ) :=
  ramp f L*E d*y m*X L d*qx L d m*rx L d m*X L m +
  w*F m*N m*(ramp f L*E d*(r L d+qx L d m)*X L d*X L m+
    (L*y d+logTwo*N d)*divisor f L*X L m+(j d*k d/s d)*X L d*divisor f L)

noncomputable def shiftPart (L d m : ℝ) :=
  (logTwo*N m+FW m)*qx L d m*rx L d m-
    (V m*(1/2)*N m*qx L d m*rx L d m+FW m*N m*(qx L d m+rx L d m))
noncomputable def dd (f : Bool) (L d m : ℝ) :=
  (2*V d*bot f L d)*((logTwo*N m+FW m)*qx L d m*rx L d m)-
    (2*V d*bot f L d)*(V m*(1/2)*N m*qx L d m*rx L d m+FW m*N m*(qx L d m+rx L d m))+
  e d*plus f L d*gx (q L d) m*(rx L d m*rx L d m)+
  p d*minus f L d*gx (r L d) m*(qx L d m*qx L d m)
noncomputable def qq (f : Bool) (L d m : ℝ) :=
  e d*an f L d*gx (q L d) m*E m*(rx L d m*rx L d m)*rx L d m +
  p d*bn f L d*ey (r L d) m*(qx L d m*qx L d m)
noncomputable def score (f : Bool) (L d m w : ℝ) :=
  4*V d*qx L d m*pp f L d m w*qq f L d m -
    E d*w*X L m*(dd f L d m*dd f L d m)

structure SplitDomain (f : Bool) (L d : ℝ) : Prop where
  bias : d ∈ Ioo (0:ℝ) 1
  rate : logTwo ≤ L
  top : f = true → L ≤ 5

namespace SplitDomain
variable (a : SplitDomain fin L d)
include a

theorem l : 0 < L := logTwo_pos.trans_le a.rate
theorem qpos : 0 < q L d := sub_pos.mpr ((j_lt a.bias).trans_le a.rate)
theorem rpos : 0 < r L d := add_pos a.l (k_pos a.bias)
theorem xp : 0 < X L d := Xp a.l.le a.bias
theorem ramp_lo : 0 ≤ ramp fin L := by
  unfold ramp
  split
  · exact sub_nonneg.mpr (a.top ‹_›)
  · exact le_rfl
theorem div_pos : 0 < divisor fin L := by
  have := a.l
  unfold divisor
  split <;> positivity
theorem denom : 0 < bot fin L d := mul_pos (mul_pos a.xp (Vp a.bias)) a.div_pos
theorem plus_pos : 0 < plus fin L d := by
  have b := Fp a.bias
  have c := Np a.bias
  have r0 := a.rpos
  have div := a.div_pos
  have u := a.ramp_lo
  have g := a.xp
  unfold plus
  positivity
theorem apos : 0 < an fin L d :=
  add_pos a.denom (mul_pos (mul_pos a.bias.1 (e_pos a.bias.2)) a.plus_pos)
theorem left_pos : 0 < left fin L d :=
  _root_.div_pos (mul_pos (p_pos a.bias.1) a.apos) a.denom

theorem core (m0 : m ∈ Ioc (0:ℝ) d) : m ∈ Ioo (0:ℝ) 1 :=
  ⟨m0.1,m0.2.trans_lt a.bias.2⟩

theorem qq_pos (m0 : m ∈ Ioc (0:ℝ) d) (b : 0 ≤ bn fin L d) : 0 < qq fin L d m := by
  have hm := a.core m0
  have h := Xp a.rpos.le hm
  have f := Ep hm
  have g := gx_pos a.qpos.le hm
  have v := ey_pos a.rpos.le hm
  have p0 := p_pos a.bias.1
  have e0 := e_pos a.bias.2
  have t := a.apos
  have k : 0 ≤ qx L d m*qx L d m := mul_self_nonneg _
  unfold qq rx
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg p0.le b) v.le) k)
end SplitDomain

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

theorem log_check :
    logTwo*2^20 ≤ (726818:ℕ) ∧ ((726818:ℕ):ℝ) ≤ logTwo*2^20+(1:ℕ) := by
  have h := LocalPoly.Scale.exact_log
  norm_num [den] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem ds_nonneg (h : d ∈ Ioo (0:ℝ) 1) : 0 ≤ y d :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans (y_lower h)

theorem valid (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    (combine (datum d) (datum m) L).Valid fin := by
  have hd := a.bias
  have hm := a.core m0
  have pv := (p_pos hd.1).le
  have ev := (e_pos hd.2).le
  refine ⟨pv,ev,mul_nonneg hd.1.le pv,mul_nonneg hd.1.le ev,(Vp hd).le,ds_nonneg hd,
    (Np hd).le,(j_pos hd.1).le,(k_pos hd).le,(Ep hd).le,
    div_nonneg (mul_nonneg (j_pos hd.1).le (k_pos hd).le) (sp hd).le,
    mul_nonneg (Fp hd).le (Np hd).le,(Ep hm).le,ds_nonneg hm,(Np hm).le,
    (Fp hm).le,mul_nonneg (Vp hm).le (by norm_num),(W_fit hm).1,KD_nonneg hm,
    (MB_range hm).1,a.l.le,logTwo_pos.le,log_check,a.qpos.le,a.ramp_lo,
    (ey_pos a.rpos.le hm).le⟩

theorem unpack {w : ℝ} :
    (combine (datum d) (datum m) L).conclusion fin w ↔
      0 ≤ bn fin L d ∧ 0 ≤ dd fin L d m ∧ 0 ≤ qq fin L d m ∧ 0 ≤ score fin L d m w :=
  Iff.rfl

noncomputable def Test (fin : Bool) (L d m : ℝ) : Prop :=
  0 ≤ bn fin L d ∧ 0 ≤ dd fin L d m ∧ 0 < qq fin L d m ∧ 0 ≤ score fin L d m (E m)

theorem unscale {w : ℝ} :
    w*score fin L d m (E m) = E m*score fin L d m w +
      (w-E m)*4*V d*qx L d m*
        (ramp fin L*E d*y m*X L d*qx L d m*rx L d m*X L m)*qq fin L d m := by
  unfold score pp
  ring

theorem tighten (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d)
    {w : ℝ} (g : E m ≤ w)
    (t : (combine (datum d) (datum m) L).conclusion fin w) : Test fin L d m := by
  have hm := a.core m0
  have f := Ep hm
  obtain ⟨b,e,_,l⟩ := unpack.mp t
  have k := a.qq_pos m0 b
  refine ⟨b,e,k,nonneg_of_mul_nonneg_right ?_ (f.trans_le g)⟩
  rw [unscale]
  have pp := Vp a.bias
  have q0 : 0 < qx L d m := Xp a.qpos.le hm
  have r0 : 0 < rx L d m := Xp a.rpos.le hm
  have c := a.ramp_lo
  have s := Ep a.bias
  have u := a.xp
  have v := Xp a.l.le hm
  have d0 := ds_nonneg hm
  have m1 := sub_nonneg.mpr g
  positivity

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

structure Grid (S : Sector) : Prop where
  low : Rect S false false 453347182355485940514816 453347182355485940514816 453347182355485940514816 453347182355485940514816
  cross : Rect S true false 15338246336360607654084608 13675973334390492538863616 453347182355485940514816 453347182355485940514816
  high : Rect S true true 15338246336360607654084608 13675973334390492538863616 15338246336360607654084608 13675973334390492538863616

theorem low_span {x : ℝ} (h : 0 < x) (l : x ≤ 3/4) :
    LocalPoly.span 453347182355485940514816 453347182355485940514816 ((den:ℝ)*x) := by
  norm_num [LocalPoly.span,den]
  constructor <;> linarith only [h,l]

theorem high_span {x : ℝ} (h : 3/4 ≤ x) (u : x < 1) (k0 : k x ≤ 24) :
    LocalPoly.span 15338246336360607654084608 13675973334390492538863616 ((den:ℝ)*k x) := by
  norm_num [LocalPoly.span,den]
  constructor <;> linarith only [k_above h u,k0]

theorem Grid.apply {S : Sector} (g : Grid S) (a : SplitDomain S.fin L d)
    (c : S.covers L) (k0 : k d ≤ 24) (m0 : m ∈ Ioc (0:ℝ) d) : Test S.fin L d m := by
  have hm := a.core m0
  have hd := a.bias
  have v := valid a m0
  rcases le_total d (3/4) with t|t
  · have b := m0.2.trans t
    have r : LocalPoly.Pair S false false ((den:ℝ)*d) ((den:ℝ)*m)
        (datum d) (datum m) L :=
      ⟨piece_lower hd t,piece_lower hm b,fun _ => mul_le_mul_of_nonneg_left m0.2
        LocalPoly.den_pos.le,c,v⟩
    exact tighten a m0 le_rfl (g.low _ _ _ _ _ r (low_span hd.1 t) (low_span hm.1 b))
  have p := high_span t hd.2 k0
  rcases le_total m (3/4) with b|b
  · have r : LocalPoly.Pair S true false ((den:ℝ)*k d) ((den:ℝ)*m)
        (datum d) (datum m) L :=
      ⟨piece_upper hd,piece_lower hm b,by simp,c,v⟩
    exact tighten a m0 le_rfl (g.cross _ _ _ _ _ r p (low_span hm.1 b))
  · have u := k_mono m0.2 hd.2
    have r : LocalPoly.Pair S true true ((den:ℝ)*k d) ((den:ℝ)*k m)
        (datum d) (datum m) L :=
      ⟨piece_upper hd,piece_upper hm,fun _ => mul_le_mul_of_nonneg_left u
        LocalPoly.den_pos.le,c,v⟩
    exact tighten a m0 (high_E b) (g.high _ _ _ _ _ r p (high_span b hm.2 (u.trans k0)))

open Layer

theorem grid_test (l : logTwo ≤ L) (hd : d ∈ Ioo (0:ℝ) 1) (k0 : k d ≤ 24) :
    ∃ f : Bool, SplitDomain f L d ∧ ∀ m ∈ Ioc (0:ℝ) d, Test f L d m := by
  rcases le_total L 4 with k|k
  · have a : SplitDomain bottom.fin L d := ⟨hd,l,fun _ => by linarith⟩
    have g : Grid bottom := ⟨gate00_1_1,gate01_1_1,gate02_1_1⟩
    have c := bottom_cover (by linarith only [l,precise_two.1]) k
    exact ⟨_,a,fun _ m0 => g.apply a c k0 m0⟩
  rcases le_total L 5 with t|t
  · have a : SplitDomain middle.fin L d := ⟨hd,l,fun _ => t⟩
    have g : Grid middle := ⟨gate10_1_1,gate11_1_1,gate12_1_1⟩
    exact ⟨_,a,fun _ m0 => g.apply a (middle_cover k t) k0 m0⟩
  · have a : SplitDomain ending.fin L d := ⟨hd,l,by simp [ending]⟩
    have g : Grid ending := ⟨gate20_1_1,gate21_1_1,gate22_1_1⟩
    exact ⟨_,a,fun _ m0 => g.apply a (ending_cover t) k0 m0⟩

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

theorem pe (x : ℝ) : E x = 4*p x*e x := by unfold E s p e;ring

theorem rate_average (L d : ℝ) :
    p d*q L d+e d*r L d = L-D d := by
  rw [D_eq,q,r]
  linear_combination L * Rate.total d

theorem cost_eq (l : 0 ≤ L) (h : d ∈ Ioo (0:ℝ) 1) :
    J L d * X L d = s d*(L*y d+logTwo*N d) := by
  rw [J,w0,sub_mul,mul_assoc L,div_mul_cancel₀ _ (Xp l h).ne',M,← sD h,X]
  ring

theorem cost_total (l : 0 ≤ L) (h : d ∈ Ioo (0:ℝ) 1) :
    (J L d-D d)*X L d = s d*E d*F d*N d := by
  rw [Jplus l h,add_sub_cancel_left,div_mul_cancel₀ _ (Xp l h).ne',mrep h]

namespace SplitDomain
variable (a : SplitDomain fin L d)
include a

theorem l_num : left fin L d*bot fin L d = p d*an fin L d :=
  div_mul_cancel₀ _ a.denom.ne'
theorem r_num : right fin L d*bot fin L d = e d*bn fin L d :=
  div_mul_cancel₀ _ a.denom.ne'

theorem mass :
    (left fin L d+right fin L d-1)*divisor fin L = s d*E d*ramp fin L := by
  have v := mul_pos a.xp (Vp a.bias)
  apply mul_right_cancel₀ v.ne'
  rw [mul_assoc,mul_comm (divisor fin L),← show bot fin L d = X L d*V d*divisor fin L from rfl,
    sub_mul,add_mul,a.l_num,a.r_num,one_mul,an,bn,plus,minus,pe,s]
  have t : r L d-q L d = 2*(d*V d) := by rw [width,Vt a.bias]
  linear_combination bot fin L d * Rate.total d +
    2*d*p d*e d*ramp fin L*X L d*t

theorem pay :
    J L d+left fin L d*q L d+right fin L d*r L d = L := by
  apply mul_right_cancel₀ a.denom.ne'
  rw [add_mul,add_mul,mul_right_comm (left fin L d),mul_right_comm (right fin L d),
    a.l_num,a.r_num,an,bn,plus,minus]
  have t : r L d-q L d = 2*(d*V d) := by rw [width,Vt a.bias]
  have k := cost_total a.l.le a.bias
  rw [pe,s] at k
  unfold bot
  linear_combination X L d*V d*divisor fin L * rate_average L d +
    V d*divisor fin L*k - 2*d*p d*e d*F d*N d*divisor fin L*t
end SplitDomain

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

noncomputable def surplus (f : Bool) (L d m : ℝ) :=
  left f L d*J (q L d) m+right f L d*J (r L d) m-J L m
noncomputable def drift (f : Bool) (L d m : ℝ) :=
  left f L d*e d*G (q L d) m-right f L d*p d*G (r L d) m
noncomputable def quad (f : Bool) (L d m : ℝ) :=
  left f L d*e d^2*G (q L d) m+right f L d*p d^2*C2 (r L d) m

noncomputable def cross (f : Bool) (L d m : ℝ) :=
  left f L d*rx L d m*X L m + right f L d*qx L d m*X L m - qx L d m*rx L d m

theorem cross_decomp (a : SplitDomain fin L d) (m : ℝ) :
    cross fin L d m =
      (left fin L d+right fin L d-1)*(r L d+qx L d m)*X L m+
        J L d*X L m+j d*k d := by
  have v := a.pay
  unfold cross qx rx X q r at *
  linear_combination -(L+N m)*v

theorem cross_val (a : SplitDomain fin L d) (m : ℝ) :
    cross fin L d m*X L d*divisor fin L =
      s d*(ramp fin L*E d*(r L d+qx L d m)*X L d*X L m+
        (L*y d+logTwo*N d)*divisor fin L*X L m+(j d*k d/s d)*X L d*divisor fin L) := by
  have u := a.mass
  have v := cost_eq a.l.le a.bias
  have w := div_mul_cancel₀ (j d*k d) (sp a.bias).ne'
  rw [cross_decomp a]
  linear_combination
    (r L d + qx L d m)*X L d*X L m*u +
    divisor fin L*X L m*v - X L d*divisor fin L*w

theorem scaled_J (hl : 0 ≤ L) (h : m ∈ Ioo (0:ℝ) 1) :
    J L m*X L m = s m*(y m*X L m+E m*F m*N m) := by
  rw [Jin hl h,mul_assoc,add_mul,div_mul_cancel₀ _ (Xp hl h).ne']

set_option maxHeartbeats 1500000 in
theorem surplus_id (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    surplus fin L d m*(qx L d m*rx L d m*X L m) =
      s m*((left fin L d+right fin L d-1)*y m*qx L d m*rx L d m*X L m+
        E m*F m*N m*cross fin L d m) := by
  have h := a.core m0
  unfold surplus cross qx rx
  linear_combination
    left fin L d*X (r L d) m*X L m * scaled_J a.qpos.le h +
    right fin L d*X (q L d) m*X L m * scaled_J a.rpos.le h -
    X (q L d) m*X (r L d) m * scaled_J a.l.le h

set_option maxHeartbeats 1600000 in
theorem surplus_eq (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    surplus fin L d m*(X L d*divisor fin L*qx L d m*rx L d m*X L m) =
    s m*s d*pp fin L d m (E m) := by
  unfold pp
  linear_combination
    X L d*divisor fin L*surplus_id a m0 +
    s m*y m*qx L d m*rx L d m*X L m*X L d*a.mass +
    s m*E m*F m*N m*cross_val a m

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

theorem gx_delta (L d m : ℝ) :
    gx (q L d) m*rx L d m^2-gx (r L d) m*qx L d m^2 =
      (r L d-q L d)*shiftPart L d m := by
  unfold gx shiftPart qx rx X
  ring

theorem movement (hd : d ∈ Ioo (0:ℝ) 1) :
    an fin L d*gx (q L d) m*rx L d m^2 -
      bn fin L d*gx (r L d) m*qx L d m^2 = d*dd fin L d m := by
  have b := gx_delta L d m
  rw [width,← Vt hd,shiftPart] at b
  rw [an,bn,dd]
  linear_combination bot fin L d*b

theorem G_eq (l : 0 ≤ L) (h : m ∈ Ioo (0:ℝ) 1) :
    G L m*X L m^2 = gx L m := by
  rw [gform l h,div_mul_cancel₀ _ (pow_pos (Xp l h) 2).ne']

theorem C2_eq (l : 0 ≤ L) (h : m ∈ Ioo (0:ℝ) 1) :
    C2 L m*(E m*X L m^3) = ey L m := by
  rw [eform l h,div_mul_cancel₀ _ (mul_pos (Ep h) (pow_pos (Xp l h) 3)).ne']

theorem leftG (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    left fin L d*G (q L d) m*(bot fin L d*qx L d m^2) =
      p d*an fin L d*gx (q L d) m := by
  rw [← a.l_num,← G_eq a.qpos.le (a.core m0),qx]
  ring

theorem rightG (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    right fin L d*G (r L d) m*(bot fin L d*rx L d m^2) =
      e d*bn fin L d*gx (r L d) m := by
  rw [← a.r_num,← G_eq a.rpos.le (a.core m0),rx]
  ring

theorem rightC2 (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    right fin L d*C2 (r L d) m*(E m*bot fin L d*rx L d m^3) =
      e d*bn fin L d*ey (r L d) m := by
  rw [← a.r_num,← C2_eq a.rpos.le (a.core m0),rx]
  ring

theorem drift_eq (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    drift fin L d m*(bot fin L d*qx L d m^2*rx L d m^2) = d*p d*e d*dd fin L d m := by
  unfold drift
  linear_combination e d*rx L d m^2*leftG a m0-p d*qx L d m^2*rightG a m0+
    p d*e d*movement (L:=L) (m:=m) (fin:=fin) a.bias

theorem quad_eq (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    quad fin L d m*(E m*bot fin L d*qx L d m^2*rx L d m^3) = p d*e d*qq fin L d m := by
  unfold quad qq
  linear_combination e d^2*E m*rx L d m^3*leftG a m0 + p d^2*qx L d m^2*rightC2 a m0

end Division

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Division
variable {L d m : ℝ} {fin : Bool}

noncomputable def scale (f : Bool) (L d m : ℝ) :=
  4*E m*bot f L d^2*qx L d m^4*rx L d m^4*X L m

theorem determinant (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d) :
    (surplus fin L d m*quad fin L d m-(m*drift fin L d m)^2) * scale fin L d m =
      s m*s d*p d*e d*score fin L d m (E m) := by
  have b : surplus fin L d m*quad fin L d m*scale fin L d m =
      4*V d*qx L d m*(surplus fin L d m*(X L d*divisor fin L*qx L d m*rx L d m*X L m))*
        (quad fin L d m*(E m*bot fin L d*qx L d m^2*rx L d m^3)) := by
    unfold scale bot
    ring
  have c : (m*drift fin L d m)^2*scale fin L d m =
      4*E m*X L m*s m*(drift fin L d m*(bot fin L d*qx L d m^2*rx L d m^2))^2 := by
    unfold scale s
    ring
  rw [sub_mul,b,c,surplus_eq a m0,quad_eq a m0,drift_eq a m0,score,pe d,s,s]
  ring

theorem quadratic_test (a : SplitDomain fin L d) (m0 : m ∈ Ioc (0:ℝ) d)
    (k : Test fin L d m) : TestAt L (q L d) (r L d) (p d) (e d)
      (left fin L d) (right fin L d) m := by
  have h := a.core m0
  have b := a.denom
  have c : 0 < qx L d m := Xp a.qpos.le h
  have f : 0 < rx L d m := Xp a.rpos.le h
  have j := Ep h
  have d0 := a.bias.1
  have p0 := p_pos d0
  have e0 := e_pos a.bias.2
  have x0 := Xp a.l.le h
  have y0 := sp h
  have z0 := sp a.bias
  obtain ⟨_,k1,k2,k3⟩ := k
  refine ⟨_,_,_,_,supportsJ a.qpos.le h,supportsJ a.rpos.le h,?_,?_,?_⟩
  · change 0 ≤ drift fin L d m
    have u := drift_eq a m0
    exact nonneg_of_mul_nonneg_left (u.symm ▸ (by positivity : 0 ≤ d*p d*e d*dd fin L d m))
      (by positivity)
  · change 0 < quad fin L d m
    have u := quad_eq a m0
    exact pos_of_mul_pos_left (u.symm ▸ (by positivity : 0 < p d*e d*qq fin L d m))
      (by positivity)
  · change (m*drift fin L d m)^2 ≤ surplus fin L d m*quad fin L d m
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (show 0 < scale fin L d m by unfold scale;positivity)
    rw [determinant a m0]
    positivity

theorem split_test {z : ℝ} (hz : 0 < z) (hu : z < 1/2)
    (a : SplitDomain fin (rate z) d) (k : ∀ m ∈ Ioc (0:ℝ) d, Test fin (rate z) d m) :
    Split J z d := by
  have p0 := a.bias.1
  have e0 := a.bias.2
  have l := a.left_pos
  have y := (k d ⟨p0,le_rfl⟩).1
  have h : 0 ≤ right fin (rate z) d :=
    div_nonneg (mul_nonneg (e_pos e0).le y) a.denom.le
  obtain ⟨_,_,g,v⟩ := split_logs hz hu p0 e0
  have t : rate (z*(1-d)) = r (rate z) d := by rw [v,r,Rate.k,sub_eq_add_neg]
  refine from_tests ⟨p0.le,e0.le⟩ e0 l.le h ?_ ?_
  · rw [g,t]
    exact a.pay.le
  · intro m m0
    rw [g,t]
    exact quadratic_test a m0 (k m m0)

theorem table_split {z : ℝ} (hz : 0 < z) (hu : z < 1/2)
    (h : d ∈ Ioo (0:ℝ) 1) (k0 : k d ≤ 24) : Split J z d := by
  obtain ⟨_,a,w⟩ := grid_test (big_L hz hu).le h k0
  exact split_test hz hu a w

end Division

end Argument.Pole
end
