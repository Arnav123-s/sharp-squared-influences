-- SPDX-License-Identifier: Apache-2.0
import Proof.IntervalProofs
import Proof.Models
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
Evaluation of the polynomial expressions and their error bounds.
-/

noncomputable section
namespace LocalPoly

theorem den_pos : 0 < (den:ℝ) := by norm_num [den]
theorem den_nat : 0 < den := by decide

noncomputable def poly (a b c : ℤ) (t : ℝ) : ℝ := (a:ℝ)+b*t+c*t^2
noncomputable def T.eval (x : T) (t : ℝ) : ℝ := poly x.a x.b x.c t

noncomputable def Fits (t : ℝ) (x : T) (a : ℝ) : Prop :=
  x.ok = true → |(den:ℝ)*a-x.eval t| ≤ (x.r:ℝ)

theorem mag_eq (a : ℤ) : (magnitude a : ℝ) = |(a:ℝ)| := by
  unfold magnitude
  change ((a.natAbs:ℤ):ℝ) = _
  rw [Int.natCast_natAbs,Int.cast_abs]

theorem square_le {t : ℝ} (h : |t| ≤ 1) : t^2 ≤ 1 := by
  have v := mul_le_mul h h (abs_nonneg t) zero_le_one
  simpa [← sq] using v

theorem term {t : ℝ} (h : |t| ≤ 1) (a : ℝ) : |a*t| ≤ |a| :=
  (abs_mul a t).le.trans (mul_le_of_le_one_right (abs_nonneg _) h)

theorem term2 {t : ℝ} (h : |t| ≤ 1) (a : ℝ) : |a*t^2| ≤ |a| :=
  term (by rw [abs_of_nonneg (sq_nonneg t)];exact square_le h) a

theorem bound_eval {t : ℝ} (h : |t| ≤ 1) (x : T) :
    |x.eval t| ≤ (x.mass:ℝ) := by
  simp only [T.mass,Int.cast_add,mag_eq]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (term h _))) (term2 h _))

end LocalPoly
end

noncomputable section
namespace LocalPoly

namespace Fits
variable {x y : T} {t a b : ℝ}

theorem integer (i : ℤ) : Fits t (T.exactZ i) i := by
  intro _
  simp [T.exactZ,T.eval,poly,mul_comm]

theorem one : Fits t (T.exactZ 1) 1 := by simpa using (integer (t:=t) 1)

theorem fixed (i : ℤ) : Fits t (T.binary i) ((i:ℝ)/den) := by
  intro _
  rw [mul_div_cancel₀ _ den_pos.ne']
  simp [T.binary,T.eval,poly]

theorem add (u : Fits t x a) (v : Fits t y b) :
    Fits t (x.plus y) (a+b) := by
  intro ok
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp ok
  have h := add_le_add (u r) (v s)
  have q : (x.plus y).eval t = x.eval t + y.eval t := by
    simp only [T.eval,poly,T.plus,Int.cast_add]
    ring
  rw [q,show (den:ℝ)*(a+b)-(x.eval t+y.eval t) =
    (den*a-x.eval t)+(den*b-y.eval t) by ring]
  simpa only [T.plus,Int.cast_add] using (abs_add_le _ _).trans h

theorem neg (u : Fits t x a) : Fits t x.neg (-a) := by
  intro ok
  have q : x.neg.eval t = -x.eval t := by
    simp only [T.neg,T.eval,poly,Int.cast_neg]; ring
  rw [q,mul_neg,neg_sub_neg,abs_sub_comm]
  exact u ok

theorem sub (u : Fits t x a) (v : Fits t y b) :
    Fits t (x.minus y) (a-b) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem scale (u : Fits t x a) (i : ℤ) : Fits t (T.scale i x) (i*a) := by
  intro ok
  have k : (den:ℝ)*(i*a)-(T.scale i x).eval t =
      i*(den*a-x.eval t) := by
    simp only [T.scale,T.eval,poly,Int.cast_mul]
    ring
  rw [k,abs_mul]
  simp only [T.scale,Int.cast_mul,mag_eq]
  exact mul_le_mul_of_nonneg_left (u ok) (abs_nonneg _)
end Fits

end LocalPoly
end

noncomputable section
namespace LocalPoly

theorem floor_bound (p : ℤ) {q : ℤ} (h : 0 < q) :
    |(p:ℝ)-((p/q:ℤ):ℝ)*q| ≤ q := by
  have a : ((p/q:ℤ):ℝ)*q ≤ p := by exact_mod_cast (Int.ediv_mul_le p h.ne')
  have b : (p:ℝ) < (((p/q:ℤ):ℝ)+1)*q := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self p h)
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  linarith only [b]

theorem upper_bound (p : ℤ) {q : ℤ} (h : 0 < q) :
    (p:ℝ) ≤ (ceilDiv p q:ℝ)*q := by
  have a : (((-p)/q:ℤ):ℝ)*q ≤ -(p:ℝ) := by exact_mod_cast (Int.ediv_mul_le (-p) h.ne')
  rw [ceilDiv,Int.cast_neg,neg_mul]
  linarith only [a]

theorem Fits.rational {i j : ℤ} (h : 0 < j) (t : ℝ) :
    Fits t (T.fraction i j) ((i:ℝ)/j) := by
  intro _
  have p : (0:ℝ) < j := by exact_mod_cast h
  simp only [T.fraction,T.eval,poly,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
  apply le_of_mul_le_mul_right _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,sub_mul,mul_assoc,div_mul_cancel₀ _ p.ne',
    one_mul,mul_comm (den:ℝ)]
  simpa only [Int.cast_mul] using floor_bound (i*den) h

theorem rounded {t : ℝ} (h : |t| ≤ 1) (a b c : ℤ) :
    |poly a b c t-poly (a/den) (b/den) (c/den) t*den| ≤ 3*(den:ℝ) := by
  have r (n : ℤ) := floor_bound n den_nat
  rw [show poly a b c t-poly (a/den) (b/den) (c/den) t*den =
    ((a:ℝ)-((a/den:ℤ):ℝ)*den)+((b:ℝ)-((b/den:ℤ):ℝ)*den)*t+
      ((c:ℝ)-((c/den:ℤ):ℝ)*den)*t^2 by unfold poly;ring]
  refine (abs_add_le _ _).trans ?_
  have k := (abs_add_le _ _).trans (add_le_add (r a) ((term h _).trans (r b)))
  linarith only [k,(term2 h _).trans (r c)]

end LocalPoly
end

noncomputable section
namespace LocalPoly

variable {x y : T} {t a b : ℝ}

theorem total (ht : |t| ≤ 1) (h : |(den:ℝ)*a-x.eval t| ≤ x.r) :
    |(den:ℝ)*a| ≤ (x.mass:ℝ)+x.r := by
  have u := abs_add_le (x.eval t) ((den:ℝ)*a-x.eval t)
  rw [show x.eval t+((den:ℝ)*a-x.eval t) = (den:ℝ)*a by ring] at u
  exact u.trans (add_le_add (bound_eval ht x) h)

theorem error_mul (ht : |t| ≤ 1) (h : |(den:ℝ)*a-x.eval t| ≤ x.r)
    (j : |(den:ℝ)*b-y.eval t| ≤ y.r) :
    |(den:ℝ)*a*(den*b)-x.eval t*y.eval t| ≤
      (x.r:ℝ)*((y.mass:ℝ)+y.r)+y.r*(x.mass:ℝ) := by
  rw [show (den:ℝ)*a*(den*b)-x.eval t*y.eval t =
      ((den:ℝ)*a-x.eval t)*(den*b)+((den:ℝ)*b-y.eval t)*x.eval t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul ((den:ℝ)*b-y.eval t)]
  exact add_le_add (mul_le_mul h (total ht j) (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul j (bound_eval ht _) (abs_nonneg _) ((abs_nonneg _).trans j))

noncomputable def inner (x y : T) (t : ℝ) :=
  poly (x.a*y.a) (x.a*y.b+x.b*y.a) (x.a*y.c+x.b*y.b+x.c*y.a) t

theorem error_tail (ht : |t| ≤ 1) (x y : T) :
    |x.eval t*y.eval t - inner x y t| ≤
      (magnitude (x.b*y.c+x.c*y.b):ℝ) + magnitude (x.c*y.c) := by
  have e : x.eval t*y.eval t - inner x y t =
      ((x.b*y.c+x.c*y.b:ℤ):ℝ)*t*t^2 + ((x.c*y.c:ℤ):ℝ)*t^2*t^2 := by
    simp only [T.eval,poly,inner,Int.cast_add,Int.cast_mul]
    ring
  rw [e,mag_eq,mag_eq]
  exact (abs_add_le _ _).trans (add_le_add ((term2 ht _).trans (term ht _))
    ((term2 ht _).trans (term2 ht _)))

theorem error_inner (ht : |t| ≤ 1) (h : |(den:ℝ)*a-x.eval t| ≤ x.r)
    (j : |(den:ℝ)*b-y.eval t| ≤ y.r) :
    |(den:ℝ)*a*(den*b)-inner x y t| ≤ (x.err y:ℝ) := by
  refine (abs_sub_le _ (x.eval t*y.eval t) _).trans ?_
  simp only [T.err,Int.cast_add,Int.cast_mul,add_assoc]
  have z := add_le_add (error_mul ht h j) (error_tail ht x y)
  simpa only [add_assoc] using z

end LocalPoly
end

noncomputable section
namespace LocalPoly

variable {x y : T} {t a b : ℝ}

theorem Fits.mul (ht : |t| ≤ 1) (h : Fits t x a) (j : Fits t y b) :
    Fits t (x.times y) (a*b) := by
  intro ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  have c : |inner x y t-(x.times y).eval t*den| ≤ 3*(den:ℝ) :=
    rounded ht _ _ _
  have k := (abs_sub_le _ (inner x y t) _).trans
    (add_le_add (error_inner ht (h u) (j v)) c)
  apply le_of_mul_le_mul_right _ den_pos
  rw [← abs_of_pos den_pos,← abs_mul,abs_of_pos den_pos,sub_mul,
    show (den:ℝ)*(a*b)*den=(den:ℝ)*a*(den*b) by ring]
  refine k.trans ?_
  change (x.err y:ℝ)+3*den ≤ ((3+ceilDiv (x.err y) den:ℤ):ℝ)*den
  rw [Int.cast_add,Int.cast_ofNat,add_mul,add_comm]
  exact add_le_add le_rfl (upper_bound _ den_nat)

theorem Fits.safe_low (ht : |t| ≤ 1) (h : Fits t x a) (ok : x.ok = true) :
    (x.safe:ℝ) ≤ den*a := by
  have j := (abs_le.mp (h ok)).1
  have r := (abs_le.mp (term ht x.b)).1
  have s := (abs_le.mp (term2 ht x.c)).1
  simp only [T.safe,Int.cast_sub,mag_eq]
  unfold T.eval poly at j
  linarith only [j,r,s]

end LocalPoly
end

noncomputable section
namespace LocalPoly

variable {x y : T} {t a b : ℝ}

theorem Fits.inv (ht : |t| ≤ 1) (h : Fits t x a) :
    Fits t x.inv (1/a) := by
  intro ok
  obtain ⟨v,o⟩ := Bool.and_eq_true_iff.mp ok
  have s : 0 < x.safe := of_decide_eq_true o
  have u : (0:ℝ) < x.safe := by exact_mod_cast s
  have l := h.safe_low ht v
  have ap : 0 < a := pos_of_mul_pos_right (u.trans_le l) den_pos.le
  let q := x.guess
  let z := (T.exactZ 1).minus (q.times x)
  have g : Fits t q (q.eval t / den) := by
    intro _
    rw [mul_div_cancel₀ _ den_pos.ne',sub_self,abs_zero]
    exact le_of_eq (Int.cast_zero.symm)
  have r : Fits t z (1-q.eval t/den*a) := Fits.one.sub (Fits.mul ht g h)
  have q0 : z.ok = true := by simp [z,T.minus,T.plus,T.neg,T.times,T.exactZ,q,T.guess,v]
  have y := total ht (r q0)
  rw [show (den:ℝ)*(1-q.eval t/den*a) = ((den:ℝ)*(1/a)-q.eval t)*a by
    have := den_pos
    field_simp
    ring,abs_mul,abs_of_pos ap] at y
  apply le_of_mul_le_mul_right _ u
  let c := |(den:ℝ)*(1/a)-q.eval t|
  have w := mul_le_mul_of_nonneg_left l (show 0 ≤ c from abs_nonneg _)
  have n := mul_le_mul_of_nonneg_right y den_pos.le
  have d := upper_bound ((z.mass+z.r)*den) s
  rw [Int.cast_mul,Int.cast_add] at d
  change c*(x.safe:ℝ) ≤ (ceilDiv ((z.mass+z.r)*den) x.safe:ℝ)*x.safe
  rw [show c*((den:ℝ)*a) = c*a*den by ring] at w
  exact (w.trans n).trans d

theorem Fits.div (ht : |t| ≤ 1) (h : Fits t x a) (k : Fits t y b) :
    Fits t (x.over y) (a/b) := by
  simpa only [div_eq_mul_inv,one_mul] using Fits.mul ht h (Fits.inv ht k)

end LocalPoly
end

noncomputable section
namespace LocalPoly

variable {x y : T} {t a b : ℝ}

theorem quad_window (h : |t| ≤ 1) (c : ℤ) :
    (min c 0 : ℤ) ≤ (c:ℝ)*t^2 ∧ (c:ℝ)*t^2 ≤ (max c 0 : ℤ) := by
  rw [Int.cast_min,Int.cast_max,Int.cast_zero]
  rcases le_total (0:ℝ) c with p|p
  · rw [min_eq_right p,max_eq_left p]
    exact ⟨mul_nonneg p (sq_nonneg _),mul_le_of_le_one_right p (square_le h)⟩
  · rw [min_eq_left p,max_eq_right p]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left (square_le h) p],
      mul_nonpos_of_nonpos_of_nonneg p (sq_nonneg _)⟩

noncomputable def T.sides (x : T) (u : ℝ) : ℝ × ℝ :=
  ((x.a:ℝ)+x.b*u+(min x.c 0:ℤ)-x.r,(x.a:ℝ)+x.b*u+(max x.c 0:ℤ)+x.r)

theorem Fits.sides (ht : |t| ≤ 1) (h : Fits t x a) (k : x.ok = true) :
    (x.sides t).1 ≤ den*a ∧ (den:ℝ)*a ≤ (x.sides t).2 := by
  obtain ⟨p,q⟩ := abs_le.mp (h k)
  obtain ⟨r,s⟩ := quad_window ht x.c
  simp only [T.sides]
  unfold T.eval poly at p q
  constructor <;> linarith only [p,q,r,s]

theorem Fits.range (ht : |t| ≤ 1) (h : Fits t x a) (k : x.ok = true) :
    (x.lower:ℝ) ≤ den*a ∧ (den:ℝ)*a ≤ (x.upper:ℝ) := by
  obtain ⟨p,q⟩ := h.sides ht k
  obtain ⟨r,s⟩ := abs_le.mp (term ht x.b)
  simp only [T.lower,T.upper,Int.cast_sub,Int.cast_add,mag_eq]
  simp only [T.sides] at p q
  constructor <;> linarith only [p,q,r,s]

end LocalPoly
end

noncomputable section
namespace LocalPoly

variable {x y : T} {t a b : ℝ}

theorem Fits.positive (h : Fits t x a) (ht : |t| ≤ 1) (s : x.passes = true) :
    0 ≤ a := by
  obtain ⟨k,p⟩ := Bool.and_eq_true_iff.mp s
  have g : (0:ℝ) ≤ x.lower := by
    exact_mod_cast (of_decide_eq_true p : 0 ≤ x.lower)
  exact nonneg_of_mul_nonneg_right (g.trans (h.range ht k).1) den_pos

theorem clamp_at {s : ℤ} {u v k : ℕ} (h : x.clamp s u v k = true) :
    (x.sides s).2*2^k ≤ (den:ℝ)*u ∧
    (den:ℝ)*((u:ℝ)-v) ≤ (x.sides s).1*2^k := by
  simp only [T.clamp,Bool.and_eq_true,decide_eq_true_eq,Nat.pow_eq,T.top,T.bot] at h
  simp only [T.sides]
  exact_mod_cast h

theorem side_mix (x : T) (t : ℝ) :
    (x.sides (2*t-1)).1 = (x.sides (-1)).1*(1-t)+(x.sides 1).1*t ∧
    (x.sides (2*t-1)).2 = (x.sides (-1)).2*(1-t)+(x.sides 1).2*t := by
  simp only [T.sides]
  constructor <;> ring

end LocalPoly
end

noncomputable section
namespace LocalPoly

theorem Fits.affine {p : Token.Strip}
    (ht : 0 ≤ t) (hu : t ≤ 1) (h : Fits (2*t-1) x a)
    (k : x.cert p = true) : p.holds (1-t) t a := by
  obtain ⟨m,v⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨o,u⟩ := Bool.and_eq_true_iff.mp m
  have q := clamp_at u
  have z := clamp_at v
  rw [Int.cast_neg,Int.cast_one] at q
  rw [Int.cast_one] at z
  have g : 0 ≤ 1-t := sub_nonneg.mpr hu
  have e := add_le_add (mul_le_mul_of_nonneg_right q.1 g) (mul_le_mul_of_nonneg_right z.1 ht)
  have f := add_le_add (mul_le_mul_of_nonneg_right q.2 g) (mul_le_mul_of_nonneg_right z.2 ht)
  obtain ⟨l,r⟩ := h.sides (by rw [abs_le]; constructor <;> linarith) o
  rw [(side_mix _ _).1] at l
  rw [(side_mix _ _).2] at r
  have w : 0 ≤ (2:ℝ)^p.s := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ den_pos
    linarith only [e,mul_le_mul_of_nonneg_right r w]
  · apply le_of_mul_le_mul_left _ den_pos
    linarith only [f,mul_le_mul_of_nonneg_right l w]

end LocalPoly
end
