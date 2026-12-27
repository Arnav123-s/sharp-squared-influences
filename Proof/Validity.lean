-- SPDX-License-Identifier: Apache-2.0
import Proof.Polynomials
import Proof.Evaluation

/-!
Transfer of the exact integer tests to inequalities on the whole box.
-/

noncomputable section
namespace LocalPoly

namespace Eval
noncomputable def N (u : Data ℝ) : ℝ := ((3 * u.V) + ((699:ℝ)/512))
noncomputable def W (u : Data ℝ) : ℝ := (1 - (u.E * u.V))
noncomputable def R (u : Data ℝ) : ℝ := (1 - (u.E * u.U))
noncomputable def KD (u : Data ℝ) : ℝ := (((N u) * ((1:ℝ)/2)) + (3 * ((((2 * u.h) - u.V) * (W u)) + (u.F * (u.s - (u.E * (W u)))))))
noncomputable def MB (u : Data ℝ) : ℝ := (((9 * u.F) * (W u)) * (W u))
noncomputable def delta (u : Data ℝ) : ℝ := ((((N u) + ((((9:ℝ)/2) * (((2 * u.h) * u.E) - 1)) * u.U)) + ((9 * ((2 * u.h) - u.V)) * (R u))) + ((3 * u.F) * ((4 * u.s) + (u.E * (1 - (3 * (R u)))))))
noncomputable def gamma (u : Data ℝ) : ℝ := (((N u) * (delta u)) - (((27 * u.s) * u.U) * ((((2 * u.h) - u.V) * u.U) + ((2 * u.F) * (R u)))))
noncomputable def al (u : Data ℝ) : ℝ := (u.h + (u.s * u.F))
noncomputable def c (u : Data ℝ) : ℝ := (u.h + (u.s * (u.V - u.y)))
noncomputable def uu (u : Data ℝ) : ℝ := (((u.E * u.V) * (u.V - (al u))) + (u.y * (c u)))
noncomputable def P0 (u : Data ℝ) : ℝ := (((N u) * u.h) * u.Z)
noncomputable def P1 (u : Data ℝ) : ℝ := ((u.y * u.Z) + ((N u) * ((((2 * u.F) * (c u)) - (u.V * u.V)) + ((al u) * u.y))))
noncomputable def P2 (u : Data ℝ) : ℝ := (((u.F * (N u)) - (u.V * u.V)) + ((al u) * u.y))
noncomputable def Q1 (u : Data ℝ) : ℝ := ((((u.h * (N u)) * (u.V - u.y)) - (u.h * (uu u))) + ((u.E * u.F) * u.Z))
noncomputable def Q2 (u : Data ℝ) : ℝ := ((u.h * (u.V - u.y)) + ((2 * u.F) * (c u)))
noncomputable def firstA (u : Data ℝ) : ℝ := (((2 * u.h) * ((P1 u) + ((P0 u) * ((1:ℝ)/2)))) + (Q1 u))
noncomputable def secondA (u : Data ℝ) : ℝ := (((2 * u.h) * (((P2 u) + ((P1 u) * ((1:ℝ)/2))) + ((P0 u) * ((1:ℝ)/6)))) + (Q2 u))
noncomputable def thirdA (u : Data ℝ) : ℝ := (((2 * u.h) * ((((P2 u) * ((1:ℝ)/2)) + ((P1 u) * ((1:ℝ)/6))) + ((P0 u) * ((1:ℝ)/24)))) + u.F)
noncomputable def WW (u : Data ℝ) : ℝ := ((u.V * (3 + (2 * u.V))) * ((1:ℝ)/5))
noncomputable def c01 (u : Data ℝ) : ℝ := (KD u)
noncomputable def c02 (u : Data ℝ) : ℝ := (u.F - (u.V * ((1:ℝ)/6)))
noncomputable def c03 (u : Data ℝ) : ℝ := ((u.V * ((1:ℝ)/2)) - u.F)
noncomputable def c04 (u : Data ℝ) : ℝ := u.U
noncomputable def c05 (u : Data ℝ) : ℝ := (delta u)
noncomputable def c06 (u : Data ℝ) : ℝ := (gamma u)
noncomputable def c07 (u : Data ℝ) : ℝ := ((firstA u) - ((WW u) * ((159:ℝ)/1000)))
noncomputable def c08 (u : Data ℝ) : ℝ := ((secondA u) - ((WW u) * ((212:ℝ)/1000)))
noncomputable def c09 (u : Data ℝ) : ℝ := ((thirdA u) - ((WW u) * ((75:ℝ)/1000)))
noncomputable def c10 (u : Data ℝ) : ℝ := ((P2 u) - ((WW u) * ((1896:ℝ)/10000)))
noncomputable def c11 (u : Data ℝ) : ℝ := (((P2 u) - ((P0 u) * ((1:ℝ)/30))) - ((WW u) * ((1411:ℝ)/10000)))
noncomputable def c12 (u : Data ℝ) : ℝ := (((((P0 u) * ((1:ℝ)/5)) + (P1 u)) + (4 * (P2 u))) + ((WW u) * ((394:ℝ)/1000)))
noncomputable def dp (u : Data ℝ) : ℝ := (u.x * u.p)
noncomputable def de (u : Data ℝ) : ℝ := (u.x * u.e)
noncomputable def JB (u : Data ℝ) : ℝ := (u.F * (N u))
noncomputable def G (u : Data ℝ) : ℝ := (u.V * ((1:ℝ)/2))
noncomputable def FW (u : Data ℝ) : ℝ := ((((3:ℝ)/2) * u.F) * (W u))
end Eval

structure Follows (t : ℝ) (model : Data T) (u : Data ℝ) : Prop where
  x : Fits t model.x u.x
  s : Fits t model.s u.s
  E : Fits t model.E u.E
  p : Fits t model.p u.p
  e : Fits t model.e u.e
  V : Fits t model.V u.V
  y : Fits t model.y u.y
  F : Fits t model.F u.F
  j : Fits t model.j u.j
  k : Fits t model.k u.k
  J : Fits t model.J u.J
  U : Fits t model.U u.U
  Z : Fits t model.Z u.Z
  h : Fits t model.h u.h

end LocalPoly
end

noncomputable section
namespace LocalPoly

theorem i3 (t : ℝ) : Fits t (T.exactZ 3) 3 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 3)

theorem i1 (t : ℝ) : Fits t (T.exactZ 1) 1 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 1)

theorem i2 (t : ℝ) : Fits t (T.exactZ 2) 2 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 2)

theorem i9 (t : ℝ) : Fits t (T.exactZ 9) 9 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 9)

theorem i4 (t : ℝ) : Fits t (T.exactZ 4) 4 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 4)

theorem i27 (t : ℝ) : Fits t (T.exactZ 27) 27 := by
  simpa only [Int.cast_ofNat,Int.cast_one] using (Fits.integer (t:=t) 27)

theorem rq1_2 (t : ℝ) : Fits t (T.binary 604462909807314587353088) (1/2) := by
  have h := Fits.fixed (t:=t) 604462909807314587353088
  norm_num [den] at h ⊢
  exact h

theorem rq9_2 (t : ℝ) : Fits t (T.binary 5440166188265831286177792) (9/2) := by
  have h := Fits.fixed (t:=t) 5440166188265831286177792
  norm_num [den] at h ⊢
  exact h

theorem rq1_6 (t : ℝ) : Fits t (T.fraction 1 6) (1/6) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1) (j:=6) (by decide) t)

theorem rq1_24 (t : ℝ) : Fits t (T.fraction 1 24) (1/24) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1) (j:=24) (by decide) t)

theorem rq1_5 (t : ℝ) : Fits t (T.fraction 1 5) (1/5) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1) (j:=5) (by decide) t)

theorem rq159_1000 (t : ℝ) : Fits t (T.fraction 159 1000) (159/1000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=159) (j:=1000) (by decide) t)

theorem rq212_1000 (t : ℝ) : Fits t (T.fraction 212 1000) (212/1000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=212) (j:=1000) (by decide) t)

theorem rq75_1000 (t : ℝ) : Fits t (T.fraction 75 1000) (75/1000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=75) (j:=1000) (by decide) t)

theorem rq1896_10000 (t : ℝ) : Fits t (T.fraction 1896 10000) (1896/10000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1896) (j:=10000) (by decide) t)

theorem rq1_30 (t : ℝ) : Fits t (T.fraction 1 30) (1/30) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1) (j:=30) (by decide) t)

theorem rq1411_10000 (t : ℝ) : Fits t (T.fraction 1411 10000) (1411/10000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=1411) (j:=10000) (by decide) t)

theorem rq394_1000 (t : ℝ) : Fits t (T.fraction 394 1000) (394/1000) := by
  simpa only [Int.cast_one,Int.cast_ofNat] using
    (Fits.rational (i:=394) (j:=1000) (by decide) t)

theorem rq3_2 (t : ℝ) : Fits t (T.binary 1813388729421943762059264) (3/2) := by
  have h := Fits.fixed (t:=t) 1813388729421943762059264
  norm_num [den] at h ⊢
  exact h

theorem beta_fit (t : ℝ) : Fits t beta0 (699/512) := by
  have h := Fits.fixed (t:=t) 1650467085762941002186752
  norm_num [den,beta0] at h ⊢
  exact h

end LocalPoly
end

noncomputable section
namespace LocalPoly

structure Encloses (t : ℝ) (model : Data T) (u : Data ℝ) : Prop extends Follows t model u where
  N : Fits t (Calc.N model) (Eval.N u)
  KD : Fits t (Calc.KD model) (Eval.KD u)
  MB : Fits t (Calc.MB model) (Eval.MB u)
  c01 : Fits t (Calc.c01 model) (Eval.c01 u)
  c02 : Fits t (Calc.c02 model) (Eval.c02 u)
  c03 : Fits t (Calc.c03 model) (Eval.c03 u)
  c04 : Fits t (Calc.c04 model) (Eval.c04 u)
  c05 : Fits t (Calc.c05 model) (Eval.c05 u)
  c06 : Fits t (Calc.c06 model) (Eval.c06 u)
  c07 : Fits t (Calc.c07 model) (Eval.c07 u)
  c08 : Fits t (Calc.c08 model) (Eval.c08 u)
  c09 : Fits t (Calc.c09 model) (Eval.c09 u)
  c10 : Fits t (Calc.c10 model) (Eval.c10 u)
  c11 : Fits t (Calc.c11 model) (Eval.c11 u)
  c12 : Fits t (Calc.c12 model) (Eval.c12 u)
  dp : Fits t (Calc.dp model) (Eval.dp u)
  de : Fits t (Calc.de model) (Eval.de u)
  JB : Fits t (Calc.JB model) (Eval.JB u)
  G : Fits t (Calc.G model) (Eval.G u)
  FW : Fits t (Calc.FW model) (Eval.FW u)

set_option maxHeartbeats 3500000 in
theorem Follows.extend {model : Data T} {u : Data ℝ} {t : ℝ}
    (e : Follows t model u) (ht : |t| ≤ 1) : Encloses t model u := by
  have N : Fits t (Calc.N model) (Eval.N u) :=
    (Fits.add (Fits.mul ht (i3 t) e.V) (beta_fit t))
  have W : Fits t (Calc.W model) (Eval.W u) :=
    (Fits.sub (i1 t) (Fits.mul ht e.E e.V))
  have R : Fits t (Calc.R model) (Eval.R u) :=
    (Fits.sub (i1 t) (Fits.mul ht e.E e.U))
  have KD : Fits t (Calc.KD model) (Eval.KD u) :=
    (Fits.add (Fits.mul ht N (rq1_2 t)) (Fits.mul ht (i3 t) (Fits.add (Fits.mul ht (Fits.sub (Fits.mul ht (i2 t) e.h) e.V) W) (Fits.mul ht e.F (Fits.sub e.s (Fits.mul ht e.E W))))))
  have MB : Fits t (Calc.MB model) (Eval.MB u) :=
    (Fits.mul ht (Fits.mul ht (Fits.mul ht (i9 t) e.F) W) W)
  have delta : Fits t (Calc.delta model) (Eval.delta u) :=
    (Fits.add (Fits.add (Fits.add N (Fits.mul ht (Fits.mul ht (rq9_2 t) (Fits.sub (Fits.mul ht (Fits.mul ht (i2 t) e.h) e.E) (i1 t))) e.U)) (Fits.mul ht (Fits.mul ht (i9 t) (Fits.sub (Fits.mul ht (i2 t) e.h) e.V)) R)) (Fits.mul ht (Fits.mul ht (i3 t) e.F) (Fits.add (Fits.mul ht (i4 t) e.s) (Fits.mul ht e.E (Fits.sub (i1 t) (Fits.mul ht (i3 t) R))))))
  have gamma : Fits t (Calc.gamma model) (Eval.gamma u) :=
    (Fits.sub (Fits.mul ht N delta) (Fits.mul ht (Fits.mul ht (Fits.mul ht (i27 t) e.s) e.U) (Fits.add (Fits.mul ht (Fits.sub (Fits.mul ht (i2 t) e.h) e.V) e.U) (Fits.mul ht (Fits.mul ht (i2 t) e.F) R))))
  have al : Fits t (Calc.al model) (Eval.al u) :=
    (Fits.add e.h (Fits.mul ht e.s e.F))
  have c : Fits t (Calc.c model) (Eval.c u) :=
    (Fits.add e.h (Fits.mul ht e.s (Fits.sub e.V e.y)))
  have uu : Fits t (Calc.uu model) (Eval.uu u) :=
    (Fits.add (Fits.mul ht (Fits.mul ht e.E e.V) (Fits.sub e.V al)) (Fits.mul ht e.y c))
  have P0 : Fits t (Calc.P0 model) (Eval.P0 u) :=
    (Fits.mul ht (Fits.mul ht N e.h) e.Z)
  have P1 : Fits t (Calc.P1 model) (Eval.P1 u) :=
    (Fits.add (Fits.mul ht e.y e.Z) (Fits.mul ht N (Fits.add (Fits.sub (Fits.mul ht (Fits.mul ht (i2 t) e.F) c) (Fits.mul ht e.V e.V)) (Fits.mul ht al e.y))))
  have P2 : Fits t (Calc.P2 model) (Eval.P2 u) :=
    (Fits.add (Fits.sub (Fits.mul ht e.F N) (Fits.mul ht e.V e.V)) (Fits.mul ht al e.y))
  have Q1 : Fits t (Calc.Q1 model) (Eval.Q1 u) :=
    (Fits.add (Fits.sub (Fits.mul ht (Fits.mul ht e.h N) (Fits.sub e.V e.y)) (Fits.mul ht e.h uu)) (Fits.mul ht (Fits.mul ht e.E e.F) e.Z))
  have Q2 : Fits t (Calc.Q2 model) (Eval.Q2 u) :=
    (Fits.add (Fits.mul ht e.h (Fits.sub e.V e.y)) (Fits.mul ht (Fits.mul ht (i2 t) e.F) c))
  have firstA : Fits t (Calc.firstA model) (Eval.firstA u) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 t) e.h) (Fits.add P1 (Fits.mul ht P0 (rq1_2 t)))) Q1)
  have secondA : Fits t (Calc.secondA model) (Eval.secondA u) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 t) e.h) (Fits.add (Fits.add P2 (Fits.mul ht P1 (rq1_2 t))) (Fits.mul ht P0 (rq1_6 t)))) Q2)
  have thirdA : Fits t (Calc.thirdA model) (Eval.thirdA u) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 t) e.h) (Fits.add (Fits.add (Fits.mul ht P2 (rq1_2 t)) (Fits.mul ht P1 (rq1_6 t))) (Fits.mul ht P0 (rq1_24 t)))) e.F)
  have WW : Fits t (Calc.WW model) (Eval.WW u) :=
    (Fits.mul ht (Fits.mul ht e.V (Fits.add (i3 t) (Fits.mul ht (i2 t) e.V))) (rq1_5 t))
  have c01 : Fits t (Calc.c01 model) (Eval.c01 u) :=
    KD
  have c02 : Fits t (Calc.c02 model) (Eval.c02 u) :=
    (Fits.sub e.F (Fits.mul ht e.V (rq1_6 t)))
  have c03 : Fits t (Calc.c03 model) (Eval.c03 u) :=
    (Fits.sub (Fits.mul ht e.V (rq1_2 t)) e.F)
  have c04 : Fits t (Calc.c04 model) (Eval.c04 u) :=
    e.U
  have c05 : Fits t (Calc.c05 model) (Eval.c05 u) :=
    delta
  have c06 : Fits t (Calc.c06 model) (Eval.c06 u) :=
    gamma
  have c07 : Fits t (Calc.c07 model) (Eval.c07 u) :=
    (Fits.sub firstA (Fits.mul ht WW (rq159_1000 t)))
  have c08 : Fits t (Calc.c08 model) (Eval.c08 u) :=
    (Fits.sub secondA (Fits.mul ht WW (rq212_1000 t)))
  have c09 : Fits t (Calc.c09 model) (Eval.c09 u) :=
    (Fits.sub thirdA (Fits.mul ht WW (rq75_1000 t)))
  have c10 : Fits t (Calc.c10 model) (Eval.c10 u) :=
    (Fits.sub P2 (Fits.mul ht WW (rq1896_10000 t)))
  have c11 : Fits t (Calc.c11 model) (Eval.c11 u) :=
    (Fits.sub (Fits.sub P2 (Fits.mul ht P0 (rq1_30 t))) (Fits.mul ht WW (rq1411_10000 t)))
  have c12 : Fits t (Calc.c12 model) (Eval.c12 u) :=
    (Fits.add (Fits.add (Fits.add (Fits.mul ht P0 (rq1_5 t)) P1) (Fits.mul ht (i4 t) P2)) (Fits.mul ht WW (rq394_1000 t)))
  have dp : Fits t (Calc.dp model) (Eval.dp u) :=
    (Fits.mul ht e.x e.p)
  have de : Fits t (Calc.de model) (Eval.de u) :=
    (Fits.mul ht e.x e.e)
  have JB : Fits t (Calc.JB model) (Eval.JB u) :=
    (Fits.mul ht e.F N)
  have G : Fits t (Calc.G model) (Eval.G u) :=
    (Fits.mul ht e.V (rq1_2 t))
  have FW : Fits t (Calc.FW model) (Eval.FW u) :=
    (Fits.mul ht (Fits.mul ht (rq3_2 t) e.F) W)
  exact ⟨e,N,KD,MB,c01,c02,c03,c04,c05,c06,c07,c08,c09,c10,c11,c12,dp,de,JB,G,FW⟩

end LocalPoly
end

noncomputable section
namespace LocalPoly

noncomputable def combine (d m : Data ℝ) (L : ℝ) : Token.Row :=
  ⟨d.p,d.e,Eval.dp d,Eval.de d,d.V,d.y,Eval.N d,d.j,d.k,d.E,d.J,Eval.JB d,
    m.E,m.y,Eval.N m,m.F,Eval.G m,Eval.FW m,Eval.KD m,Eval.MB m,L,d.h⟩

structure Good (u : Data ℝ) : Prop where
  c01 : 0 ≤ Eval.c01 u
  c02 : 0 ≤ Eval.c02 u
  c03 : 0 ≤ Eval.c03 u
  c04 : 0 ≤ Eval.c04 u
  c05 : 0 ≤ Eval.c05 u
  c06 : 0 ≤ Eval.c06 u
  c07 : 0 ≤ Eval.c07 u
  c08 : 0 ≤ Eval.c08 u
  c09 : 0 ≤ Eval.c09 u
  c10 : 0 ≤ Eval.c10 u
  c11 : 0 ≤ Eval.c11 u
  c12 : 0 ≤ Eval.c12 u

theorem valid_time {z : ℝ} (p : 0 ≤ z) (q : z ≤ 1) : |2*z-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

variable {z : ℝ} {s : Data T} {u : Data ℝ}

theorem Encloses.good (g : Encloses z s u) (h : |z| ≤ 1)
    (k : Calc.margin s = true) : Good u := by
  simp only [Calc.margin,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩,k6⟩,k7⟩,k8⟩,k9⟩,k10⟩,k11⟩ := k
  exact ⟨g.c01.positive h k0,
    g.c02.positive h k1,
    g.c03.positive h k2,
    g.c04.positive h k3,
    g.c05.positive h k4,
    g.c06.positive h k5,
    g.c07.positive h k6,
    g.c08.positive h k7,
    g.c09.positive h k8,
    g.c10.positive h k9,
    g.c11.positive h k10,
    g.c12.positive h k11⟩

theorem Encloses.port {p : Token.Left} (g : Encloses (2*z-1) s u)
    (l : 0 ≤ z) (r : z ≤ 1) (k : Calc.port s p = true)
    (v : Data ℝ) (L : ℝ) : Token.CoversL p z (combine u v L) := by
  simp only [Calc.port,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩,k6⟩,k7⟩,k8⟩,k9⟩,k10⟩,k11⟩ := k
  exact ⟨Fits.affine l r g.p k0,
    Fits.affine l r g.e k1,
    Fits.affine l r g.dp k2,
    Fits.affine l r g.de k3,
    Fits.affine l r g.V k4,
    Fits.affine l r g.y k5,
    Fits.affine l r g.N k6,
    Fits.affine l r g.j k7,
    Fits.affine l r g.k k8,
    Fits.affine l r g.E k9,
    Fits.affine l r g.J k10,
    Fits.affine l r g.JB k11⟩

theorem Encloses.star {p : Token.Right} (g : Encloses (2*z-1) s u)
    (l : 0 ≤ z) (r : z ≤ 1) (k : Calc.star s p = true)
    (v : Data ℝ) (L : ℝ) : Token.CoversR p z (combine v u L) := by
  simp only [Calc.star,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨k0,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩,k6⟩,k7⟩ := k
  exact ⟨Fits.affine l r g.E k0,
    Fits.affine l r g.y k1,
    Fits.affine l r g.N k2,
    Fits.affine l r g.F k3,
    Fits.affine l r g.G k4,
    Fits.affine l r g.FW k5,
    Fits.affine l r g.KD k6,
    Fits.affine l r g.MB k7⟩

end LocalPoly
end

noncomputable section
namespace LocalPoly

noncomputable def span (a b : ℕ) (v : ℝ) := (a:ℝ) ≤ v+b ∧ v ≤ (a:ℝ)+b

noncomputable def room (a b : ℕ) : Prop := 0 < b ∧ b ≤ a ∧ a ≤ 24*Scale.unit
noncomputable instance (a b : ℕ) : Decidable (room a b) := by unfold room; infer_instance

noncomputable def Piece (ch : Bool) (v : ℝ) (u : Data ℝ) : Prop :=
  ∀ a b : ℕ, room a b → span a b v →
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ Follows (2*z-1) (curve ch a b) u

noncomputable def Panel (ch : Bool) (a b : ℕ) : Prop :=
  ∀ (v : ℝ) (u : Data ℝ), Piece ch v u → span a b v → Good u

variable {a b c d i j : ℕ} {v u : ℝ} {ch : Bool}

theorem span.split (s : span a b v) (h : b = d+d) (k : i+d = a) (g : j = a+d) :
    span i d v ∨ span j d v := by
  have p : (b:ℝ) = d+(d:ℝ) := by exact_mod_cast h
  have q : (i:ℝ)+d = a := by exact_mod_cast k
  have r : (j:ℝ) = a+(d:ℝ) := by exact_mod_cast g
  rcases le_total v (a:ℝ) with e|e
  · left; constructor <;> linarith only [e,p,q,s.1]
  · right; constructor <;> linarith only [e,p,r,s.2]

theorem panel_leaf (ha : room a b) (h : Calc.margin (curve ch a b) = true) :
    Panel ch a b := by
  intro v u k s
  obtain ⟨z,l,r,e⟩ := k a b ha s
  have t := valid_time l r
  exact (e.extend t).good t h

theorem panel_split (p : Panel ch i d) (q : Panel ch j d)
    (h : b = d+d ∧ i+d = a ∧ j = a+d) :
    Panel ch a b := by
  intro v u k s
  exact (s.split h.1 h.2.1 h.2.2).elim (p v u k) (q v u k)

end LocalPoly
end

noncomputable section
namespace LocalPoly

structure Sector where
  fin : Bool
  line : Token.Strip

noncomputable def bottom : Sector := ⟨true,⟨11,64,0,0,4⟩⟩
noncomputable def middle : Sector := ⟨true,⟨4,5,0,0,0⟩⟩
noncomputable def ending : Sector := ⟨false,⟨5,1,0,0,0⟩⟩

noncomputable def Sector.covers (s : Sector) (L : ℝ) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ (s.fin = true → x ≤ 1) ∧
    s.line.holds (if s.fin then 1-x else 1) x L

theorem bottom_cover {L : ℝ} (a : 11/16 ≤ L) (b : L ≤ 4) : bottom.covers L := by
  refine ⟨(16*L-11)/53,by linarith,by intro; linarith,?_⟩
  norm_num [Token.Strip.holds,bottom]
  constructor <;> linarith

theorem middle_cover {L : ℝ} (a : 4 ≤ L) (b : L ≤ 5) : middle.covers L := by
  refine ⟨L-4,by linarith,by intro; linarith,?_⟩
  norm_num [Token.Strip.holds,middle]
  constructor <;> linarith

theorem ending_cover {L : ℝ} (a : 5 ≤ L) : ending.covers L := by
  refine ⟨L-5,by linarith,by simp [ending],?_⟩
  norm_num [Token.Strip.holds,ending]

structure Pair (s : Sector) (h k : Bool) (v w : ℝ) (d m : Data ℝ) (L : ℝ) : Prop where
  ld : Piece h v d
  lm : Piece k w m
  ord : h = k → w ≤ v
  rate : s.covers L
  valid : (combine d m L).Valid s.fin

noncomputable def Target (s : Sector) (k : Bool) (d m : Data ℝ) (L : ℝ) : Prop :=
  (combine d m L).conclusion s.fin (if k then 1/2 else m.E)

noncomputable def Rect (s : Sector) (h k : Bool) (a b c e : ℕ) : Prop :=
  ∀ (v w : ℝ) (d m : Data ℝ) (L : ℝ), Pair s h k v w d m L →
    span a b v → span c e w → Target s k d m L

variable {a b c e i j r : ℕ} {s : Sector} {h k : Bool}
theorem cutD (p : Rect s h k i r c e) (q : Rect s h k j r c e)
    (u : b = r+r ∧ i+r = a ∧ j = a+r) : Rect s h k a b c e := by
  intro v w d m L t l z
  rcases l.split u.1 u.2.1 u.2.2 with g|g
  · exact p v w d m L t g z
  · exact q v w d m L t g z

theorem cutM (p : Rect s h k a b i r) (q : Rect s h k a b j r)
    (u : e = r+r ∧ i+r = c ∧ j = c+r) : Rect s h k a b c e := by
  intro v w d m L t l z
  rcases z.split u.1 u.2.1 u.2.2 with g|g
  · exact p v w d m L t l g
  · exact q v w d m L t l g

theorem apart (u : a+b+e < c) : Rect s h h a b c e := by
  intro v w d m L t l z
  have f : (a:ℝ)+b+e < c := by exact_mod_cast u
  exfalso
  linarith only [f,t.ord rfl,l.2,z.1]

end LocalPoly
end

noncomputable section
namespace LocalPoly

theorem accept {s : Sector} {h k : Bool} {a b c e : ℕ}
    {p : Token.Left} {q : Token.Right} {f : Token.Format}
    (pt : Calc.port (curve h a b) p = true) (qt : Calc.star (curve k c e) q = true)
    (cert : Token.score f s.line p q = true)
    (bounds : room a b ∧ room c e ∧ 0 < f.bits ∧ f.finite = s.fin ∧ f.reduced = k) :
    Rect s h k a b c e := by
  intro v w d m L u i j
  obtain ⟨ha,hc,hf,fin,red⟩ := bounds
  obtain ⟨x,t1,t2,t3⟩ := u.ld a b ha i
  obtain ⟨y,v1,v2,v3⟩ := u.lm c e hc j
  obtain ⟨z,z1,z2,z3⟩ := u.rate
  let pt0 : Token.Point f := ⟨z,x,y,z1,fun r => z2 (fin.symm.trans r),t1,t2,v1,v2⟩
  have g : (combine d m L).Valid f.finite := fin.symm ▸ u.valid
  have r : s.line.holds pt0.home pt0.x (combine d m L).L := by
    simp only [Token.Point.home,pt0,fin]
    exact z3
  have r1 := (t3.extend (valid_time t1 t2)).port t1 t2 pt m L
  have r2 := (v3.extend (valid_time v1 v2)).star v1 v2 qt d L
  have out := Token.sound pt0 hf g r r1 r2 cert
  rw [red,fin] at out
  exact out

end LocalPoly
end
