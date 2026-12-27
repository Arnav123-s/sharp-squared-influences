-- SPDX-License-Identifier: Apache-2.0
import Proof.Models

/-!
The elementary functions and the polynomials tested on each box.
-/

set_option autoImplicit false
namespace LocalPoly

noncomputable def hh : T := ⟨837963523372001241319907,0,0,1,true⟩
noncomputable def one : T := T.exactZ 1
noncomputable def half : T := T.binary 604462909807314587353088
noncomputable def beta0 : T := T.binary 1650467085762941002186752

namespace Scale
noncomputable def unit : Nat := 1208925819614629174706176
noncomputable def poly (z w : Nat) : Nat :=
  20922789888000*z^0*w^16 +
  20922789888000*z^1*w^15 +
  10461394944000*z^2*w^14 +
  3487131648000*z^3*w^13 +
  871782912000*z^4*w^12 +
  174356582400*z^5*w^11 +
  29059430400*z^6*w^10 +
  4151347200*z^7*w^9 +
  518918400*z^8*w^8 +
  57657600*z^9*w^7 +
  5765760*z^10*w^6 +
  524160*z^11*w^5 +
  43680*z^12*w^4 +
  3360*z^13*w^3 +
  240*z^14*w^2 +
  16*z^15*w^1

noncomputable def denom (w : Nat) := 20922789888000*w^16

noncomputable def weight := 64 * unit
noncomputable def low (a : Nat) := poly a weight
noncomputable def high (a : Nat) := low a + 2*a^16
noncomputable def mult := unit * (denom weight)^64

noncomputable def value (a : Nat) : T :=
  let x := mult/(high a)^64
  let d := (low a)^64
  let y := (mult+d-1)/d
  ⟨Int.ofNat x,0,0,(y:Int)-x,true⟩

noncomputable def broad (a : Nat) : T :=
  let d := 2*(low a)^64
  let k := Int.ofNat ((mult+d-1)/d)
  ⟨k,0,0,k,true⟩

noncomputable def small (b : Nat) : T :=
  let c := (b^2)/(2*unit)
  let q := 3*unit*unit
  ⟨den,-(b:Int),Int.ofNat c,Int.ofNat (1+(b^3+q-1)/q),true⟩

noncomputable def close (a b : Nat) : T :=
  if 2*b ≤ unit then (value a).times (small b) else broad (a-b)

end Scale

noncomputable def coeff (kind i : Nat) : Nat :=
  if kind == 0 then 2*i+1 else
    if kind == 1 then (2*i+1)*(2*i+2) else 2*(i+1)

noncomputable def start (kind n : Nat) : T :=
  let k := 2*coeff kind n
  let c := if kind == 2 then (2:Nat) else 3
  let w := Int.ofNat ((c*Scale.unit+k-1)/k)
  ⟨w,0,0,w,true⟩

noncomputable def seriesTerm (kind i : Nat) := T.fraction 1 (Int.ofNat (coeff kind i))

noncomputable def ladder (kind n : Nat) (s : T) : Nat → T :=
  Nat.rec (motive := fun _ => T) (start kind n)
    (fun i prev => (seriesTerm kind (n-(i+1))).plus (prev.times s))

theorem ladder_s (kind n : Nat) (s : T) (i : Nat) :
    ladder kind n s (i+1) =
    (seriesTerm kind (n-(i+1))).plus ((ladder kind n s i).times s) := rfl

noncomputable def affine (a b : Nat) : T := ⟨Int.ofNat a,Int.ofNat b,0,0,true⟩
structure Data (α : Type) where
  x : α
  s : α
  E : α
  p : α
  e : α
  V : α
  y : α
  F : α
  j : α
  k : α
  J : α
  U : α
  Z : α
  h : α

noncomputable def first (a b : Nat) : Data T :=
  let x := affine a b
  let s := x.times x
  let E := one.minus s
  let V := ladder 0 28 s 28
  let tail := ladder 0 28 s 27
  let y := ladder 1 28 s 28
  let U := V.minus tail
  let F := (hh.minus y).over E
  let w := V.minus y
  let j := (x.times V).minus (s.times w)
  let k := (x.times V).plus (s.times w)
  let J := (V.times V).minus ((s.times w).times w)
  let p := (one.plus x).times half
  let e := (one.minus x).times half
  let al := hh.plus (s.times F)
  let t := V.minus al
  let Z := (al.times al).minus ((s.times t).times t)
  ⟨x,s,E,p,e,V,y,F,j,k,J,U,Z,hh⟩

noncomputable def second (a b : Nat) : Data T :=
  let k := affine a b
  let rem := Scale.close a b
  let x := one.minus rem
  let s := x.times x
  let E := rem.times (one.plus x)
  let rr := ladder 2 12 (rem.times half) 12
  let j := hh.minus (rem.times rr)
  let iv := x.inv
  let V := ((j.plus k).times half).times iv
  let y := (((j.minus ((rem.times x).times V)).times iv).times iv)
  let F := ((((rr.plus (x.times V)).minus ((one.plus x).times hh)).times iv).times iv).over (one.plus x)
  let J := ((j.times k).times iv).times iv
  let p := (one.plus x).times half
  let e := rem.times half
  let U := ((one.minus (E.times V)).times iv).times iv
  let Z := (rr.times (k.plus hh)).over (one.plus x)
  ⟨x,s,E,p,e,V,y,F,j,k,J,U,Z,hh⟩

noncomputable def curve (upper : Bool) (a b : Nat) :=
  if upper then second a b else first a b

namespace Calc
noncomputable def N (u : Data T) := (T.plus (T.times (T.exactZ 3) u.V) beta0)
noncomputable def W (u : Data T) := (T.minus (T.exactZ 1) (T.times u.E u.V))
noncomputable def R (u : Data T) := (T.minus (T.exactZ 1) (T.times u.E u.U))
noncomputable def KD (u : Data T) := (T.plus (T.times (N u) (T.binary 604462909807314587353088)) (T.times (T.exactZ 3) (T.plus (T.times (T.minus (T.times (T.exactZ 2) u.h) u.V) (W u)) (T.times u.F (T.minus u.s (T.times u.E (W u)))))))
noncomputable def MB (u : Data T) := (T.times (T.times (T.times (T.exactZ 9) u.F) (W u)) (W u))
noncomputable def delta (u : Data T) := (T.plus (T.plus (T.plus (N u) (T.times (T.times (T.binary 5440166188265831286177792) (T.minus (T.times (T.times (T.exactZ 2) u.h) u.E) (T.exactZ 1))) u.U)) (T.times (T.times (T.exactZ 9) (T.minus (T.times (T.exactZ 2) u.h) u.V)) (R u))) (T.times (T.times (T.exactZ 3) u.F) (T.plus (T.times (T.exactZ 4) u.s) (T.times u.E (T.minus (T.exactZ 1) (T.times (T.exactZ 3) (R u)))))))
noncomputable def gamma (u : Data T) := (T.minus (T.times (N u) (delta u)) (T.times (T.times (T.times (T.exactZ 27) u.s) u.U) (T.plus (T.times (T.minus (T.times (T.exactZ 2) u.h) u.V) u.U) (T.times (T.times (T.exactZ 2) u.F) (R u)))))
noncomputable def al (u : Data T) := (T.plus u.h (T.times u.s u.F))
noncomputable def c (u : Data T) := (T.plus u.h (T.times u.s (T.minus u.V u.y)))
noncomputable def uu (u : Data T) := (T.plus (T.times (T.times u.E u.V) (T.minus u.V (al u))) (T.times u.y (c u)))
noncomputable def P0 (u : Data T) := (T.times (T.times (N u) u.h) u.Z)
noncomputable def P1 (u : Data T) := (T.plus (T.times u.y u.Z) (T.times (N u) (T.plus (T.minus (T.times (T.times (T.exactZ 2) u.F) (c u)) (T.times u.V u.V)) (T.times (al u) u.y))))
noncomputable def P2 (u : Data T) := (T.plus (T.minus (T.times u.F (N u)) (T.times u.V u.V)) (T.times (al u) u.y))
noncomputable def Q1 (u : Data T) := (T.plus (T.minus (T.times (T.times u.h (N u)) (T.minus u.V u.y)) (T.times u.h (uu u))) (T.times (T.times u.E u.F) u.Z))
noncomputable def Q2 (u : Data T) := (T.plus (T.times u.h (T.minus u.V u.y)) (T.times (T.times (T.exactZ 2) u.F) (c u)))
noncomputable def firstA (u : Data T) := (T.plus (T.times (T.times (T.exactZ 2) u.h) (T.plus (P1 u) (T.times (P0 u) (T.binary 604462909807314587353088)))) (Q1 u))
noncomputable def secondA (u : Data T) := (T.plus (T.times (T.times (T.exactZ 2) u.h) (T.plus (T.plus (P2 u) (T.times (P1 u) (T.binary 604462909807314587353088))) (T.times (P0 u) (T.fraction 1 6)))) (Q2 u))
noncomputable def thirdA (u : Data T) := (T.plus (T.times (T.times (T.exactZ 2) u.h) (T.plus (T.plus (T.times (P2 u) (T.binary 604462909807314587353088)) (T.times (P1 u) (T.fraction 1 6))) (T.times (P0 u) (T.fraction 1 24)))) u.F)
noncomputable def WW (u : Data T) := (T.times (T.times u.V (T.plus (T.exactZ 3) (T.times (T.exactZ 2) u.V))) (T.fraction 1 5))
noncomputable def c01 (u : Data T) := (KD u)
noncomputable def c02 (u : Data T) := (T.minus u.F (T.times u.V (T.fraction 1 6)))
noncomputable def c03 (u : Data T) := (T.minus (T.times u.V (T.binary 604462909807314587353088)) u.F)
noncomputable def c04 (u : Data T) := u.U
noncomputable def c05 (u : Data T) := (delta u)
noncomputable def c06 (u : Data T) := (gamma u)
noncomputable def c07 (u : Data T) := (T.minus (firstA u) (T.times (WW u) (T.fraction 159 1000)))
noncomputable def c08 (u : Data T) := (T.minus (secondA u) (T.times (WW u) (T.fraction 212 1000)))
noncomputable def c09 (u : Data T) := (T.minus (thirdA u) (T.times (WW u) (T.fraction 75 1000)))
noncomputable def c10 (u : Data T) := (T.minus (P2 u) (T.times (WW u) (T.fraction 1896 10000)))
noncomputable def c11 (u : Data T) := (T.minus (T.minus (P2 u) (T.times (P0 u) (T.fraction 1 30))) (T.times (WW u) (T.fraction 1411 10000)))
noncomputable def c12 (u : Data T) := (T.plus (T.plus (T.plus (T.times (P0 u) (T.fraction 1 5)) (P1 u)) (T.times (T.exactZ 4) (P2 u))) (T.times (WW u) (T.fraction 394 1000)))
noncomputable def dp (u : Data T) := (T.times u.x u.p)
noncomputable def de (u : Data T) := (T.times u.x u.e)
noncomputable def JB (u : Data T) := (T.times u.F (N u))
noncomputable def G (u : Data T) := (T.times u.V (T.binary 604462909807314587353088))
noncomputable def FW (u : Data T) := (T.times (T.times (T.binary 1813388729421943762059264) u.F) (W u))

noncomputable def port (u : Data T) (p : Token.Left) : Bool :=
  u.p.cert p.p &&
  u.e.cert p.e &&
  (dp u).cert p.dp &&
  (de u).cert p.de &&
  u.V.cert p.T &&
  u.y.cert p.D &&
  (N u).cert p.B &&
  u.j.cert p.j &&
  u.k.cert p.k &&
  u.E.cert p.H &&
  u.J.cert p.J &&
  (JB u).cert p.JB

noncomputable def star (u : Data T) (p : Token.Right) : Bool :=
  u.E.cert p.E &&
  u.y.cert p.y &&
  (N u).cert p.N &&
  u.F.cert p.F &&
  (G u).cert p.G &&
  (FW u).cert p.FW &&
  (KD u).cert p.KD &&
  (MB u).cert p.MB

noncomputable def margin (u : Data T) : Bool :=
  (c01 u).passes &&
  (c02 u).passes &&
  (c03 u).passes &&
  (c04 u).passes &&
  (c05 u).passes &&
  (c06 u).passes &&
  (c07 u).passes &&
  (c08 u).passes &&
  (c09 u).passes &&
  (c10 u).passes &&
  (c11 u).passes &&
  (c12 u).passes

end Calc
end LocalPoly
