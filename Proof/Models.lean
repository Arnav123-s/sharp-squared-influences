-- SPDX-License-Identifier: Apache-2.0
import Proof.Arithmetic

/-!
Primitive interval operations used in the polynomial certificates.
-/

set_option autoImplicit false

namespace LocalPoly

noncomputable def den : Int := 1208925819614629174706176

noncomputable def magnitude (a : Int) := Int.ofNat a.natAbs
noncomputable def ceilDiv (a b : Int) := -((-a)/b)

structure T where
  a : Int
  b : Int
  c : Int
  r : Int
  ok : Bool := true

namespace T

noncomputable def exactZ (i : Int) : T := ⟨i*den,0,0,0,true⟩
noncomputable def fraction (i j : Int) : T := ⟨(i*den)/j,0,0,1,decide (0 < j)⟩
noncomputable def binary (v : Int) : T := ⟨v,0,0,0,true⟩
noncomputable def mass (x : T) := magnitude x.a + magnitude x.b + magnitude x.c
noncomputable def lower (x : T) := x.a - magnitude x.b + min x.c 0 - x.r
noncomputable def upper (x : T) := x.a + magnitude x.b + max x.c 0 + x.r
noncomputable def plus (x y : T) : T :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.r+y.r,x.ok && y.ok⟩
noncomputable def neg (x : T) : T := ⟨-x.a,-x.b,-x.c,x.r,x.ok⟩
noncomputable def minus (x y : T) := plus x y.neg
noncomputable def scale (i : Int) (x : T) : T :=
  ⟨i*x.a,i*x.b,i*x.c,magnitude i*x.r,x.ok⟩
noncomputable def err (x y : T) :=
  x.r*(y.mass+y.r) + y.r*x.mass + magnitude (x.b*y.c+x.c*y.b) + magnitude (x.c*y.c)
noncomputable def times (x y : T) : T :=
  ⟨x.a*y.a/den, (x.a*y.b+x.b*y.a)/den, (x.a*y.c+x.b*y.b+x.c*y.a)/den,
    3+ceilDiv (err x y) den, x.ok && y.ok⟩

noncomputable def safe (x : T) := x.a - magnitude x.b - magnitude x.c - x.r
noncomputable def guess (x : T) : T :=
  let d := den*den/x.a
  let e := (-(d*x.b))/x.a
  let f := (-(d*x.c+e*x.b))/x.a
  ⟨d,e,f,0,true⟩

noncomputable def inv (x : T) : T :=
  let q := x.guess
  let y := (exactZ 1).minus (q.times x)
  ⟨q.a,q.b,q.c,ceilDiv ((y.mass+y.r)*den) x.safe,x.ok && decide (0 < x.safe)⟩
noncomputable def over (x y : T) : T := times x y.inv
end T

namespace T
noncomputable def top (x : T) (s : Int) : Int := x.a+x.b*s+max x.c 0+x.r
noncomputable def bot (x : T) (s : Int) : Int := x.a+x.b*s+min x.c 0-x.r
noncomputable def clamp (x : T) (s : Int) (a b k : Nat) : Bool :=
  decide (x.top s * Int.ofNat (Nat.pow 2 k) ≤ den*a) &&
  decide (den*((a:Int)-b) ≤ x.bot s * Int.ofNat (Nat.pow 2 k))
noncomputable def cert (x : T) (p : Token.Strip) : Bool :=
  x.ok && x.clamp (-1) p.a p.c p.s && x.clamp 1 p.b p.d p.s
noncomputable def passes (x : T) : Bool := x.ok && decide (0 ≤ x.lower)
end T

end LocalPoly
