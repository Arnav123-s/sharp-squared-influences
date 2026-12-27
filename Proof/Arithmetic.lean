-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
Exact arithmetic for the finite certificates. The coefficients are integers.
Every entry represents a polynomial with specified rounding and error bounds.
-/

set_option autoImplicit false
namespace Token

structure Format where
  bits : Nat
  finite : Bool
  nx : Nat := 16
  ny : Nat := 16
  nz : Nat := 16
  reduced : Bool := false

structure Tile where
  x : Nat
  y : Nat
  z : Nat
  scale : Nat
  upper : Int
  width : Int
  cap : Nat

namespace Format

noncomputable def unitX (f : Format) := Nat.pow 2 f.bits
noncomputable def unitY (f : Format) := Nat.pow 2 (f.bits * f.nx)
noncomputable def unitZ (f : Format) := Nat.pow 2 (f.bits * (f.nx*f.ny))

noncomputable def upX (f : Format) := if f.finite then f.unitX+1 else 1
noncomputable def upY (f : Format) := f.unitY+1
noncomputable def upZ (f : Format) := f.unitZ+1

noncomputable def mask (f : Format) : Nat :=
  (Nat.pow 2 (f.bits-1)) * ((Nat.pow 2 (f.bits * (f.nx*f.ny*f.nz)) - 1) / (f.unitX-1))

noncomputable def bump (f : Format) (p : Tile) (x y z s : Nat) : Tile :=
  let a := x-p.x
  let b := y-p.y
  let c := z-p.z
  let d := s-p.scale
  let k := Nat.pow 2 d * Nat.pow f.upX a * Nat.pow f.upY b * Nat.pow f.upZ c
  ⟨x,y,z,s, p.upper * (Int.ofNat k), p.width * (Int.ofNat k),
     p.cap * Nat.pow 2 (a+b+c+d)⟩

noncomputable def add (f : Format) (p q : Tile) : Tile :=
  let x := max p.x q.x
  let y := max p.y q.y
  let z := max p.z q.z
  let s := max p.scale q.scale
  let a := f.bump p x y z s
  let b := f.bump q x y z s
  ⟨x,y,z,s,a.upper+b.upper,a.width+b.width,a.cap+b.cap⟩
end Format

noncomputable def const (v : Nat) : Tile := ⟨0,0,0,0,Int.ofNat v,0,v⟩
noncomputable def dyad (v d s : Nat) : Tile := ⟨0,0,0,s,Int.ofNat v,Int.ofNat d,v+d⟩

noncomputable def negate (v : Tile) : Tile :=
  ⟨v.x,v.y,v.z,v.scale,v.width-v.upper,v.width,v.cap*2⟩

noncomputable def mul (p q : Tile) : Tile :=
  ⟨p.x+q.x,p.y+q.y,p.z+q.z,p.scale+q.scale,p.upper*q.upper,
    p.width*q.upper+p.upper*q.width,2*p.cap*q.cap⟩

structure Strip where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  s : Nat

noncomputable def strip (x y z k : Nat) (v : Strip) : Tile :=
  ⟨x,y,z,v.s,Int.ofNat (v.a+k*v.b),Int.ofNat (v.c+k*v.d),v.a+v.b+v.c+v.d⟩

noncomputable def xstrip (f : Format) := strip 1 0 0 f.unitX
noncomputable def ystrip (f : Format) := strip 0 1 0 f.unitY
noncomputable def zstrip (f : Format) := strip 0 0 1 f.unitZ

noncomputable def test (f : Format) (p : Tile) : Bool :=
  let m := f.mask
  let t := (Int.ofNat m + p.upper - p.width).toNat
  p.x < f.nx && p.y < f.ny && p.z < f.nz &&
  2*p.cap < Nat.pow 2 (f.bits-1) && Nat.land t m == m

structure Left where
  p : Strip
  e : Strip
  dp : Strip
  de : Strip
  T : Strip
  D : Strip
  B : Strip
  j : Strip
  k : Strip
  H : Strip
  J : Strip
  JB : Strip

structure Right where
  E : Strip
  y : Strip
  N : Strip
  F : Strip
  G : Strip
  FW : Strip
  KD : Strip
  MB : Strip

noncomputable def score (f : Format) (l : Strip) (u : Left) (v : Right) : Bool :=
  let p := ystrip f u.p
  let e := ystrip f u.e
  let dp := ystrip f u.dp
  let de := ystrip f u.de
  let T := ystrip f u.T
  let D := ystrip f u.D
  let B := ystrip f u.B
  let j := ystrip f u.j
  let k := ystrip f u.k
  let H := ystrip f u.H
  let J := ystrip f u.J
  let JB := ystrip f u.JB
  let E := zstrip f v.E
  let y := zstrip f v.y
  let N := zstrip f v.N
  let F := zstrip f v.F
  let G := zstrip f v.G
  let FW := zstrip f v.FW
  let KD := zstrip f v.KD
  let MB := zstrip f v.MB
  let L := xstrip f l
  let h := dyad 726818 1 20
  let half := dyad 1 0 1
  let two := const 2
  let q := f.add L (negate j)
  let r := f.add L k
  let X := f.add q N
  let Y := f.add r N
  let Z := f.add L N
  let U := f.add L B
  let R := if f.finite then f.add (const 5) (negate L) else const 0
  let M := if f.finite then mul (mul (const 16) L) L else const 1
  let den := mul (mul U T) M
  let c := mul (mul two JB) M
  let a := f.add c (mul (mul (mul two R) r) U)
  let b := f.add c (mul (mul (mul two R) q) U)
  let A := f.add den (mul de a)
  let Bn := f.add den (negate (mul dp b))
  let RH := mul R H
  let mult := if f.reduced then half else E
  let P := f.add (mul (mul (mul (mul (mul RH y) U) X) Y) Z)
    (mul (mul (mul mult F) N) (f.add (f.add (mul (mul (mul RH (f.add r X)) U) Z)
      (mul (mul (f.add (mul L D) (mul h B)) M) Z)) (mul (mul J U) M)))
  let hn := mul h N
  let gx := f.add (mul hn X) (mul q (f.add (mul G X) FW))
  let gy := f.add (mul hn Y) (mul r (f.add (mul G Y) FW))
  let X2 := mul X X
  let Y2 := mul Y Y
  let ey := f.add (f.add (f.add (mul (mul hn E) Y2) (mul (mul (mul r half) r) Y))
       (mul (mul r KD) Y)) (negate (mul r MB))
  let g := mul (mul two T) den
  let delta := f.add (mul g (mul (mul (f.add hn FW) X) Y)) (negate (mul g (f.add (mul (mul (mul G N) X) Y)
    (mul (mul FW N) (f.add X Y)))))
  let d := f.add (f.add delta
     (mul (mul (mul e a) gx) Y2)) (mul (mul (mul p b) gy) X2)
  let Q := f.add (mul (mul (mul (mul (mul e A) gx) E) Y2) Y)
     (mul (mul (mul p Bn) ey) X2)
  let S := f.add (mul (mul (mul (mul (const 4) T) X) P) Q)
    (negate (mul (mul (mul H mult) Z) (mul d d)))
  test f Bn && test f d && test f Q && test f S

end Token
