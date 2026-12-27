-- SPDX-License-Identifier: Apache-2.0
import Proof.Arithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
Soundness of the integer operations under evaluation on the real unit box.
-/

noncomputable section
namespace Token

noncomputable def ones (b : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ prev => 1 + b * prev)

theorem ones_z (b : ℕ) : ones b 0 = 0 := rfl
theorem ones_s (b n : ℕ) : ones b (n+1) = 1 + b * ones b n := rfl

theorem ones_formula {b : ℕ} (hp : 1 < b) (n : ℕ) :
    (b^n-1)/(b-1) = ones b n := by
  have he (m : ℕ) : ones b m * (b-1) + 1 = b^m := by
    induction m with
    | zero => simp [ones_z]
    | succ m ih =>
      rw [ones_s,pow_succ,← ih]
      suffices ∀ t : ℕ, b = t+1 → (1+b*ones b m)*t+1 = (ones b m*t+1)*b from
        this (b-1) (by omega)
      intro t h
      generalize ones b m = a
      rw [h]
      ring
  rw [← he n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

noncomputable def marks (k n : ℕ) := 2^k * ones (2^(k+1)) n

theorem marks_next (k n : ℕ) :
    marks k (n+1) = 2^(k+1)*marks k n + 2^k := by
  simp only [marks, ones_s]
  ring

theorem mask_eq (f : Format) {k : ℕ} (h : f.bits = k+1) :
    f.mask = marks k (f.nx*f.ny*f.nz) := by
  have one : 1 < 2^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  simp only [Format.mask, Format.unitX,h,Nat.pow_eq,Nat.add_sub_cancel,marks]
  rw [pow_mul 2 (k+1) (f.nx*f.ny*f.nz),ones_formula one]

noncomputable def Guard (k n code : ℕ) : Prop :=
  ∀ i : ℕ, (marks k n).testBit i = true → code.testBit i = true

theorem of_and {k n t : ℕ} (h : Nat.land t (marks k n) = marks k n) :
    Guard k n t := by
  intro i hi
  have u : (t &&& marks k n).testBit i = true := by
    change (Nat.land t (marks k n)).testBit i = true
    rw [h,hi]
  simpa only [Nat.testBit_and,hi,Bool.and_true] using u

theorem split_mark {k n d t : ℕ} (hd : d < 2^(k+1))
    (h : Guard k (n+1) (2^(k+1)*t + d)) : 2^k ≤ d ∧ Guard k n t := by
  have p : (2:ℕ)^k < 2^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  constructor
  · have z := h k (by rw [marks_next,Nat.testBit_two_pow_mul_add _ p,
      if_pos (by omega),Nat.testBit_two_pow_self])
    rw [Nat.testBit_two_pow_mul_add _ hd,if_pos (by omega)] at z
    exact Nat.testBit_implies_ge z
  · intro i hi
    have z := h (i+(k+1)) (by
      rw [marks_next,Nat.testBit_two_pow_mul_add _ p,
        if_neg (by omega),Nat.add_sub_cancel,hi])
    rwa [Nat.testBit_two_pow_mul_add _ hd,if_neg (by omega),Nat.add_sub_cancel] at z

end Token
end

noncomputable section
namespace Token

/-- A signed sum of at most n positions with a bound on the sum of absolute values. -/
inductive Ink (b : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℤ → ℝ → ℕ → Prop
  | nil : Ink b f n 0 0 0
  | dot (i : ℕ) (hi : i < n) (a : ℤ) :
      Ink b f n (a * (b:ℤ)^i) (a * f i) a.natAbs
  | join {p q : ℤ} {x y : ℝ} {l m : ℕ} :
      Ink b f n p x l → Ink b f n q y m → Ink b f n (p+q) (x+y) (l+m)
  | raise {p : ℤ} {x : ℝ} {l m : ℕ} :
      Ink b f n p x l → l ≤ m → Ink b f n p x m

namespace Ink

variable {b n l : ℕ} {p : ℤ} {x : ℝ} {f : ℕ → ℝ}

theorem empty (h : Ink b f 0 p x l) : p = 0 ∧ x = 0 := by
  induction h with
  | nil => simp
  | dot i hi a => omega
  | join _ _ a d => simp [a,d]
  | raise _ _ ih => exact ih

theorem split (h : Ink b f (n+1) p x l) :
    ∃ a q : ℤ, ∃ y : ℝ, p = b*q+a ∧ x = y + a*f 0 ∧ a.natAbs ≤ l ∧
      Ink b (fun i => f (i+1)) n q y l := by
  induction h with
  | nil => exact ⟨0,0,0,by simp,by simp,le_rfl,nil⟩
  | dot i hi a =>
    cases i with
    | zero => exact ⟨a,0,0,by simp,by simp,le_rfl,raise nil (Nat.zero_le _)⟩
    | succ i =>
      exact ⟨0,a*(b:ℤ)^i,a*f (i+1),by ring,by simp,by simp,dot i (by omega) a⟩
  | join _ _ w v =>
    obtain ⟨a,q,y,h1,h2,h3,h4⟩ := w
    obtain ⟨d,r,z,g1,g2,g3,g4⟩ := v
    exact ⟨a+d,q+r,y+z,by rw [h1,g1]; ring,by rw [h2,g2,Int.cast_add]; ring,
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add h3 g3),join h4 g4⟩
  | raise _ g w =>
    obtain ⟨a,q,y,h1,h2,h3,h4⟩ := w
    exact ⟨a,q,y,h1,h2,h3.trans g,raise h4 g⟩

end Ink

end Token
end

noncomputable section
namespace Token

namespace Ink
variable {n l : ℕ} {p : ℤ} {x : ℝ} {f : ℕ → ℝ}

theorem safe {k : ℕ}
    (h : Ink (2^(k+1)) f n p x l)
    (w : l < 2^k) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ (marks k n : ℤ) + p ∧
    (Guard k n ((marks k n : ℤ)+p).toNat → 0 ≤ x) := by
  induction n generalizing f p x with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h.empty
    simp
  | succ n ih =>
    obtain ⟨a,q,y,u,v,ha,t⟩ := h.split
    obtain ⟨hq,hy⟩ := ih t (fun i hi => hf _ (Nat.succ_lt_succ hi))
    let d := (2^k:ℕ) + a
    have h0 : 0 ≤ d := by unfold d; omega
    have h1 : d.toNat < 2^(k+1) := by
      rw [pow_succ]
      unfold d
      omega
    have eq : (marks k (n+1) : ℤ) + p =
        ((2^(k+1):ℕ):ℤ)*((marks k n:ℤ)+q) + d := by
      rw [marks_next,u,Nat.cast_add,Nat.cast_mul]
      unfold d
      ring
    rw [eq]
    refine ⟨by positivity,fun m => ?_⟩
    rw [Int.toNat_add (by positivity) h0,← Int.toNat_of_nonneg hq, ← Nat.cast_mul,
      Int.toNat_natCast] at m
    obtain ⟨hd,ht⟩ := split_mark h1 m
    have aq : 0 ≤ a := by unfold d at hd; omega
    rw [v]
    exact add_nonneg (hy ht) (mul_nonneg (by exact_mod_cast aq) (hf _ (by omega)))
end Ink

end Token
end

noncomputable section
namespace Token

structure Tri where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Tri

noncomputable def null : Tri := ⟨0,0,0⟩
noncomputable def sum (d e : Tri) : Tri := ⟨d.x+e.x,d.y+e.y,d.z+e.z⟩
noncomputable def diff (d e : Tri) : Tri := ⟨d.x-e.x,d.y-e.y,d.z-e.z⟩
noncomputable def inside (a d : Tri) : Prop := a.x ≤ d.x ∧ a.y ≤ d.y ∧ a.z ≤ d.z
noncomputable def bounded (a : Tri) (f : Format) : Prop := a.x < f.nx ∧ a.y < f.ny ∧ a.z < f.nz

theorem inside.sum {a b d e : Tri} (h : a.inside d) (k : b.inside e) :
    (a.sum b).inside (d.sum e) :=
  ⟨Nat.add_le_add h.1 k.1,Nat.add_le_add h.2.1 k.2.1,Nat.add_le_add h.2.2 k.2.2⟩

theorem inside.subset {a d : Tri} {f : Format} (h : a.inside d)
    (k : d.bounded f) : a.bounded f :=
  ⟨h.1.trans_lt k.1,h.2.1.trans_lt k.2.1,h.2.2.trans_lt k.2.2⟩

theorem sum_diff {d e : Tri} (h : d.inside e) : d.sum (e.diff d) = e := by
  simp only [sum,diff,Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2.1,Nat.add_sub_of_le h.2.2]

end Tri

namespace Format
noncomputable def addr (f : Format) (a : Tri) := a.x+f.nx*(a.y+f.ny*a.z)
noncomputable def read (f : Format) (n : ℕ) : Tri :=
  ⟨n%f.nx,n/f.nx%f.ny,n/f.nx/f.ny⟩

theorem read_addr {f : Format} {a : Tri} (h : a.bounded f) :
    f.read (f.addr a) = a := by
  have x : 0 < f.nx := Nat.zero_lt_of_lt h.1
  have y : 0 < f.ny := Nat.zero_lt_of_lt h.2.1
  simp only [read,addr,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ x,
    Nat.mod_eq_of_lt h.1,Nat.div_eq_of_lt h.1,zero_add,Nat.add_mul_div_left _ _ y,
    Nat.mod_eq_of_lt h.2.1,Nat.div_eq_of_lt h.2.1]

theorem addr_bound {f : Format} {a : Tri} (h : a.bounded f) :
    f.addr a < f.nx*f.ny*f.nz := by
  have inner : a.y+f.ny*a.z < f.ny*f.nz := by
    have u := Nat.mul_le_mul_left f.ny (Nat.succ_le_of_lt h.2.2)
    rw [Nat.mul_succ] at u
    have := h.2.1
    omega
  have u := Nat.mul_le_mul_left f.nx (Nat.succ_le_of_lt inner)
  rw [Nat.mul_succ,← mul_assoc f.nx f.ny] at u
  have := h.1
  unfold addr
  omega

theorem addr_sum (f : Format) (a b : Tri) :
    f.addr (a.sum b) = f.addr a + f.addr b := by
  simp only [addr,Tri.sum]
  ring
end Format

end Token
end

noncomputable section
namespace Token

structure Point (f : Format) where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 ≤ x
  hxb : f.finite = true → x ≤ 1
  hy : 0 ≤ y
  hyb : y ≤ 1
  hz : 0 ≤ z
  hzb : z ≤ 1

namespace Point
variable {f : Format}
noncomputable def home (w : Point f) := if f.finite then 1-w.x else 1
noncomputable def mono (w : Point f) (d a : Tri) : ℝ :=
  w.x^a.x * w.home^(d.x-a.x) *
  (w.y^a.y * (1-w.y)^(d.y-a.y)) *
  (w.z^a.z * (1-w.z)^(d.z-a.z))

theorem mono_nonneg (w : Point f) (d a : Tri) : 0 ≤ w.mono d a := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := sub_nonneg.mpr w.hyb
  have := sub_nonneg.mpr w.hzb
  have hh : 0 ≤ w.home := by
    unfold home
    split
    · exact sub_nonneg.mpr (w.hxb ‹_›)
    · exact zero_le_one
  unfold mono
  positivity

theorem mono_sum (w : Point f) {a b d e : Tri}
    (u : a.inside d) (v : b.inside e) :
    w.mono (d.sum e) (a.sum b) = w.mono d a * w.mono e b := by
  have j (p q r s : ℕ) (m : r ≤ p) (n : s ≤ q) :
      p+q-(r+s) = (p-r)+(q-s) := by omega
  simp only [mono,Tri.sum,j _ _ _ _ u.1 v.1,j _ _ _ _ u.2.1 v.2.1,
    j _ _ _ _ u.2.2 v.2.2,pow_add]
  ring
end Point

inductive Record {f : Format} (w : Point f) (d : Tri) : ℤ → ℝ → ℕ → Prop
  | dot (a : Tri) (ha : a.inside d) (c : ℤ) :
      Record w d (c * (f.unitX : ℤ)^f.addr a) (c * w.mono d a) c.natAbs
  | sum {p q : ℤ} {x y : ℝ} {u v : ℕ} :
      Record w d p x u → Record w d q y v → Record w d (p+q) (x+y) (u+v)
  | raise {p : ℤ} {x : ℝ} {u v : ℕ} :
      Record w d p x u → u ≤ v → Record w d p x v

end Token
end

noncomputable section
namespace Token

namespace Record
variable {f : Format} {w : Point f} {p q : ℤ} {x y : ℝ} {u v : ℕ} {d e : Tri}
theorem prod_atom {a : Tri} (h : a.inside d) (c : ℤ)
    (g : Record w e q y v) :
    Record w (d.sum e) (c*(f.unitX:ℤ)^f.addr a*q) (c*w.mono d a*y) (c.natAbs*v) := by
  induction g with
  | dot b v k =>
    have j := dot (w:=w) (a.sum b) (h.sum v) (c*k)
    rw [Int.natAbs_mul,Int.cast_mul,Point.mono_sum w h v,
      Format.addr_sum,pow_add] at j
    convert j using 1 <;> ring
  | sum _ _ i j =>
    rw [mul_add,mul_add,mul_add]
    exact sum i j
  | raise _ l i => exact raise i (Nat.mul_le_mul_left _ l)

theorem prod (r : Record w d p x u) (s : Record w e q y v) :
    Record w (d.sum e) (p*q) (x*y) (u*v) := by
  induction r with
  | dot _ h c => exact prod_atom h c s
  | sum _ _ i j =>
    rw [add_mul,add_mul,add_mul]
    exact sum i j
  | raise _ l i => exact raise i (Nat.mul_le_mul_right _ l)

theorem neg (r : Record w d p x u) :
    Record w d (-p) (-x) u := by
  induction r with
  | dot a h c =>
    simpa only [Int.cast_neg,neg_mul,Int.natAbs_neg] using dot (w:=w) a h (-c)
  | sum _ _ i j => simpa only [neg_add] using sum i j
  | raise _ l i => exact raise i l

theorem sub (r : Record w d p x u) (s : Record w d q y v) :
    Record w d (p-q) (x-y) (u+v) := by
  simpa only [sub_eq_add_neg] using sum r s.neg

theorem pack (r : Record w d p x u) (hd : d.bounded f) :
    Ink f.unitX (fun i => w.mono d (f.read i)) (f.nx*f.ny*f.nz) p x u := by
  induction r with
  | dot a h c =>
    have j := h.subset hd
    have k := Ink.dot (b:=f.unitX) (f:=fun i => w.mono d (f.read i))
      (f.addr a) (Format.addr_bound j) c
    rwa [Format.read_addr j] at k
  | sum _ _ i j => exact Ink.join i j
  | raise _ l i => exact Ink.raise i l
end Record

end Token
end

noncomputable section
namespace Token

namespace Record
variable {f : Format} {w : Point f} {p q : ℤ} {x y : ℝ} {u v : ℕ} {d e : Tri}

theorem nonneg (r : Record w d p x u) (hb : 0 < f.bits) (hd : d.bounded f)
    (hu : u < 2^(f.bits-1)) (h : Nat.land ((f.mask:ℤ)+p).toNat f.mask = f.mask) :
    0 ≤ x := by
  obtain ⟨k,hk⟩ : ∃ k, f.bits = k+1 := ⟨f.bits-1,by omega⟩
  have a := r.pack hd
  rw [Format.unitX,hk,Nat.pow_eq] at a
  rw [hk,Nat.add_sub_cancel] at hu
  rw [mask_eq f hk] at h
  exact (a.safe hu (fun i _ => w.mono_nonneg d (f.read i))).2 (of_and h)

end Record

end Token
end

noncomputable section
namespace Token

noncomputable def ax : Tri := ⟨1,0,0⟩
noncomputable def ay : Tri := ⟨0,1,0⟩
noncomputable def az : Tri := ⟨0,0,1⟩

namespace Record
variable {f : Format} {w : Point f} {p q : ℤ} {x y : ℝ} {u v : ℕ} {d e : Tri}

theorem number (w : Point f) (n : ℕ) : Record w Tri.null n n n := by
  simpa [Point.mono,Format.addr,Tri.null] using
    dot (w:=w) (d:=Tri.null) Tri.null ⟨le_rfl,le_rfl,le_rfl⟩ n

theorem ax_line (w : Point f) (i j : ℕ) :
    Record w ax ((i+f.unitX*j:ℕ):ℤ) (i*w.home+j*w.x) (i+j) := by
  have t := sum (dot (w:=w) (d:=ax) Tri.null (by simp [ax,Tri.null,Tri.inside]) (i:ℤ))
    (dot (w:=w) (d:=ax) ax ⟨le_rfl,le_rfl,le_rfl⟩ (j:ℤ))
  simpa [ax,Tri.null,Point.mono,Format.addr,mul_comm] using t

theorem ay_line (w : Point f) (i j : ℕ) :
    Record w ay ((i+f.unitY*j:ℕ):ℤ) (i*(1-w.y)+j*w.y) (i+j) := by
  have t := sum (dot (w:=w) (d:=ay) Tri.null (by simp [ay,Tri.null,Tri.inside]) (i:ℤ))
    (dot (w:=w) (d:=ay) ay ⟨le_rfl,le_rfl,le_rfl⟩ (j:ℤ))
  have ee : f.unitY = f.unitX^f.nx := by
    simp only [Format.unitY,Format.unitX,Nat.pow_eq,pow_mul]
  simpa [ay,Tri.null,Point.mono,Format.addr,ee,mul_comm] using t

theorem az_line (w : Point f) (i j : ℕ) :
    Record w az ((i+f.unitZ*j:ℕ):ℤ) (i*(1-w.z)+j*w.z) (i+j) := by
  have t := sum (dot (w:=w) (d:=az) Tri.null (by simp [az,Tri.null,Tri.inside]) (i:ℤ))
    (dot (w:=w) (d:=az) az ⟨le_rfl,le_rfl,le_rfl⟩ (j:ℤ))
  have ee : f.unitZ = f.unitX^(f.nx*f.ny) := by
    simp only [Format.unitZ,Format.unitX,Nat.pow_eq,pow_mul]
  simpa [az,Tri.null,Point.mono,Format.addr,ee,mul_comm] using t
end Record

end Token
end

noncomputable section
namespace Token

namespace Record
variable {f : Format} {w : Point f} {p q : ℤ} {x y : ℝ} {u v : ℕ} {d e : Tri}

theorem x_one (w : Point f) : Record w ax f.upX 1 2 := by
  by_cases h : f.finite = true
  · simpa [Point.home,Format.upX,h,add_comm] using ax_line w 1 1
  · have t : Record w ax f.upX 1 1 := by
      simpa [Point.home,Format.upX,h] using ax_line w 1 0
    exact t.raise (by decide)

theorem y_one (w : Point f) : Record w ay f.upY 1 2 := by
  simpa [Format.upY,add_comm] using ay_line w 1 1

theorem z_one (w : Point f) : Record w az f.upZ 1 2 := by
  simpa [Format.upZ,add_comm] using az_line w 1 1

theorem power (h : Record w d (u:ℤ) 1 2) (k : ℕ) :
    Record w ⟨d.x*k,d.y*k,d.z*k⟩ ((u^k:ℕ):ℤ) 1 (2^k) := by
  induction k with
  | zero => simpa only [Tri.null,pow_zero,mul_zero,Nat.cast_one] using number w 1
  | succ k ih =>
    simpa only [Tri.sum,Nat.mul_succ,pow_succ,Nat.cast_mul,one_mul] using prod ih h

theorem elevate (w : Point f) (a b c j : ℕ) :
    Record w ⟨a,b,c⟩
      (((2^j)*f.upX^a*f.upY^b*f.upZ^c:ℕ):ℤ) ((2:ℝ)^j) (2^(a+b+c+j)) := by
  have v := prod (prod (prod (number w (2^j)) ((x_one w).power a))
    ((y_one w).power b)) ((z_one w).power c)
  simp only [Tri.null,Tri.sum,ax,ay,az,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    zero_mul,mul_one,one_mul,zero_add,add_zero] at v ⊢
  rw [show a+b+c+j=j+a+b+c by omega,pow_add,pow_add,pow_add]
  exact v

end Record

end Token
end

noncomputable section
namespace Token

noncomputable def Tile.dim (p : Tile) : Tri := ⟨p.x,p.y,p.z⟩

/-- Evaluated at a fixed point. Each represented interval runs from u−r to u. -/
noncomputable def Covers {f : Format} (w : Point f) (p : Tile) (x : ℝ) : Prop :=
  ∃ a b : ℝ, Record w p.dim p.upper (a*2^p.scale) p.cap ∧
    Record w p.dim p.width (b*2^p.scale) p.cap ∧ x ≤ a ∧ a ≤ x+b

namespace Covers
variable {f : Format} {w : Point f} {p q : Tile} {x y : ℝ}

theorem nonneg (h : Covers w p x) (hb : 0 < f.bits) (t : test f p = true) :
    0 ≤ x := by
  obtain ⟨a,b,u,v,h1,h2⟩ := h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nat.pow_eq] at t
  obtain ⟨⟨⟨⟨i,j⟩,k⟩,l⟩,m⟩ := t
  have z := (u.sub v).nonneg hb ⟨i,j,k⟩ (by rw [← two_mul]; exact l) (by
    rw [← add_sub_assoc]
    exact m)
  rw [← sub_mul] at z
  linarith only [nonneg_of_mul_nonneg_left z (by positivity),h2]

theorem neg (h : Covers w p x) : Covers w (negate p) (-x) := by
  obtain ⟨a,b,u,v,h1,h2⟩ := h
  refine ⟨b-a,b,?_,v.raise (show p.cap ≤ p.cap*2 by omega),by linarith,by linarith⟩
  simp only [negate,Tile.dim,sub_mul,mul_two]
  exact v.sub u

end Covers

end Token
end

noncomputable section
namespace Token

namespace Covers
variable {f : Format} {w : Point f} {p q : Tile} {x y : ℝ}

theorem times (h : Covers w p x) (g : Covers w q y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Covers w (mul p q) (x*y) := by
  obtain ⟨a,b,u,v,r,s⟩ := h
  obtain ⟨c,d,m,n,t,j⟩ := g
  have a0 := hx.trans r
  have b0 : 0 ≤ b := by linarith only [r,s]
  have l := mul_le_mul_of_nonneg_left j a0
  have k := mul_le_mul_of_nonneg_right s hy
  refine ⟨a*c,b*c+a*d,?_,?_,mul_le_mul r t hy a0,?_⟩
  · simp only [mul,Tile.dim,pow_add]
    have e := (u.prod m).raise (show p.cap*q.cap ≤ 2*p.cap*q.cap by
      rw [mul_assoc]; omega)
    rw [show a*c*(2^p.scale*2^q.scale) = a*2^p.scale*(c*2^q.scale) by ring]
    exact e
  · simp only [mul,Tile.dim,pow_add]
    rw [show (b*c+a*d)*(2^p.scale*2^q.scale) =
      b*2^p.scale*(c*2^q.scale)+a*2^p.scale*(d*2^q.scale) by ring,
      mul_assoc 2 p.cap q.cap,two_mul]
    exact (v.prod m).sum (u.prod n)
  · linarith only [l,k,mul_le_mul_of_nonneg_left t b0]

theorem bump (h : Covers w p x) {i j k s : ℕ} (hi : p.x ≤ i) (hj : p.y ≤ j)
    (hk : p.z ≤ k) (hs : p.scale ≤ s) : Covers w (f.bump p i j k s) x := by
  obtain ⟨a,b,u,v,h1,h2⟩ := h
  have g := Record.elevate w (i-p.x) (j-p.y) (k-p.z) (s-p.scale)
  have aux {r : ℝ} {z : ℤ} (w0 : Record w p.dim z (r*2^p.scale) p.cap) :=
    w0.prod g
  have x1 := aux u
  have x2 := aux v
  have align : p.dim.sum ⟨i-p.x,j-p.y,k-p.z⟩ = ⟨i,j,k⟩ :=
    Tri.sum_diff (d:=p.dim) (e:=⟨i,j,k⟩) ⟨hi,hj,hk⟩
  rw [align,mul_assoc a,← pow_add,Nat.add_sub_of_le hs] at x1
  rw [align,mul_assoc b,← pow_add,Nat.add_sub_of_le hs] at x2
  simp only [Covers,Format.bump,Nat.pow_eq,Tile.dim]
  exact ⟨a,b,x1,x2,h1,h2⟩

end Covers

end Token
end

noncomputable section
namespace Token

namespace Covers
variable {f : Format} {w : Point f} {p q : Tile} {x y : ℝ}

theorem matched (h : Covers w p x) (g : Covers w q y) {i j k s : ℕ}
    (u : p.dim = ⟨i,j,k⟩) (v : q.dim = ⟨i,j,k⟩) (m : p.scale = s) (n : q.scale = s) :
    Covers w ⟨i,j,k,s,p.upper+q.upper,p.width+q.width,p.cap+q.cap⟩ (x+y) := by
  obtain ⟨a,b,t,r,l,l'⟩ := h
  obtain ⟨c,d,o,z,e,e'⟩ := g
  rw [u,m] at t r
  rw [v,n] at o z
  refine ⟨a+c,b+d,?_,?_,add_le_add l e,by linarith only [l',e']⟩
  · rw [add_mul]; exact t.sum o
  · rw [add_mul]; exact r.sum z

theorem plus (h : Covers w p x) (g : Covers w q y) :
    Covers w (f.add p q) (x+y) := by
  exact matched (h.bump (le_max_left p.x q.x) (le_max_left p.y q.y)
    (le_max_left p.z q.z) (le_max_left p.scale q.scale))
    (g.bump (le_max_right p.x q.x) (le_max_right p.y q.y)
      (le_max_right p.z q.z) (le_max_right p.scale q.scale))
    rfl rfl rfl rfl

theorem num (w : Point f) (n : ℕ) : Covers w (const n) n := by
  have a := Record.number w n
  have b := (Record.number w 0).raise (Nat.zero_le n)
  refine ⟨n,0,?_,?_,le_rfl,by simp⟩
  · simpa only [const,Tile.dim,pow_zero,mul_one,Tri.null] using a
  · simpa only [const,Tile.dim,zero_mul,Nat.cast_zero,Tri.null] using b
end Covers

end Token
end

noncomputable section
namespace Token

noncomputable def Strip.holds (p : Strip) (l r x : ℝ) : Prop :=
  x*2^p.s ≤ p.a*l + p.b*r ∧ p.a*l + p.b*r ≤ x*2^p.s + (p.c*l + p.d*r)

namespace Covers
variable {f : Format} {w : Point f} {p q : Tile} {x y : ℝ}

theorem scaled {a b : ℝ} (t : Record w p.dim p.upper a p.cap)
    (r : Record w p.dim p.width b p.cap)
    (c : x*2^p.scale ≤ a ∧ a ≤ x*2^p.scale + b) : Covers w p x := by
  have z : 0 < (2:ℝ)^p.scale := by positivity
  refine ⟨a/2^p.scale,b/2^p.scale,?_,?_,(le_div_iff₀ z).mpr c.1,?_⟩
  · rwa [div_mul_cancel₀ _ z.ne']
  · rwa [div_mul_cancel₀ _ z.ne']
  · rw [div_le_iff₀ z,add_mul,div_mul_cancel₀ _ z.ne']
    exact c.2

theorem dyadic {a b s : ℕ} (w : Point f)
    (h : x*2^s ≤ a ∧ (a:ℝ) ≤ x*2^s+b) : Covers w (dyad a b s) x :=
  scaled ((Record.number w a).raise (Nat.le_add_right a b))
    ((Record.number w b).raise (Nat.le_add_left b a)) h

theorem xdata {a : Strip} (h : a.holds w.home w.x x) : Covers w (xstrip f a) x :=
  scaled ((Record.ax_line w a.a a.b).raise (by omega : a.a+a.b ≤ a.a+a.b+a.c+a.d))
    ((Record.ax_line w a.c a.d).raise (by omega : a.c+a.d ≤ a.a+a.b+a.c+a.d)) h

theorem ydata {a : Strip} (h : a.holds (1-w.y) w.y x) : Covers w (ystrip f a) x :=
  scaled ((Record.ay_line w a.a a.b).raise (by omega : a.a+a.b ≤ a.a+a.b+a.c+a.d))
    ((Record.ay_line w a.c a.d).raise (by omega : a.c+a.d ≤ a.a+a.b+a.c+a.d)) h

theorem zdata {a : Strip} (h : a.holds (1-w.z) w.z x) : Covers w (zstrip f a) x :=
  scaled ((Record.az_line w a.a a.b).raise (by omega : a.a+a.b ≤ a.a+a.b+a.c+a.d))
    ((Record.az_line w a.c a.d).raise (by omega : a.c+a.d ≤ a.a+a.b+a.c+a.d)) h
end Covers

end Token
end

noncomputable section
namespace Token

structure Safe {f : Format} (w : Point f) (p : Tile) (x : ℝ) : Prop where
  bound : Covers w p x
  positive : 0 ≤ x

namespace Safe
variable {f : Format} {w : Point f} {p q : Tile} {x y : ℝ}

theorem num (w : Point f) (n : ℕ) : Safe w (const n) n := ⟨Covers.num w n, Nat.cast_nonneg _⟩
theorem add (a : Safe w p x) (b : Safe w q y) : Safe w (f.add p q) (x+y) :=
  ⟨a.bound.plus b.bound,add_nonneg a.positive b.positive⟩

theorem times (a : Safe w p x) (b : Safe w q y) : Safe w (mul p q) (x*y) :=
  ⟨a.bound.times b.bound a.positive b.positive, mul_nonneg a.positive b.positive⟩

theorem minus (a : Safe w p x) (b : Safe w q y) :
    Covers w (f.add p (negate q)) (x-y) := by
  rw [sub_eq_add_neg]; exact a.bound.plus b.bound.neg

theorem checked (a : Covers w p x) (b : 0 < f.bits) (t : test f p = true) : Safe w p x :=
  ⟨a, a.nonneg b t⟩

theorem five (w : Point f) : Safe w (const 5) 5 := by exact_mod_cast num w 5
theorem two (w : Point f) : Safe w (const 2) 2 := by exact_mod_cast num w 2
theorem four (w : Point f) : Safe w (const 4) 4 := by exact_mod_cast num w 4
theorem half (w : Point f) : Safe w (dyad 1 0 1) (1/2) :=
  ⟨Covers.dyadic w (by norm_num),by norm_num⟩

theorem ramp (a : Safe w p x) (b : 0 ≤ if f.finite then 5-x else (0:ℝ)) :
    Safe w (if f.finite then f.add (const 5) (negate p) else const 0)
      (if f.finite then 5-x else 0) := by
  refine ⟨?_,b⟩
  split
  · exact (five w).minus a
  · simpa using Covers.num w 0

theorem weight (a : Safe w p x) :
    Safe w (if f.finite then mul (mul (const 16) p) p else const 1)
      (if f.finite then 16*x*x else 1) := by
  split
  · have c : Safe w (const 16) 16 := by exact_mod_cast num w 16
    exact (c.times a).times a
  · simpa using num w 1
end Safe

end Token
end

noncomputable section
namespace Token

structure Row where
  p : ℝ
  e : ℝ
  dp : ℝ
  de : ℝ
  T : ℝ
  D : ℝ
  B : ℝ
  j : ℝ
  k : ℝ
  H : ℝ
  J : ℝ
  JB : ℝ
  E : ℝ
  y : ℝ
  N : ℝ
  F : ℝ
  G : ℝ
  FW : ℝ
  KD : ℝ
  MB : ℝ
  L : ℝ
  h : ℝ

structure CoversL (u : Left) (t : ℝ) (a : Row) : Prop where
  p : u.p.holds (1-t) t a.p
  e : u.e.holds (1-t) t a.e
  dp : u.dp.holds (1-t) t a.dp
  de : u.de.holds (1-t) t a.de
  T : u.T.holds (1-t) t a.T
  D : u.D.holds (1-t) t a.D
  B : u.B.holds (1-t) t a.B
  j : u.j.holds (1-t) t a.j
  k : u.k.holds (1-t) t a.k
  H : u.H.holds (1-t) t a.H
  J : u.J.holds (1-t) t a.J
  JB : u.JB.holds (1-t) t a.JB

structure CoversR (v : Right) (t : ℝ) (a : Row) : Prop where
  E : v.E.holds (1-t) t a.E
  y : v.y.holds (1-t) t a.y
  N : v.N.holds (1-t) t a.N
  F : v.F.holds (1-t) t a.F
  G : v.G.holds (1-t) t a.G
  FW : v.FW.holds (1-t) t a.FW
  KD : v.KD.holds (1-t) t a.KD
  MB : v.MB.holds (1-t) t a.MB

noncomputable def Row.eye (a : Row) : ℝ :=
  let r := a.L + a.k
  let Y := r+a.N
  a.h*a.N*a.E*(Y*Y) + r*(1/2)*r*Y + r*a.KD*Y - r*a.MB

structure Row.Valid (a : Row) (fin : Bool) : Prop where
  p : 0 ≤ a.p
  e : 0 ≤ a.e
  dp : 0 ≤ a.dp
  de : 0 ≤ a.de
  T : 0 ≤ a.T
  D : 0 ≤ a.D
  B : 0 ≤ a.B
  j : 0 ≤ a.j
  k : 0 ≤ a.k
  H : 0 ≤ a.H
  J : 0 ≤ a.J
  JB : 0 ≤ a.JB
  E : 0 ≤ a.E
  y : 0 ≤ a.y
  N : 0 ≤ a.N
  F : 0 ≤ a.F
  G : 0 ≤ a.G
  FW : 0 ≤ a.FW
  KD : 0 ≤ a.KD
  MB : 0 ≤ a.MB
  L : 0 ≤ a.L
  h : 0 ≤ a.h
  hs : a.h*2^20 ≤ (726818:ℕ) ∧ ((726818:ℕ):ℝ) ≤ a.h*2^20+(1:ℕ)
  q : 0 ≤ a.L-a.j
  ramp : 0 ≤ if fin then 5-a.L else (0:ℝ)
  eye : 0 ≤ a.eye

noncomputable def Row.conclusion (o : Row) (fin : Bool) (scale : ℝ) : Prop :=
  let q := o.L - o.j
  let r := o.L + o.k
  let X := q + o.N
  let Y := r + o.N
  let Z := o.L + o.N
  let U := o.L + o.B
  let R := if fin then 5-o.L else 0
  let M := if fin then 16*o.L*o.L else 1
  let den := U*o.T*M
  let c := 2*o.JB*M
  let a := c+2*R*r*U
  let b := c+2*R*q*U
  let A := den+o.de*a
  let Bn := den-o.dp*b
  let RH := R*o.H
  let P := RH*o.y*U*X*Y*Z +
    scale*o.F*o.N*(RH*(r+X)*U*Z+(o.L*o.D+o.h*o.B)*M*Z+o.J*U*M)
  let hn := o.h*o.N
  let gx := hn*X+q*(o.G*X+o.FW)
  let gy := hn*Y+r*(o.G*Y+o.FW)
  let X2 := X*X
  let Y2 := Y*Y
  let g := 2*o.T*den
  let delta := g*((hn+o.FW)*X*Y)-g*(o.G*o.N*X*Y+o.FW*o.N*(X+Y))
  let d := delta+o.e*a*gx*Y2+o.p*b*gy*X2
  let Q := o.e*A*gx*o.E*Y2*Y + o.p*Bn*o.eye*X2
  let S := 4*o.T*X*P*Q-o.H*scale*Z*(d*d)
  0 ≤ Bn ∧ 0 ≤ d ∧ 0 ≤ Q ∧ 0 ≤ S

end Token
end

noncomputable section
namespace Token

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sound {f : Format} (w : Point f) {l : Strip} {u : Left} {v : Right}
    (ht : 0 < f.bits) {o : Row} (t : o.Valid f.finite)
    (sl : l.holds w.home w.x o.L)
    (lft : CoversL u w.y o) (rgt : CoversR v w.z o) (ok : score f l u v = true) :
    o.conclusion f.finite (if f.reduced then 1/2 else o.E) := by
  simp only [score,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨okB,okD⟩,_okQ⟩,okS⟩ := ok
  have p : Safe w (ystrip f u.p) o.p := ⟨Covers.ydata lft.p,t.p⟩
  have e : Safe w (ystrip f u.e) o.e := ⟨Covers.ydata lft.e,t.e⟩
  have dp : Safe w (ystrip f u.dp) o.dp := ⟨Covers.ydata lft.dp,t.dp⟩
  have de : Safe w (ystrip f u.de) o.de := ⟨Covers.ydata lft.de,t.de⟩
  have T : Safe w (ystrip f u.T) o.T := ⟨Covers.ydata lft.T,t.T⟩
  have D : Safe w (ystrip f u.D) o.D := ⟨Covers.ydata lft.D,t.D⟩
  have B : Safe w (ystrip f u.B) o.B := ⟨Covers.ydata lft.B,t.B⟩
  have j : Safe w (ystrip f u.j) o.j := ⟨Covers.ydata lft.j,t.j⟩
  have k : Safe w (ystrip f u.k) o.k := ⟨Covers.ydata lft.k,t.k⟩
  have H : Safe w (ystrip f u.H) o.H := ⟨Covers.ydata lft.H,t.H⟩
  have J : Safe w (ystrip f u.J) o.J := ⟨Covers.ydata lft.J,t.J⟩
  have JB : Safe w (ystrip f u.JB) o.JB := ⟨Covers.ydata lft.JB,t.JB⟩
  have E : Safe w (zstrip f v.E) o.E := ⟨Covers.zdata rgt.E,t.E⟩
  have y : Safe w (zstrip f v.y) o.y := ⟨Covers.zdata rgt.y,t.y⟩
  have N : Safe w (zstrip f v.N) o.N := ⟨Covers.zdata rgt.N,t.N⟩
  have F : Safe w (zstrip f v.F) o.F := ⟨Covers.zdata rgt.F,t.F⟩
  have G : Safe w (zstrip f v.G) o.G := ⟨Covers.zdata rgt.G,t.G⟩
  have FW : Safe w (zstrip f v.FW) o.FW := ⟨Covers.zdata rgt.FW,t.FW⟩
  have KD : Safe w (zstrip f v.KD) o.KD := ⟨Covers.zdata rgt.KD,t.KD⟩
  have MB : Safe w (zstrip f v.MB) o.MB := ⟨Covers.zdata rgt.MB,t.MB⟩
  have L : Safe w (xstrip f l) o.L := ⟨Covers.xdata sl,t.L⟩
  have h : Safe w (dyad 726818 1 20) o.h := ⟨Covers.dyadic w t.hs,t.h⟩
  have two := Safe.two w
  have q := Safe.mk (L.minus j) t.q
  have r := L.add k
  have X := q.add N
  have Y := r.add N
  have Z := L.add N
  have U := L.add B
  have R := L.ramp t.ramp
  have M := L.weight
  have den := (U.times T).times M
  have c := (two.times JB).times M
  have a := c.add (((two.times R).times r).times U)
  have b := c.add (((two.times R).times q).times U)
  have A := den.add (de.times a)
  have Bn := Safe.checked (den.minus (dp.times b)) ht okB
  have RH := R.times H
  have mult : Safe w (if f.reduced then dyad 1 0 1 else zstrip f v.E)
      (if f.reduced then 1/2 else o.E) := by
    split
    · exact Safe.half w
    · exact E
  have P := (((((RH.times y).times U).times X).times Y).times Z).add
    (((mult.times F).times N).times (((((RH.times (r.add X)).times U).times Z).add
      ((((L.times D).add (h.times B)).times M).times Z)).add ((J.times U).times M)))
  have hn := h.times N
  have gx := (hn.times X).add (q.times ((G.times X).add FW))
  have gy := (hn.times Y).add (r.times ((G.times Y).add FW))
  have X2 := X.times X
  have Y2 := Y.times Y
  have ey := Safe.mk (((((hn.times E).times Y2).add
    (((r.times (Safe.half w)).times r).times Y)).add
    ((r.times KD).times Y)).minus (r.times MB)) t.eye
  have g := (two.times T).times den
  have delta := (g.times (((hn.add FW).times X).times Y)).minus
    (g.times ((((G.times N).times X).times Y).add ((FW.times N).times (X.add Y))))
  have d := Safe.checked ((delta.plus ((((e.times a).times gx).times Y2).bound)).plus
    ((((p.times b).times gy).times X2).bound)) ht okD
  have Q := (((((e.times A).times gx).times E).times Y2).times Y).add
    (((p.times Bn).times ey).times X2)
  have S := (((((Safe.four w).times T).times X).times P).times Q).minus
    (((H.times mult).times Z).times (d.times d))
  exact ⟨Bn.positive,d.positive,Q.positive,S.nonneg ht okS⟩

end Token
end
