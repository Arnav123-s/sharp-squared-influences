-- SPDX-License-Identifier: Apache-2.0
import Proof.Coordinates
import Proof.OneVariable

/-!
The sign conditions on the full open unit interval, including its logarithmic tail.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x z : ℝ}

theorem fast_decay (h : 24 ≤ z) :
    2*Real.exp (-z)*z^2 ≤ 1/1000000 := by
  have p : 0 < z := by linarith only [h]
  have a : z^20 / (Nat.factorial 20:ℝ) ≤ Real.exp z := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg p.le 21)
    exact Finset.single_le_sum
      (f:=fun i : ℕ => z^i / (Nat.factorial i:ℝ)) (fun _ _ => by positivity)
      (show 20 ∈ Finset.range 21 by simp)
  have b : (2000000:ℝ)*(Nat.factorial 20:ℝ) ≤ z^18 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) h 18)
    norm_num [Nat.factorial]
  have c := mul_le_mul_of_nonneg_left b (pow_nonneg p.le 2)
  rw [Real.exp_neg,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by norm_num))
  have n : 0 < (Nat.factorial 20:ℝ) := by positivity
  rw [← mul_div_assoc,le_div_iff₀ n]
  linarith only [c]

structure Far (x : ℝ) : Prop where
  active : x ∈ Ioo (0:ℝ) 1
  long : 24 ≤ k x

namespace Far

variable (b : Far x)
include b

theorem exact_decay : 2*(1-x)*(k x)^2 ≤ 1/1000000 := by
  simpa only [kexp b.active] using fast_decay b.long

theorem near : 1-x ≤ 1/1000000 := by
  refine le_trans ?_ b.exact_decay
  have c := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) b.long 2) (sub_pos.mpr b.active.2).le
  linarith only [c,b.active.2]

theorem big : 99/100 ≤ x := by linarith only [b.near]

theorem large : 12 ≤ V x := by
  rw [V,le_div_iff₀ b.active.1,t]
  linarith only [j_pos b.active.1,b.active.2,b.long]

theorem modest : V x ≤ k x := by
  rw [V,div_le_iff₀ b.active.1,t]
  have c := mul_le_mul_of_nonneg_left b.big (k_pos b.active).le
  linarith only [j_lt b.active,precise_two.2,c,b.long]

theorem small : E x*V x^2 ≤ 1/1000000 := by
  refine le_trans ?_ b.exact_decay
  apply mul_le_mul _ (pow_le_pow_left₀ (Vp b.active).le b.modest _) (sq_nonneg _) _
  · unfold E s
    linarith only [sq_nonneg (1-x)]
  · exact mul_nonneg (by norm_num) (sub_pos.mpr b.active.2).le

theorem middle : E x*V x ≤ 1/1000000 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Ep b.active).le) b.small
  nlinarith only [V1 b.active]

theorem tiny : E x ≤ 1/1000000 :=
  (le_mul_of_one_le_right (Ep b.active).le (V1 b.active)).trans b.middle

theorem ratio : 1/2 ≤ bp x ∧ bp x ≤ 1/2+1/1000000 := by
  have l := sub_pos.mpr b.active.2
  have r := x_right (x:=x) ⟨b.active.1.le,b.active.2⟩
  constructor
  · rw [bp,le_div_iff₀ l,← diff_log b.active,k]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1-(1-x)/2 by linarith only [r])]
  · have u := Real.log_le_sub_one_of_pos (show 0 < 2/(1+x) by positivity)
    rw [Real.log_div (by norm_num) r.ne'] at u
    have g : bp x ≤ 1/(1+x) := by
      rw [bp,div_le_iff₀ l]
      convert u using 1
      field_simp
      ring
    apply g.trans
    rw [div_le_iff₀ r]
    linarith only [b.near]
end Far

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x z : ℝ}

theorem k_mono (hx : x ≤ z) (hz : z < 1) : k x ≤ k z :=
  neg_le_neg (Real.log_le_log (sub_pos.mpr hz) (sub_le_sub_left hx 1))

theorem k_above (h : 3/4 ≤ x) (hx : x < 1) : 11/8 ≤ k x := by
  have e : k (3/4) = 2*logTwo := by
    rw [k,show (1:ℝ)-3/4 = (2^2)⁻¹ by norm_num,Real.log_inv,neg_neg,Real.log_pow]
    norm_num [logTwo]
  linarith only [k_mono h hx,e,precise_two.1]

theorem high_E (h : 3/4 ≤ x) : E x ≤ 1/2 := by
  unfold E s
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

theorem panel_good (h : x ∈ Ioo (0:ℝ) 1) (hk : k x ≤ 24) : Good (datum x) := by
  rcases le_total x (3/4) with b|b
  · apply Layer.row0_1 _ _ (piece_lower h b)
    norm_num [LocalPoly.span,den]
    constructor <;> linarith only [h.1,b]
  · apply Layer.row1_1 _ _ (piece_upper h)
    norm_num [LocalPoly.span,den]
    constructor <;> linarith only [k_above b h.2,hk]

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Asym
noncomputable def ss (x : ℝ) := (1 - (E x))
noncomputable def ww (x : ℝ) := (1 - ((E x * V x)))
noncomputable def uu (x : ℝ) := ((ww x) / (ss x))
noncomputable def rr (x : ℝ) := (1 - ((E x) * (uu x)))
noncomputable def rh (x : ℝ) := (((((1 + (x)) * (logTwo)) - (bp x)) - ((((x) * (2 + (x))) * (((E x * V x)) / (1 + (x)))) * ((1:ℝ)/2))) / ((ss x) * (1 + (x))))
noncomputable def ff (x : ℝ) := (((1:ℝ)/2) - (((1 / V x)) * (rh x)))
noncomputable def yy (x : ℝ) := ((logTwo) - (((E x * V x)) * (ff x)))
noncomputable def nn (x : ℝ) := (3 + (((699:ℝ)/512) * ((1 / V x))))
noncomputable def aa (x : ℝ) := (((logTwo) * ((1 / V x))) + ((ss x) * (ff x)))
noncomputable def cc (x : ℝ) := ((ss x) + ((E x) * (aa x)))
noncomputable def zz (x : ℝ) := (((bp x) * ((2 * (x)) + ((((1 / V x)) * (1 - (x))) * (bp x)))) / (1 + (x)))
noncomputable def dd (x : ℝ) := ((((E x * V x)) * (1 - (aa x))) + ((yy x) * (cc x)))
noncomputable def kd (x : ℝ) := ((((699:ℝ)/512) * ((1:ℝ)/2)) + (3 * (((((2 * (logTwo)) * (ww x)) + ((E x * V x ^ 2))) - ((((E x * V x)) * (1 + (ww x))) * ((1:ℝ)/2))) - ((rh x) * ((ss x) - ((E x) * (ww x)))))))
noncomputable def dt (x : ℝ) := (((((699:ℝ)/512) + ((((9:ℝ)/2) * (((2 * (logTwo)) * (E x)) - 1)) * (uu x))) + (9 * (((2 * (logTwo)) * (rr x)) + (((E x * V x)) * (uu x))))) - (3 * (((((E x * V x)) * ((3:ℝ)/2)) * (1 + (rr x))) + ((rh x) * ((4 * (ss x)) + ((E x) * (1 - (3 * (rr x)))))))))
noncomputable def gm (x : ℝ) := (((nn x) * (dt x)) - (((27 * (ss x)) * (uu x)) * (((((2 * (logTwo)) * ((1 / V x))) - 1) * (uu x)) + ((2 * (ff x)) * (rr x)))))
noncomputable def p0 (x : ℝ) := (((nn x) * (logTwo)) * (zz x))
noncomputable def p1 (x : ℝ) := ((((yy x) * (zz x)) * ((1 / V x))) + ((nn x) * ((((aa x) * (yy x)) - (((E x * V x)) * (1 - (aa x)))) - ((2 * (rh x)) * (cc x)))))
noncomputable def p2 (x : ℝ) := ((((ff x) * (nn x)) - 1) + (((aa x) * (yy x)) * ((1 / V x))))
noncomputable def q1 (x : ℝ) := (((((logTwo) * (nn x)) * (1 - ((yy x) * ((1 / V x))))) - (((logTwo) * (dd x)) * ((1 / V x)))) + (((E x) * (ff x)) * (zz x)))
noncomputable def q2 (x : ℝ) := ((((logTwo) * (1 - ((yy x) * ((1 / V x))))) * ((1 / V x))) + ((2 * (ff x)) * (cc x)))
noncomputable def a1 (x : ℝ) := (((2 * (logTwo)) * ((p1 x) + ((p0 x) * ((1:ℝ)/2)))) + (q1 x))
noncomputable def a2 (x : ℝ) := (((2 * (logTwo)) * (((p2 x) + ((p1 x) * ((1:ℝ)/2))) + ((p0 x) * ((1:ℝ)/6)))) + (q2 x))
noncomputable def a3 (x : ℝ) := (((2 * (logTwo)) * ((((p2 x) * ((1:ℝ)/2)) + ((p1 x) * ((1:ℝ)/6))) + ((p0 x) * ((1:ℝ)/24)))) + ((ff x) * ((1 / V x))))
noncomputable def sw (x : ℝ) := (((3 * ((1 / V x))) + 2) * ((1:ℝ)/5))
noncomputable def c01 (x : ℝ) := (kd x)
noncomputable def c02 (x : ℝ) := ((ff x) - ((1:ℝ)/6))
noncomputable def c03 (x : ℝ) := (rh x)
noncomputable def c04 (x : ℝ) := (uu x)
noncomputable def c05 (x : ℝ) := (dt x)
noncomputable def c06 (x : ℝ) := (gm x)
noncomputable def c07 (x : ℝ) := ((a1 x) - ((sw x) * ((159:ℝ)/1000)))
noncomputable def c08 (x : ℝ) := ((a2 x) - ((sw x) * ((212:ℝ)/1000)))
noncomputable def c09 (x : ℝ) := ((a3 x) - ((sw x) * ((75:ℝ)/1000)))
noncomputable def c10 (x : ℝ) := ((p2 x) - ((sw x) * ((1896:ℝ)/10000)))
noncomputable def c11 (x : ℝ) := (((p2 x) - ((p0 x) * ((1:ℝ)/30))) - ((sw x) * ((1411:ℝ)/10000)))
noncomputable def c12 (x : ℝ) := (((((p0 x) * ((1:ℝ)/5)) + (p1 x)) + (4 * (p2 x))) + ((sw x) * ((394:ℝ)/1000)))

namespace Box
noncomputable def xx : LocalPoly.T := ⟨den,0,0,2305843009213693952,true⟩
noncomputable def ee : LocalPoly.T := ⟨0,0,0,2305843009213693952,true⟩
noncomputable def qq := ee
noncomputable def tt := ee
noncomputable def pp : LocalPoly.T := ⟨604462909807314587353088,0,0,2305843009213693952,true⟩
noncomputable def hh := LocalPoly.hh
noncomputable def ll : LocalPoly.T := ⟨56668397794435742564352,56668397794435742564352,0,0,true⟩
noncomputable def ss := (LocalPoly.T.minus (LocalPoly.T.exactZ 1) ee)
noncomputable def ww := (LocalPoly.T.minus (LocalPoly.T.exactZ 1) qq)
noncomputable def uu := (LocalPoly.T.over ww ss)
noncomputable def rr := (LocalPoly.T.minus (LocalPoly.T.exactZ 1) (LocalPoly.T.times ee uu))
noncomputable def rh := (LocalPoly.T.over (LocalPoly.T.minus (LocalPoly.T.minus (LocalPoly.T.times (LocalPoly.T.plus (LocalPoly.T.exactZ 1) xx) hh) pp) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.times xx (LocalPoly.T.plus (LocalPoly.T.exactZ 2) xx)) (LocalPoly.T.over qq (LocalPoly.T.plus (LocalPoly.T.exactZ 1) xx))) (LocalPoly.T.binary 604462909807314587353088))) (LocalPoly.T.times ss (LocalPoly.T.plus (LocalPoly.T.exactZ 1) xx)))
noncomputable def ff := (LocalPoly.T.minus (LocalPoly.T.binary 604462909807314587353088) (LocalPoly.T.times ll rh))
noncomputable def yy := (LocalPoly.T.minus hh (LocalPoly.T.times qq ff))
noncomputable def nn := (LocalPoly.T.plus (LocalPoly.T.exactZ 3) (LocalPoly.T.times (LocalPoly.T.binary 1650467085762941002186752) ll))
noncomputable def aa := (LocalPoly.T.plus (LocalPoly.T.times hh ll) (LocalPoly.T.times ss ff))
noncomputable def cc := (LocalPoly.T.plus ss (LocalPoly.T.times ee aa))
noncomputable def zz := (LocalPoly.T.over (LocalPoly.T.times pp (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.exactZ 2) xx) (LocalPoly.T.times (LocalPoly.T.times ll (LocalPoly.T.minus (LocalPoly.T.exactZ 1) xx)) pp))) (LocalPoly.T.plus (LocalPoly.T.exactZ 1) xx))
noncomputable def dd := (LocalPoly.T.plus (LocalPoly.T.times qq (LocalPoly.T.minus (LocalPoly.T.exactZ 1) aa)) (LocalPoly.T.times yy cc))
noncomputable def kd := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.binary 1650467085762941002186752) (LocalPoly.T.binary 604462909807314587353088)) (LocalPoly.T.times (LocalPoly.T.exactZ 3) (LocalPoly.T.minus (LocalPoly.T.minus (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) ww) tt) (LocalPoly.T.times (LocalPoly.T.times qq (LocalPoly.T.plus (LocalPoly.T.exactZ 1) ww)) (LocalPoly.T.binary 604462909807314587353088))) (LocalPoly.T.times rh (LocalPoly.T.minus ss (LocalPoly.T.times ee ww))))))
noncomputable def dt := (LocalPoly.T.minus (LocalPoly.T.plus (LocalPoly.T.plus (LocalPoly.T.binary 1650467085762941002186752) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.binary 5440166188265831286177792) (LocalPoly.T.minus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) ee) (LocalPoly.T.exactZ 1))) uu)) (LocalPoly.T.times (LocalPoly.T.exactZ 9) (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) rr) (LocalPoly.T.times qq uu)))) (LocalPoly.T.times (LocalPoly.T.exactZ 3) (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times qq (LocalPoly.T.binary 1813388729421943762059264)) (LocalPoly.T.plus (LocalPoly.T.exactZ 1) rr)) (LocalPoly.T.times rh (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.exactZ 4) ss) (LocalPoly.T.times ee (LocalPoly.T.minus (LocalPoly.T.exactZ 1) (LocalPoly.T.times (LocalPoly.T.exactZ 3) rr))))))))
noncomputable def gm := (LocalPoly.T.minus (LocalPoly.T.times nn dt) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 27) ss) uu) (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.minus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) ll) (LocalPoly.T.exactZ 1)) uu) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) ff) rr))))
noncomputable def p0 := (LocalPoly.T.times (LocalPoly.T.times nn hh) zz)
noncomputable def p1 := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times yy zz) ll) (LocalPoly.T.times nn (LocalPoly.T.minus (LocalPoly.T.minus (LocalPoly.T.times aa yy) (LocalPoly.T.times qq (LocalPoly.T.minus (LocalPoly.T.exactZ 1) aa))) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) rh) cc))))
noncomputable def p2 := (LocalPoly.T.plus (LocalPoly.T.minus (LocalPoly.T.times ff nn) (LocalPoly.T.exactZ 1)) (LocalPoly.T.times (LocalPoly.T.times aa yy) ll))
noncomputable def q1 := (LocalPoly.T.plus (LocalPoly.T.minus (LocalPoly.T.times (LocalPoly.T.times hh nn) (LocalPoly.T.minus (LocalPoly.T.exactZ 1) (LocalPoly.T.times yy ll))) (LocalPoly.T.times (LocalPoly.T.times hh dd) ll)) (LocalPoly.T.times (LocalPoly.T.times ee ff) zz))
noncomputable def q2 := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times hh (LocalPoly.T.minus (LocalPoly.T.exactZ 1) (LocalPoly.T.times yy ll))) ll) (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) ff) cc))
noncomputable def a1 := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) (LocalPoly.T.plus p1 (LocalPoly.T.times p0 (LocalPoly.T.binary 604462909807314587353088)))) q1)
noncomputable def a2 := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) (LocalPoly.T.plus (LocalPoly.T.plus p2 (LocalPoly.T.times p1 (LocalPoly.T.binary 604462909807314587353088))) (LocalPoly.T.times p0 (LocalPoly.T.fraction 1 6)))) q2)
noncomputable def a3 := (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.times (LocalPoly.T.exactZ 2) hh) (LocalPoly.T.plus (LocalPoly.T.plus (LocalPoly.T.times p2 (LocalPoly.T.binary 604462909807314587353088)) (LocalPoly.T.times p1 (LocalPoly.T.fraction 1 6))) (LocalPoly.T.times p0 (LocalPoly.T.fraction 1 24)))) (LocalPoly.T.times ff ll))
noncomputable def sw := (LocalPoly.T.times (LocalPoly.T.plus (LocalPoly.T.times (LocalPoly.T.exactZ 3) ll) (LocalPoly.T.exactZ 2)) (LocalPoly.T.fraction 1 5))
noncomputable def c01 := kd
noncomputable def c02 := (LocalPoly.T.minus ff (LocalPoly.T.fraction 1 6))
noncomputable def c03 := rh
noncomputable def c04 := uu
noncomputable def c05 := dt
noncomputable def c06 := gm
noncomputable def c07 := (LocalPoly.T.minus a1 (LocalPoly.T.times sw (LocalPoly.T.fraction 159 1000)))
noncomputable def c08 := (LocalPoly.T.minus a2 (LocalPoly.T.times sw (LocalPoly.T.fraction 212 1000)))
noncomputable def c09 := (LocalPoly.T.minus a3 (LocalPoly.T.times sw (LocalPoly.T.fraction 75 1000)))
noncomputable def c10 := (LocalPoly.T.minus p2 (LocalPoly.T.times sw (LocalPoly.T.fraction 1896 10000)))
noncomputable def c11 := (LocalPoly.T.minus (LocalPoly.T.minus p2 (LocalPoly.T.times p0 (LocalPoly.T.fraction 1 30))) (LocalPoly.T.times sw (LocalPoly.T.fraction 1411 10000)))
noncomputable def c12 := (LocalPoly.T.plus (LocalPoly.T.plus (LocalPoly.T.plus (LocalPoly.T.times p0 (LocalPoly.T.fraction 1 5)) p1) (LocalPoly.T.times (LocalPoly.T.exactZ 4) p2)) (LocalPoly.T.times sw (LocalPoly.T.fraction 394 1000)))
end Box

structure Passed (x : ℝ) : Prop where
  c01 : 0 ≤ c01 x
  c02 : 0 ≤ c02 x
  c03 : 0 ≤ c03 x
  c04 : 0 ≤ c04 x
  c05 : 0 ≤ c05 x
  c06 : 0 ≤ c06 x
  c07 : 0 ≤ c07 x
  c08 : 0 ≤ c08 x
  c09 : 0 ≤ c09 x
  c10 : 0 ≤ c10 x
  c11 : 0 ≤ c11 x
  c12 : 0 ≤ c12 x

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
theorem ok_c01 : (Box.c01).passes = true := by decide +kernel
theorem ok_c02 : (Box.c02).passes = true := by decide +kernel
theorem ok_c03 : (Box.c03).passes = true := by decide +kernel
theorem ok_c04 : (Box.c04).passes = true := by decide +kernel
theorem ok_c05 : (Box.c05).passes = true := by decide +kernel
theorem ok_c06 : (Box.c06).passes = true := by decide +kernel
theorem ok_c07 : (Box.c07).passes = true := by decide +kernel
theorem ok_c08 : (Box.c08).passes = true := by decide +kernel
theorem ok_c09 : (Box.c09).passes = true := by decide +kernel
theorem ok_c10 : (Box.c10).passes = true := by decide +kernel
theorem ok_c11 : (Box.c11).passes = true := by decide +kernel
theorem ok_c12 : (Box.c12).passes = true := by decide +kernel
end Asym

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Asym
variable {x : ℝ}
set_option maxHeartbeats 2500000 in
theorem inputs (h : Far x) : Passed x := by
  have a := h.active
  let z := (1/V x)*(64/3)-1
  have v := Vp a
  have g := Ep a
  have upper : 1/V x ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) h.large
  have ht : |z| ≤ 1 := by
    rw [abs_le]
    unfold z
    constructor <;> linarith only [upper,one_div_pos.mpr v]
  have jll : Fits z Box.ll (1/V x) := by
    intro _
    norm_num [Box.ll,LocalPoly.T.eval,LocalPoly.poly,den,z]
    ring_nf
  have jhh : Fits z Box.hh logTwo := hh_fit z
  have jxx : Fits z Box.xx x := by
    intro _
    norm_num [Box.xx,LocalPoly.T.eval,LocalPoly.poly,den,abs_le]
    constructor <;> linarith only [h.near,a.2]
  have jee : Fits z Box.ee (E x) := by
    intro _
    norm_num [Box.ee,LocalPoly.T.eval,LocalPoly.poly,den,abs_le]
    constructor <;> linarith only [g,h.tiny]
  have jqq : Fits z Box.qq (E x * V x) := by
    intro _
    norm_num [Box.qq,Box.ee,LocalPoly.T.eval,LocalPoly.poly,den,abs_le]
    constructor <;> linarith only [mul_pos g v,h.middle]
  have jtt : Fits z Box.tt (E x * V x^2) := by
    intro _
    norm_num [Box.tt,Box.ee,LocalPoly.T.eval,LocalPoly.poly,den,abs_le]
    constructor <;> linarith only [mul_pos g (pow_pos v 2),h.small]
  have jpp : Fits z Box.pp (bp x) := by
    intro _
    norm_num [Box.pp,LocalPoly.T.eval,LocalPoly.poly,den,abs_le]
    constructor <;> linarith only [h.ratio.1,h.ratio.2]
  have jss : Fits z Box.ss (ss x) :=
    (Fits.sub (i1 z) jee)
  have jww : Fits z Box.ww (ww x) :=
    (Fits.sub (i1 z) jqq)
  have juu : Fits z Box.uu (uu x) :=
    (Fits.div ht jww jss)
  have jrr : Fits z Box.rr (rr x) :=
    (Fits.sub (i1 z) (Fits.mul ht jee juu))
  have jrh : Fits z Box.rh (rh x) :=
    (Fits.div ht (Fits.sub (Fits.sub (Fits.mul ht (Fits.add (i1 z) jxx) jhh) jpp) (Fits.mul ht (Fits.mul ht (Fits.mul ht jxx (Fits.add (i2 z) jxx)) (Fits.div ht jqq (Fits.add (i1 z) jxx))) (rq1_2 z))) (Fits.mul ht jss (Fits.add (i1 z) jxx)))
  have jff : Fits z Box.ff (ff x) :=
    (Fits.sub (rq1_2 z) (Fits.mul ht jll jrh))
  have jyy : Fits z Box.yy (yy x) :=
    (Fits.sub jhh (Fits.mul ht jqq jff))
  have jnn : Fits z Box.nn (nn x) :=
    (Fits.add (i3 z) (Fits.mul ht (beta_fit z) jll))
  have jaa : Fits z Box.aa (aa x) :=
    (Fits.add (Fits.mul ht jhh jll) (Fits.mul ht jss jff))
  have jcc : Fits z Box.cc (cc x) :=
    (Fits.add jss (Fits.mul ht jee jaa))
  have jzz : Fits z Box.zz (zz x) :=
    (Fits.div ht (Fits.mul ht jpp (Fits.add (Fits.mul ht (i2 z) jxx) (Fits.mul ht (Fits.mul ht jll (Fits.sub (i1 z) jxx)) jpp))) (Fits.add (i1 z) jxx))
  have jdd : Fits z Box.dd (dd x) :=
    (Fits.add (Fits.mul ht jqq (Fits.sub (i1 z) jaa)) (Fits.mul ht jyy jcc))
  have jkd : Fits z Box.kd (kd x) :=
    (Fits.add (Fits.mul ht (beta_fit z) (rq1_2 z)) (Fits.mul ht (i3 z) (Fits.sub (Fits.sub (Fits.add (Fits.mul ht (Fits.mul ht (i2 z) jhh) jww) jtt) (Fits.mul ht (Fits.mul ht jqq (Fits.add (i1 z) jww)) (rq1_2 z))) (Fits.mul ht jrh (Fits.sub jss (Fits.mul ht jee jww))))))
  have jdt : Fits z Box.dt (dt x) :=
    (Fits.sub (Fits.add (Fits.add (beta_fit z) (Fits.mul ht (Fits.mul ht (rq9_2 z) (Fits.sub (Fits.mul ht (Fits.mul ht (i2 z) jhh) jee) (i1 z))) juu)) (Fits.mul ht (i9 z) (Fits.add (Fits.mul ht (Fits.mul ht (i2 z) jhh) jrr) (Fits.mul ht jqq juu)))) (Fits.mul ht (i3 z) (Fits.add (Fits.mul ht (Fits.mul ht jqq (rq3_2 z)) (Fits.add (i1 z) jrr)) (Fits.mul ht jrh (Fits.add (Fits.mul ht (i4 z) jss) (Fits.mul ht jee (Fits.sub (i1 z) (Fits.mul ht (i3 z) jrr))))))))
  have jgm : Fits z Box.gm (gm x) :=
    (Fits.sub (Fits.mul ht jnn jdt) (Fits.mul ht (Fits.mul ht (Fits.mul ht (i27 z) jss) juu) (Fits.add (Fits.mul ht (Fits.sub (Fits.mul ht (Fits.mul ht (i2 z) jhh) jll) (i1 z)) juu) (Fits.mul ht (Fits.mul ht (i2 z) jff) jrr))))
  have jp0 : Fits z Box.p0 (p0 x) :=
    (Fits.mul ht (Fits.mul ht jnn jhh) jzz)
  have jp1 : Fits z Box.p1 (p1 x) :=
    (Fits.add (Fits.mul ht (Fits.mul ht jyy jzz) jll) (Fits.mul ht jnn (Fits.sub (Fits.sub (Fits.mul ht jaa jyy) (Fits.mul ht jqq (Fits.sub (i1 z) jaa))) (Fits.mul ht (Fits.mul ht (i2 z) jrh) jcc))))
  have jp2 : Fits z Box.p2 (p2 x) :=
    (Fits.add (Fits.sub (Fits.mul ht jff jnn) (i1 z)) (Fits.mul ht (Fits.mul ht jaa jyy) jll))
  have jq1 : Fits z Box.q1 (q1 x) :=
    (Fits.add (Fits.sub (Fits.mul ht (Fits.mul ht jhh jnn) (Fits.sub (i1 z) (Fits.mul ht jyy jll))) (Fits.mul ht (Fits.mul ht jhh jdd) jll)) (Fits.mul ht (Fits.mul ht jee jff) jzz))
  have jq2 : Fits z Box.q2 (q2 x) :=
    (Fits.add (Fits.mul ht (Fits.mul ht jhh (Fits.sub (i1 z) (Fits.mul ht jyy jll))) jll) (Fits.mul ht (Fits.mul ht (i2 z) jff) jcc))
  have ja1 : Fits z Box.a1 (a1 x) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 z) jhh) (Fits.add jp1 (Fits.mul ht jp0 (rq1_2 z)))) jq1)
  have ja2 : Fits z Box.a2 (a2 x) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 z) jhh) (Fits.add (Fits.add jp2 (Fits.mul ht jp1 (rq1_2 z))) (Fits.mul ht jp0 (rq1_6 z)))) jq2)
  have ja3 : Fits z Box.a3 (a3 x) :=
    (Fits.add (Fits.mul ht (Fits.mul ht (i2 z) jhh) (Fits.add (Fits.add (Fits.mul ht jp2 (rq1_2 z)) (Fits.mul ht jp1 (rq1_6 z))) (Fits.mul ht jp0 (rq1_24 z)))) (Fits.mul ht jff jll))
  have jsw : Fits z Box.sw (sw x) :=
    (Fits.mul ht (Fits.add (Fits.mul ht (i3 z) jll) (i2 z)) (rq1_5 z))
  have jc01 : Fits z Box.c01 (c01 x) :=
    jkd
  have jc02 : Fits z Box.c02 (c02 x) :=
    (Fits.sub jff (rq1_6 z))
  have jc03 : Fits z Box.c03 (c03 x) :=
    jrh
  have jc04 : Fits z Box.c04 (c04 x) :=
    juu
  have jc05 : Fits z Box.c05 (c05 x) :=
    jdt
  have jc06 : Fits z Box.c06 (c06 x) :=
    jgm
  have jc07 : Fits z Box.c07 (c07 x) :=
    (Fits.sub ja1 (Fits.mul ht jsw (rq159_1000 z)))
  have jc08 : Fits z Box.c08 (c08 x) :=
    (Fits.sub ja2 (Fits.mul ht jsw (rq212_1000 z)))
  have jc09 : Fits z Box.c09 (c09 x) :=
    (Fits.sub ja3 (Fits.mul ht jsw (rq75_1000 z)))
  have jc10 : Fits z Box.c10 (c10 x) :=
    (Fits.sub jp2 (Fits.mul ht jsw (rq1896_10000 z)))
  have jc11 : Fits z Box.c11 (c11 x) :=
    (Fits.sub (Fits.sub jp2 (Fits.mul ht jp0 (rq1_30 z))) (Fits.mul ht jsw (rq1411_10000 z)))
  have jc12 : Fits z Box.c12 (c12 x) :=
    (Fits.add (Fits.add (Fits.add (Fits.mul ht jp0 (rq1_5 z)) jp1) (Fits.mul ht (i4 z) jp2)) (Fits.mul ht jsw (rq394_1000 z)))
  exact ⟨
    jc01.positive ht ok_c01,
    jc02.positive ht ok_c02,
    jc03.positive ht ok_c03,
    jc04.positive ht ok_c04,
    jc05.positive ht ok_c05,
    jc06.positive ht ok_c06,
    jc07.positive ht ok_c07,
    jc08.positive ht ok_c08,
    jc09.positive ht ok_c09,
    jc10.positive ht ok_c10,
    jc11.positive ht ok_c11,
    jc12.positive ht ok_c12⟩
end Asym

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Asym
variable {x : ℝ}

theorem ss_eq (x : ℝ) : ss x = s x := by unfold ss E;ring
theorem uu_eq (x : ℝ) : uu x = Ux x := by rw [uu,ss_eq]; rfl
theorem rr_eq (x : ℝ) : rr x = R x := by rw [rr,uu_eq]; rfl

theorem rh_eq (h : x ∈ Ioo (0:ℝ) 1) : rh x = V x/2-F x := by
  have hx := h.1
  have p : 0 < 1+x := by positivity
  have m : E x * V x/(1+x) = (1-x)*V x := by
    rw [div_eq_iff p.ne',E,s];ring
  rw [rh,ss_eq,m,Fform h,s]
  field_simp
  ring

theorem ff_eq (h : x ∈ Ioo (0:ℝ) 1) : ff x = F x/V x := by
  rw [ff,rh_eq h]
  have := Vp h
  field_simp
  ring

theorem yy_eq (h : x ∈ Ioo (0:ℝ) 1) : yy x = y x := by
  rw [yy,ff_eq h,mul_assoc,mul_div_cancel₀ _ (Vp h).ne',EF h]
  ring

theorem nn_eq (h : x ∈ Ioo (0:ℝ) 1) : nn x = N x/V x := by
  rw [nn,N]
  have := Vp h
  field_simp
  ring

theorem aa_eq (h : x ∈ Ioo (0:ℝ) 1) : aa x = a0 x/V x := by
  rw [aa,ff_eq h,ss_eq,a0]
  ring

theorem c_eq (h : x ∈ Ioo (0:ℝ) 1) :
    Eval.c (datum x) = s x*V x+E x*a0 x := by
  change logTwo+s x*(V x-y x) = _
  rw [yval h,a0,E]
  ring

theorem cc_eq (h : x ∈ Ioo (0:ℝ) 1) :
    cc x = Eval.c (datum x)/V x := by
  rw [cc,ss_eq,aa_eq h,c_eq h]
  have := Vp h
  field_simp

theorem zz_eq (h : x ∈ Ioo (0:ℝ) 1) : zz x = Z x/V x := by
  have := Vp h
  have l := h.1
  have r : 0 < 1+x := by positivity
  rw [zz,Zform h,mul_assoc (1/V x),blog h]
  have k1 : k x = 2*x*V x-j x := by linarith only [gap x,Vt h]
  rw [k1]
  field_simp
  ring

theorem dd_eq (h : x ∈ Ioo (0:ℝ) 1) :
    dd x = Eval.uu (datum x)/V x := by
  rw [dd,aa_eq h,yy_eq h,cc_eq h]
  change E x*V x*(1-a0 x/V x)+y x*(Eval.c (datum x)/V x) =
    (E x*V x*(V x-a0 x)+y x*Eval.c (datum x))/V x
  have := Vp h
  field_simp

end Asym

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Asym
variable {x : ℝ}

theorem kd_eq (h : x ∈ Ioo (0:ℝ) 1) : kd x = Eval.KD (datum x) := by
  rw [kd,rh_eq h,ss_eq]
  change _ = N x*(1/2)+3*((2*logTwo-V x)*W x+F x*(s x-E x*W x))
  unfold ww W E N
  ring

theorem dt_eq (h : x ∈ Ioo (0:ℝ) 1) : dt x = Eval.delta (datum x) := by
  rw [dt,rh_eq h,ss_eq,uu_eq,rr_eq]
  change _ = N x+9/2*(2*logTwo*E x-1)*Ux x +9*(2*logTwo-V x)*R x +
    3*F x*(4*s x+E x*(1-3*R x))
  unfold N R E
  ring

theorem gm_eq (h : x ∈ Ioo (0:ℝ) 1) :
    gm x = Eval.gamma (datum x)/V x := by
  rw [gm,nn_eq h,dt_eq h,ss_eq,uu_eq,rr_eq,ff_eq h]
  change _ = (N x * Eval.delta (datum x) -
    27*s x*Ux x*((2*logTwo-V x)*Ux x+2*F x*R x))/V x
  have := Vp h
  field_simp

theorem sw_eq (h : x ∈ Ioo (0:ℝ) 1) :
    sw x = Eval.WW (datum x)/V x^2 := by
  rw [sw]
  change _ = V x*(3+2*V x)*(1/5)/V x^2
  have := Vp h
  field_simp
  ring

theorem p0_eq (h : x ∈ Ioo (0:ℝ) 1) : p0 x = Eval.P0 (datum x)/V x^2 := by
  rw [p0,nn_eq h,zz_eq h]
  change _ = N x*logTwo*Z x/V x^2
  ring

set_option maxHeartbeats 800000 in
theorem p1_eq (h : x ∈ Ioo (0:ℝ) 1) : p1 x = Eval.P1 (datum x)/V x^2 := by
  rw [p1,yy_eq h,zz_eq h,nn_eq h,aa_eq h,rh_eq h,cc_eq h]
  change _ = (y x*Z x+N x*(2*F x*Eval.c (datum x)-V x*V x+a0 x*y x))/V x^2
  rw [c_eq h,E]
  have := Vp h
  field_simp
  ring

theorem p2_eq (h : x ∈ Ioo (0:ℝ) 1) : p2 x = Eval.P2 (datum x)/V x^2 := by
  rw [p2,ff_eq h,nn_eq h,aa_eq h,yy_eq h]
  change _ = (F x*N x-V x*V x+a0 x*y x)/V x^2
  have := Vp h
  field_simp
  ring_nf
  exact Or.inl trivial

theorem q1_eq (h : x ∈ Ioo (0:ℝ) 1) : q1 x = Eval.Q1 (datum x)/V x^2 := by
  rw [q1,nn_eq h,yy_eq h,dd_eq h,ff_eq h,zz_eq h]
  change _ = (logTwo*N x*(V x-y x)-logTwo*Eval.uu (datum x)+E x*F x*Z x)/V x^2
  have := Vp h
  field_simp
  ring_nf
  exact Or.inl trivial

theorem q2_eq (h : x ∈ Ioo (0:ℝ) 1) : q2 x = Eval.Q2 (datum x)/V x^2 := by
  rw [q2,yy_eq h,ff_eq h,cc_eq h]
  change _ = (logTwo*(V x-y x)+2*F x*Eval.c (datum x))/V x^2
  have := Vp h
  field_simp
  ring_nf
  exact Or.inl trivial

end Asym

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

namespace Asym
variable {x : ℝ}
theorem a1_eq (h : x ∈ Ioo (0:ℝ) 1) :
    a1 x = Eval.firstA (datum x)/V x^2 := by
  rw [a1,p1_eq h,p0_eq h,q1_eq h,Eval.firstA]
  change _ = (2*logTwo*(Eval.P1 (datum x)+Eval.P0 (datum x)*(1/2))+Eval.Q1 (datum x))/V x^2
  ring

theorem a2_eq (h : x ∈ Ioo (0:ℝ) 1) :
    a2 x = Eval.secondA (datum x)/V x^2 := by
  rw [a2,p2_eq h,p1_eq h,p0_eq h,q2_eq h,Eval.secondA]
  change _ = (2*logTwo*(Eval.P2 (datum x)+Eval.P1 (datum x)*(1/2)+
    Eval.P0 (datum x)*(1/6))+Eval.Q2 (datum x))/V x^2
  ring

theorem a3_eq (h : x ∈ Ioo (0:ℝ) 1) :
    a3 x = Eval.thirdA (datum x)/V x^2 := by
  rw [a3,p2_eq h,p1_eq h,p0_eq h,ff_eq h,Eval.thirdA]
  change _ = (2*logTwo*(Eval.P2 (datum x)*(1/2)+Eval.P1 (datum x)*(1/6)+
    Eval.P0 (datum x)*(1/24))+F x)/V x^2
  ring

theorem finish (b : Far x) : Good (datum x) := by
  have h := b.active
  have g := inputs b
  have v := Vp h
  have aux : ∀ a : ℝ, 0 ≤ a/V x^2 → 0 ≤ a := fun a t =>
    by simpa only [zero_mul] using (le_div_iff₀ (pow_pos v 2)).mp t
  constructor
  · rw [Eval.c01,← kd_eq h]
    exact g.c01
  · change 0 ≤ F x-V x*(1/6)
    have r := mul_nonneg g.c02 v.le
    rw [c02,ff_eq h,sub_mul,div_mul_cancel₀ _ v.ne'] at r
    linarith only [r]
  · change 0 ≤ V x*(1/2)-F x
    have r := g.c03
    rw [c03,rh_eq h] at r
    linarith only [r]
  · change 0 ≤ Ux x
    rw [← uu_eq]
    exact g.c04
  · rw [Eval.c05,← dt_eq h]
    exact g.c05
  · rw [Eval.c06]
    have t := g.c06
    rw [c06,gm_eq h] at t
    simpa only [zero_mul] using (le_div_iff₀ v).mp t
  · apply aux
    rw [Eval.c07]
    apply (show 0 ≤ c07 x from g.c07).trans_eq
    rw [c07,a1_eq h,sw_eq h]
    ring
  · apply aux
    rw [Eval.c08]
    apply (show 0 ≤ c08 x from g.c08).trans_eq
    rw [c08,a2_eq h,sw_eq h]
    ring
  · apply aux
    rw [Eval.c09]
    apply (show 0 ≤ c09 x from g.c09).trans_eq
    rw [c09,a3_eq h,sw_eq h]
    ring
  · apply aux
    rw [Eval.c10]
    apply (show 0 ≤ c10 x from g.c10).trans_eq
    rw [c10,p2_eq h,sw_eq h]
    ring
  · apply aux
    rw [Eval.c11]
    apply (show 0 ≤ c11 x from g.c11).trans_eq
    rw [c11,p2_eq h,p0_eq h,sw_eq h]
    ring
  · apply aux
    rw [Eval.c12]
    apply (show 0 ≤ c12 x from g.c12).trans_eq
    rw [c12,p0_eq h,p1_eq h,p2_eq h,sw_eq h]
    ring

end Asym

theorem universal_good {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) : Good (datum x) :=
  (le_total (k x) 24).elim (panel_good h) fun hx => Asym.finish ⟨h,hx⟩

end Argument.Pole
end
