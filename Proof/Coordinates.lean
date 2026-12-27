-- SPDX-License-Identifier: Apache-2.0
import Proof.Validity
import Proof.Rates

/-!
Passage from logarithms, quotients and exponentials to interval coordinates.
-/

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

theorem unit_cast : (Scale.unit:ℝ) = den := by norm_num [Scale.unit,den]

theorem ceil_nat (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ) ≤ (((a+b-1)/b:ℕ):ℝ)*b := by
  have t := Nat.lt_mul_div_succ (a+b-1) hb
  rw [Nat.mul_succ] at t
  have m : a ≤ (a+b-1)/b*b := by
    rw [mul_comm]
    omega
  exact_mod_cast m

theorem upper_nat (a : ℕ) {b : ℕ} (_hb : 0 < b) :
    (((a/b:ℕ):ℝ)*b : ℝ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a b

theorem coeff_pos (i n : ℕ) : 0 < coeff i n := by
  unfold coeff
  split
  · omega
  · split <;> positivity

noncomputable def widen (i : ℕ) := if i == 2 then 2 else 3

theorem fit_start {kind n : ℕ} {r t : ℝ}
    (l : 0 ≤ r) (h : r ≤ (widen kind:ℝ)/(coeff kind n:ℝ)) :
    Fits t (start kind n) r := by
  let k := 2*coeff kind n
  let c := widen kind
  let z := (c*Scale.unit+k-1)/k
  have p : 0 < k := Nat.mul_pos (by decide) (coeff_pos _ _)
  have q := ceil_nat (c*Scale.unit) p
  have g : (0:ℝ) < coeff kind n := by exact_mod_cast coeff_pos kind n
  have s : (c:ℝ)*den ≤ (z:ℝ)*(2*(coeff kind n:ℝ)) := by
    rw [Nat.cast_mul,unit_cast] at q
    simpa only [z,k,Nat.cast_mul,Nat.cast_ofNat] using q
  have u := (le_div_iff₀ g).mp h
  have v : (den:ℝ)*r ≤ 2*(z:ℝ) := by
    apply le_of_mul_le_mul_right _ g
    change r*(coeff kind n:ℝ) ≤ c at u
    linarith only [s,mul_le_mul_of_nonneg_right u den_pos.le]
  intro _
  change |(den:ℝ)*r-poly (z:ℤ) 0 0 t| ≤ ((z:ℤ):ℝ)
  simp only [poly,Int.cast_zero,zero_mul,add_zero,Int.cast_natCast]
  rw [abs_le]
  constructor <;> linarith only [v,mul_nonneg den_pos.le l]

noncomputable def prefixSum (kind : ℕ) (x : ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun n prev => prev + x^n/(coeff kind n:ℝ))

theorem prefixSum_z (k : ℕ) (x : ℝ) : prefixSum k x 0 = 0 := rfl
theorem prefixSum_s (k : ℕ) (x : ℝ) (n : ℕ) :
    prefixSum k x (n+1) = prefixSum k x n + x^n/(coeff k n:ℝ) := rfl

theorem ladder_spec {kind n : ℕ} {r x t : ℝ} {s : LocalPoly.T} (h : Fits t s x)
    (ts : |t| ≤ 1) (l : 0 ≤ r) (b : r ≤ (widen kind:ℝ)/(coeff kind n:ℝ))
    (i : ℕ) (e : i ≤ n) :
    ∃ z : ℝ, Fits t (ladder kind n s i) z ∧
      prefixSum kind x (n-i)+x^(n-i)*z = prefixSum kind x n+x^n*r := by
  induction i with
  | zero => exact ⟨r,fit_start l b,by simp⟩
  | succ i ih =>
    obtain ⟨z,g,j⟩ := ih (by omega)
    let k := n-(i+1)
    have h1 : 0 < ((coeff kind k:ℕ):ℤ) := by exact_mod_cast coeff_pos kind k
    have w : Fits t (seriesTerm kind k) (1/(coeff kind k:ℝ)) := by
      simpa only [seriesTerm,Int.cast_one,Int.cast_natCast] using
        (Fits.rational (i:=1) h1 t)
    refine ⟨1/(coeff kind k:ℝ)+z*x,?_,?_⟩
    · rw [ladder_s]
      exact w.add (Fits.mul ts g h)
    · rw [show n-i = k+1 by unfold k;omega,prefixSum_s,pow_succ] at j
      change prefixSum kind x k+x^k*(1/(coeff kind k:ℝ)+z*x) = _
      rw [← j]
      ring

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

noncomputable def Windowed (kind n : ℕ) (s y : ℝ) : Prop :=
  prefixSum kind s n ≤ y ∧
  y ≤ prefixSum kind s n + s^n * ((widen kind:ℝ)/coeff kind n)

theorem Windowed.witness {kind n : ℕ} {s y : ℝ}
    (h : Windowed kind n s y) (hs : 0 < s) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ (widen kind:ℝ)/(coeff kind n:ℝ) ∧
    y = prefixSum kind s n + s^n*r := by
  have p := pow_pos hs n
  refine ⟨(y-prefixSum kind s n)/s^n,div_nonneg (sub_nonneg.mpr h.1) p.le,
    (div_le_iff₀ p).mpr ?_,?_⟩
  · linarith only [h.2]
  · rw [mul_div_cancel₀ _ p.ne'];ring

theorem Windowed.pass {k n : ℕ} {v : LocalPoly.T} {s y t : ℝ}
    (h : Windowed k n s y) (hs : 0 < s)
    (g : Fits t v s) (ht : |t| ≤ 1) : Fits t (ladder k n v n) y := by
  obtain ⟨r,l,b,e⟩ := h.witness hs
  obtain ⟨z,good,i⟩ := ladder_spec g ht l b n le_rfl
  simp only [Nat.sub_self,prefixSum_z,pow_zero,one_mul,zero_add] at i
  rwa [show y = z from e.trans i.symm]

theorem Windowed.odd {v : LocalPoly.T} {s y t : ℝ}
    (h : Windowed 0 28 s y) (hs : 0 < s)
    (g : Fits t v s) (ht : |t| ≤ 1) :
    Fits t (ladder 0 28 v 27) ((y-1)/s) := by
  obtain ⟨r,l,b,e⟩ := h.witness hs
  obtain ⟨z,good,i⟩ := ladder_spec g ht l b 27 (by decide)
  have eq : 1+s*z = y := by
    rw [← e] at i
    change prefixSum 0 s 1+s^1*z=y at i
    simpa [prefixSum_z,prefixSum_s,coeff] using i
  rw [show (y-1)/s = z from (div_eq_iff hs.ne').mpr (by linarith only [eq])]
  exact good

theorem cap {k n : ℕ} {s y w : ℝ} (p : 0 < w)
    (h : w*prefixSum k s n ≤ w*y)
    (g : w*y ≤ w*prefixSum k s n+w*s^n*((widen k:ℝ)/coeff k n)) :
    Windowed k n s y :=
  ⟨le_of_mul_le_mul_left h p,le_of_mul_le_mul_left (by
    rw [mul_add,← mul_assoc]
    exact g) p⟩

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

noncomputable def geo (s : ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun n prev => prev + s^n)

theorem geo_z (s : ℝ) : geo s 0 = 0 := rfl
theorem geo_s (s : ℝ) (n : ℕ) : geo s (n+1) = geo s n + s^n := rfl

theorem geo_rem (n : ℕ) (s : ℝ) : (1-s)*geo s n = 1-s^n := by
  induction n with
  | zero => simp [geo_z]
  | succ n ih => rw [geo_s,mul_add,ih,pow_succ];ring

theorem remain {s a : ℝ} (n : ℕ)
    (hs : 0 ≤ s) (h : s < 1) (k : 1 ≤ a*(1-s)) :
    geo s n ≤ 1/(1-s) ∧ 1/(1-s) ≤ geo s n + a*s^n := by
  have p := sub_pos.mpr h
  constructor
  · rw [le_div_iff₀ p,mul_comm,geo_rem]
    exact sub_le_self _ (pow_nonneg hs _)
  · rw [div_le_iff₀ p,mul_comm,mul_add,geo_rem]
    linarith only [mul_le_mul_of_nonneg_right k (pow_nonneg hs n)]

theorem prim (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z^(n+1)/((n:ℝ)+1)) (x^n) x := by
  apply (((hasDerivAt_id' x).pow (n+1)).div_const ((n:ℝ)+1)).congr_deriv
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem odd_step (n : ℕ) (x : ℝ) :
    x*prefixSum 0 (x^2) (n+1) =
    x*prefixSum 0 (x^2) n + x^(2*n+1)/((↑(2*n:ℕ):ℝ)+1) := by
  rw [prefixSum_s,pow_succ x (2*n),pow_mul x 2 n]
  simp only [coeff,beq_self_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one]
  ring

theorem power_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z*prefixSum 0 (z^2) n) (geo (x^2) n) x := by
  induction n with
  | zero => simpa [prefixSum_z,geo_z] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    simp only [odd_step,geo_s]
    convert ih.add (prim (2*n) x) using 1
    rw [pow_mul]

theorem even_step (n : ℕ) (x : ℝ) :
    x^2*prefixSum 1 (x^2) (n+1) =
    x^2*prefixSum 1 (x^2) n + (x^(2*n+1+1)/((↑(2*n+1:ℕ):ℝ)+1))/((↑(2*n:ℕ):ℝ)+1) := by
  rw [prefixSum_s,pow_succ x (2*n+1),pow_succ x (2*n),pow_mul x 2 n]
  norm_num [coeff]
  rw [show 2*(n:ℝ)+1+1=2*n+2 by ring]
  field_simp
  ring

theorem area_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z^2*prefixSum 1 (z^2) n)
      (x*prefixSum 0 (x^2) n) x := by
  induction n with
  | zero => simpa [prefixSum_z] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    simp only [even_step,odd_step]
    exact ih.add ((prim (2*n+1) x).div_const ((↑(2*n:ℕ):ℝ)+1))

theorem log_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => 2*z*prefixSum 2 z n) (geo x n) x := by
  induction n with
  | zero => simpa [prefixSum_z,geo_z] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have e : (fun z : ℝ => 2*z*prefixSum 2 z (n+1)) =
        (fun z : ℝ => 2*z*prefixSum 2 z n + z^(n+1)/((n:ℝ)+1)) := by
      funext z
      rw [prefixSum_s,pow_succ]
      norm_num [coeff]
      field_simp
      ring
    rw [e,geo_s]
    exact ih.add (prim n x)

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

theorem accrue {f g w df dg dw : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (a : f 0 = 0) (b : g 0 = 0) (c : w 0 = 0)
    (p : ∀ z ∈ Icc (0:ℝ) x, HasDerivAt f (df z) z)
    (q : ∀ z ∈ Icc (0:ℝ) x, HasDerivAt g (dg z) z)
    (r : ∀ z ∈ Icc (0:ℝ) x, HasDerivAt w (dw z) z)
    (h : ∀ z ∈ Ico (0:ℝ) x, df z ≤ dg z ∧ dg z ≤ df z+dw z) :
    f x ≤ g x ∧ g x ≤ f x+w x := by
  have l := compare_core hx p q (fun z t => (h z t).1)
  have u := compare_core (g:=fun z => f z+w z) (dg:=fun z => df z+dw z)
    hx q (fun z t => (p z t).add (r z t)) (fun z t => (h z t).2)
  simpa only [a,b,c,add_zero,sub_zero] using And.intro l u

theorem powers_near (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (xu : x ≤ 3/4) :
    x*prefixSum 0 (x^2) n ≤ t x ∧
    t x ≤ x*prefixSum 0 (x^2) n + 3*(x^(2*n+1)/((↑(2*n:ℕ):ℝ)+1)) := by
  refine accrue (df:=fun z => geo (z^2) n) (dg:=fun z => 1/(1-z^2))
    (dw:=fun z => 3*z^(2*n)) hx (by simp) t0 (by simp)
    (fun z _ => power_deriv n z) (fun z u => dt ⟨u.1,by linarith only [u.2,xu]⟩)
    (fun z _ => (prim (2*n) z).const_mul 3) ?_
  intro z v
  have sz := mul_le_mul v.2.le v.2.le v.1 hx
  have tx := mul_le_mul xu xu hx (by norm_num)
  simp only [pow_mul]
  exact remain n (sq_nonneg z) (by linarith only [sz,tx]) (by linarith only [sz,tx])

theorem area_near (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (xu : x ≤ 3/4) :
    x^2*prefixSum 1 (x^2) n ≤ D x ∧ D x ≤ x^2*prefixSum 1 (x^2) n +
      3*((x^(2*n+1+1)/((↑(2*n+1:ℕ):ℝ)+1))/((↑(2*n:ℕ):ℝ)+1)) := by
  refine accrue (df:=fun z => z*prefixSum 0 (z^2) n) (dg:=t)
    (dw:=fun z => 3*(z^(2*n+1)/((↑(2*n:ℕ):ℝ)+1))) hx (by simp) D0 (by simp)
    (fun z _ => area_deriv n z) (fun z u => dD ⟨u.1,by linarith only [u.2,xu]⟩)
    (fun z _ => ((prim (2*n+1) z).div_const _).const_mul 3) ?_
  exact fun z v => powers_near n v.1 (v.2.le.trans xu)

theorem logs_near (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (xu : x ≤ 1/2) :
    2*x*prefixSum 2 x n ≤ k x ∧
    k x ≤ 2*x*prefixSum 2 x n+2*(x^(n+1)/((n:ℝ)+1)) := by
  refine accrue (df:=fun z => geo z n) (dg:=fun z => 1/(1-z))
    (dw:=fun z => 2*z^n) hx (by simp) k0 (by simp)
    (fun z _ => log_deriv n z) (fun z u => dk ⟨u.1,by linarith only [u.2,xu]⟩)
    (fun z _ => (prim n z).const_mul 2) ?_
  intro z v
  exact remain n v.1 (by linarith only [v.2,xu]) (by linarith only [v.2,xu])

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

theorem v_window {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/4) :
    Windowed 0 28 (x^2) (t x/x) := by
  obtain ⟨l,h⟩ := powers_near 28 hx.le hu
  apply cap hx
  · rwa [mul_div_cancel₀ _ hx.ne']
  · rw [mul_div_cancel₀ _ hx.ne']
    refine h.trans_eq ?_
    norm_num [widen,coeff]
    ring

theorem y_window {x : ℝ} (hx : 0 < x) (hu : x ≤ 3/4) :
    Windowed 1 28 (x^2) (D x/x^2) := by
  obtain ⟨l,h⟩ := area_near 28 hx.le hu
  have p := pow_pos hx 2
  apply cap p
  · rwa [mul_div_cancel₀ _ p.ne']
  · rw [mul_div_cancel₀ _ p.ne']
    refine h.trans_eq ?_
    norm_num [widen,coeff]
    ring

theorem phi_window {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    Windowed 2 12 x (k x/(2*x)) := by
  obtain ⟨l,h⟩ := logs_near 12 hx.le hu
  have p : 0 < 2*x := by positivity
  apply cap p
  · rwa [mul_div_cancel₀ _ p.ne']
  · rw [mul_div_cancel₀ _ p.ne']
    refine h.trans_eq ?_
    norm_num [widen,coeff]
    ring

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

namespace Scale
open Finset
set_option maxHeartbeats 3000000 in
theorem poly_id (z w : ℕ) (hw : 0 < w) :
    ((poly z w:ℕ):ℝ) =
      (denom w:ℝ) * (∑ i ∈ range 16, ((z:ℝ)/w)^i/i.factorial) := by
  have p : 0 < (w:ℝ) := by exact_mod_cast hw
  norm_num [sum_range_succ,Nat.factorial,poly,denom]
  field_simp
  ring

theorem upper_aux (z w : ℕ) (hw : 0 < w) (h : (z:ℝ)/w ≤ 8) :
    (denom w:ℝ)*Real.exp ((z:ℝ)/w) ≤ ↑(poly z w+2*z^16 : ℕ) := by
  have p : 0 < (w:ℝ) := by exact_mod_cast hw
  have d : 0 < (denom w:ℝ) := by unfold denom; positivity
  rw [Nat.cast_add,poly_id _ _ hw]
  apply (mul_le_mul_of_nonneg_left (series_window (by positivity) h) d.le).trans
  rw [mul_add]
  apply le_of_eq
  congr 1
  norm_num [denom,Nat.factorial]
  field_simp
  ring

theorem lower_aux (z w : ℕ) (hw : 0 < w) :
    (poly z w:ℝ) ≤ (denom w:ℝ)*Real.exp ((z:ℝ)/w) := by
  rw [poly_id _ _ hw]
  exact mul_le_mul_of_nonneg_left (series_bottom (by positivity)) (by positivity)

theorem weight_pos : 0 < weight := by decide
theorem factor_pos : 0 < (denom weight:ℝ) := by
  have h : 0 < weight := weight_pos
  unfold denom
  positivity

theorem low_pos (a : ℕ) : 0 < low a := by
  have h := weight_pos
  unfold low poly
  iterate 15 apply Nat.add_pos_left
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by simp)) (pow_pos h _)

theorem high_pos (a : ℕ) : 0 < high a :=
  (low_pos a).trans_le (Nat.le_add_right _ _)

theorem rescale (a : ℕ) :
    ↑(64:ℕ)*((a:ℝ)/(weight:ℝ)) = (a:ℝ)/den := by
  rw [weight,Nat.cast_mul,unit_cast,Nat.cast_ofNat]
  have := den_pos
  field_simp
  ring

theorem lower (a : ℕ) :
    ((low a^64:ℕ):ℝ) ≤ (denom weight:ℝ)^64 * Real.exp ((a:ℝ)/den) := by
  rw [Nat.cast_pow,← rescale,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (lower_aux a weight weight_pos) _

theorem upper {a : ℕ} (h : a ≤ 24*unit) :
    (denom weight:ℝ)^64 * Real.exp ((a:ℝ)/den) ≤ ((high a^64:ℕ):ℝ) := by
  have k : (a:ℝ)/weight ≤ 8 := by
    rw [div_le_iff₀ (by exact_mod_cast weight_pos : (0:ℝ) < weight)]
    exact_mod_cast (show a ≤ 8*weight by unfold weight; omega)
  rw [Nat.cast_pow,← rescale,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg factor_pos.le (Real.exp_pos _).le)
    (upper_aux a weight weight_pos k) _

theorem exact_log :
    (837963523372001241319907:ℝ)/den ≤ logTwo ∧
    logTwo ≤ (837963523372001241319908:ℝ)/den := by
  let a : ℕ := 837963523372001241319907
  let b : ℕ := 837963523372001241319908
  have q : high a^64 ≤ 2*denom weight^64 := by decide +kernel
  have r : 2*denom weight^64 ≤ low b^64 := by decide +kernel
  have d := pow_pos factor_pos 64
  have v : Real.exp logTwo = 2 := Real.exp_log (by norm_num)
  constructor
  · apply Real.exp_le_exp.mp
    rw [v]
    apply le_of_mul_le_mul_left _ d
    have k := upper (a:=a) (by decide)
    apply le_trans (by simpa only [a,Nat.cast_ofNat] using k)
    rw [mul_comm]
    exact_mod_cast q
  · apply Real.exp_le_exp.mp
    rw [v]
    apply le_of_mul_le_mul_left _ d
    apply le_trans _ (by simpa only [b,Nat.cast_ofNat] using lower b)
    rw [mul_comm]
    exact_mod_cast r
end Scale

theorem hh_fit (z : ℝ) : Fits z hh logTwo := by
  obtain ⟨a,b⟩ := Scale.exact_log
  have lo := (div_le_iff₀ den_pos).mp a
  have hi := (le_div_iff₀ den_pos).mp b
  intro _
  norm_num only [hh,T.eval,poly,Int.cast_zero,Int.cast_one,Int.cast_ofNat,
    zero_mul,add_zero]
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

namespace Scale
theorem cast_mult : (mult:ℝ) = (den:ℝ)*(denom weight:ℝ)^64 := by
  rw [mult,Nat.cast_mul,unit_cast,Nat.cast_pow]

theorem exp_upper {a : ℕ} {x : ℝ}
    (h : (mult:ℝ) ≤ x*((low a^64:ℕ):ℝ)) :
    (den:ℝ)*Real.exp (-((a:ℝ)/den)) ≤ x := by
  have p : 0 < x := pos_of_mul_pos_left
    (lt_of_lt_of_le (by rw [cast_mult];exact mul_pos den_pos (pow_pos factor_pos _)) h)
    (Nat.cast_nonneg _)
  have f := h.trans (mul_le_mul_of_nonneg_left (lower a) p.le)
  rw [cast_mult] at f
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_right _ (pow_pos factor_pos 64)
  linarith only [f]

theorem exp_lower (a : ℕ) (h : a ≤ 24*unit) :
    (((mult/high a^64:ℕ):ℝ)) ≤ (den:ℝ)*Real.exp (-((a:ℝ)/den)) := by
  have q := upper_nat mult (pow_pos (high_pos a) 64)
  have f := (mul_le_mul_of_nonneg_left (upper h)
    (Nat.cast_nonneg (mult/high a^64:ℕ))).trans q
  rw [cast_mult] at f
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_right _ (pow_pos factor_pos 64)
  linarith only [f]

theorem val (a : ℕ) (h : a ≤ 24*unit) (z : ℝ) :
    Fits z (value a) (Real.exp (-((a:ℝ)/den))) := by
  intro _
  have l := exp_lower a h
  have r := exp_upper (a:=a) (ceil_nat mult (pow_pos (low_pos a) 64))
  simp only [value,T.eval,LocalPoly.poly,Int.cast_zero,zero_mul,add_zero,
    Int.cast_sub,Int.ofNat_eq_natCast,Int.cast_natCast]
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact sub_le_sub r le_rfl
end Scale

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

namespace Scale
theorem broad_ok {a b : ℕ} {z u : ℝ}
    (left : ((a-b:ℕ):ℝ) ≤ (den:ℝ)*u) :
    Fits z (broad (a-b)) (Real.exp (-u)) := by
  let m := 2*low (a-b)^64
  let v := (mult+m-1)/m
  have m0 : 0 < m := Nat.mul_pos (by decide) (pow_pos (low_pos _) _)
  have h : (mult:ℝ) ≤ (2*(v:ℝ))*((low (a-b)^64:ℕ):ℝ) := by
    rw [mul_assoc,mul_left_comm]
    have h := ceil_nat mult m0
    change (mult:ℝ) ≤ (v:ℝ)*m at h
    rwa [show (m:ℝ) = 2*((low (a-b)^64:ℕ):ℝ) by rw [show m = 2*low (a-b)^64 from rfl,
      Nat.cast_mul,Nat.cast_ofNat]] at h
  have q := exp_upper (a:=a-b) h
  have u0 := (div_le_iff₀ den_pos).mpr
    (show ((a-b:ℕ):ℝ) ≤ u*den by rw [mul_comm]; exact left)
  have g := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg u0)) den_pos.le).trans q
  intro _
  change |(den:ℝ)*Real.exp (-u) - LocalPoly.poly (v:ℤ) 0 0 z| ≤ ((v:ℤ):ℝ)
  simp only [LocalPoly.poly,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
  rw [abs_le]
  constructor <;> linarith only [g,mul_pos den_pos (Real.exp_pos (-u))]

theorem near_exp {u : ℝ} (h : |u| ≤ 1/2) :
    |Real.exp u - (1+u+u^2/2)| ≤ |u|^3/3 := by
  have a : ‖(u:ℂ)‖ / (↑(Nat.succ 3) : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have t : ‖((Real.exp u - ∑ i ∈ Finset.range 3, u^i / i.factorial : ℝ) : ℂ)‖ ≤
      ‖(u:ℂ)‖ ^3 / ((Nat.factorial 3:ℕ):ℝ) * 2 := by
    push_cast
    exact Complex.exp_bound' a
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at t
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  convert t using 1
  ring

theorem floor_nat (a : ℕ) {b : ℕ} (hb : 0 < b) :
    |(a:ℝ)-((a/b:ℕ):ℝ)*b| ≤ b := by
  have k : (a:ℝ) < (b:ℝ)*(((a/b:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ a hb
  rw [abs_of_nonneg (sub_nonneg.mpr (upper_nat a hb))]
  linarith only [k]
end Scale

end LocalPoly
end

noncomputable section
open Set Argument Argument.Rate
namespace LocalPoly

namespace Scale

theorem quad_coeff (b : ℕ) :
    |(b:ℝ)^2/(2*den)-(((b^2/(2*unit)):ℕ):ℝ)| ≤ 1 := by
  have v := floor_nat (b^2) (show 0 < 2*unit by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat,unit_cast,Nat.cast_pow] at v
  have p : (0:ℝ) < 2*den := mul_pos (by norm_num) den_pos
  apply le_of_mul_le_mul_right _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne',one_mul]
  exact v

theorem cube_coeff (b : ℕ) :
    (den:ℝ)*(((b:ℝ)/den)^3/3) ≤
      (((b^3+3*unit*unit-1)/(3*unit*unit):ℕ):ℝ) := by
  have h := ceil_nat (b^3) (show 0 < 3*unit*unit by decide)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,unit_cast] at h
  have p := den_pos
  apply le_of_mul_le_mul_right _ (show 0 < 3*(den:ℝ)*den by positivity)
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

theorem local_exp {z : ℝ} (hz : |z| ≤ 1) (b : ℕ) (hb : 2*b ≤ unit) :
    Fits z (small b) (Real.exp (-((b:ℝ)/den)*z)) := by
  let l := (b:ℝ)/den
  let p := -l*z
  let m := b^2/(2*unit)
  let r := (b^3+3*unit*unit-1)/(3*unit*unit)
  have h : 0 ≤ l := div_nonneg (by positivity) den_pos.le
  have e : l ≤ 1/2 := by
    have g : 2*(b:ℝ) ≤ (den:ℝ) := by rw [← unit_cast];exact_mod_cast hb
    exact (div_le_iff₀ den_pos).mpr (by linarith)
  have z1 : |p| ≤ l := by
    unfold p
    rw [abs_mul,abs_neg,abs_of_nonneg h]
    exact mul_le_of_le_one_right h hz
  have n := (near_exp (z1.trans e)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) z1 3) (by norm_num))
  have u := (mul_le_mul_of_nonneg_left n den_pos.le).trans (cube_coeff b)
  rw [← abs_of_pos den_pos,← abs_mul,mul_sub] at u
  intro _
  change |(den:ℝ)*Real.exp p - LocalPoly.poly den (-(b:ℤ)) (m:ℤ) z| ≤ (((1+r:ℕ):ℤ):ℝ)
  have d : (den:ℝ)*(1+p+p^2/2) - LocalPoly.poly den (-(b:ℤ)) (m:ℤ) z =
      ((b:ℝ)^2/(2*den)-(m:ℝ))*z^2 := by
    unfold p l LocalPoly.poly
    rw [Int.cast_neg,Int.cast_natCast,Int.cast_natCast]
    have := den_pos
    field_simp
    ring
  refine (abs_sub_le _ ((den:ℝ)*(1+p+p^2/2)) _).trans ?_
  rw [d,Int.cast_natCast,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ) (r:ℝ)]
  exact add_le_add u ((term2 hz _).trans (quad_coeff b))

theorem close_spec {a b : ℕ} {z u : ℝ} (h : room a b) (hz : |z| ≤ 1)
    (e : (den:ℝ)*u = (a:ℝ)+b*z) : Fits z (close a b) (Real.exp (-u)) := by
  unfold close
  split
  · rename_i bound
    have eq : -u = -((a:ℝ)/den) + -((b:ℝ)/den)*z := by
      have := den_pos
      field_simp
      have u1 := congrArg (fun w : ℝ => w*den) e
      dsimp only at u1
      linarith only [u1]
    rw [eq,Real.exp_add]
    exact Fits.mul hz (val a h.2.2 z) (local_exp hz b bound)
  · apply broad_ok
    rw [Nat.cast_sub h.2.1,e]
    have lo := (abs_le.mp hz).1
    linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg b)]

end Scale

end LocalPoly
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

noncomputable def s (x : ℝ) := x^2
noncomputable def E (x : ℝ) := 1-s x
noncomputable def V (x : ℝ) := t x/x
noncomputable def y (x : ℝ) := D x/s x
noncomputable def F (x : ℝ) := (logTwo-y x)/E x
noncomputable def W (x : ℝ) := 1-E x*V x
noncomputable def Ux (x : ℝ) := W x/s x
noncomputable def R (x : ℝ) := 1-E x*Ux x
noncomputable def N (x : ℝ) := 3*V x+699/512
noncomputable def bp (x : ℝ) := (logTwo-j x)/(1-x)
noncomputable def Z (x : ℝ) := (logTwo-j x)*(logTwo+k x)/E x
noncomputable def a0 (x : ℝ) := logTwo+s x*F x
noncomputable def datum (x : ℝ) : Data ℝ :=
  ⟨x,s x,E x,p x,e x,V x,y x,F x,j x,k x,j x*k x/s x,Ux x,Z x,logTwo⟩

variable {x : ℝ}

theorem Ep (h : x ∈ Ioo (0:ℝ) 1) : 0 < E x := hpos ⟨h.1.le,h.2⟩
theorem sp (h : x ∈ Ioo (0:ℝ) 1) : 0 < s x := pow_pos h.1 _
theorem V1 (h : x ∈ Ioo (0:ℝ) 1) : 1 ≤ V x :=
  (le_div_iff₀ h.1).mpr (by rw [one_mul];exact t_lower ⟨h.1.le,h.2⟩)
theorem Vp (h : x ∈ Ioo (0:ℝ) 1) : 0 < V x := zero_lt_one.trans_le (V1 h)
theorem Np (h : x ∈ Ioo (0:ℝ) 1) : 0 < N x := by
  unfold N
  have := Vp h
  positivity
theorem Vt (h : x ∈ Ioo (0:ℝ) 1) : x*V x = t x := mul_div_cancel₀ _ h.1.ne'
theorem sD (h : x ∈ Ioo (0:ℝ) 1) : s x*y x = D x := mul_div_cancel₀ _ (sp h).ne'
theorem EF (h : x ∈ Ioo (0:ℝ) 1) : E x*F x = logTwo-y x :=
  mul_div_cancel₀ _ (Ep h).ne'
theorem sU (h : x ∈ Ioo (0:ℝ) 1) : s x*Ux x = W x := mul_div_cancel₀ _ (sp h).ne'
theorem yval (h : x ∈ Ioo (0:ℝ) 1) : y x = logTwo-E x*F x := by rw [EF h]; ring
theorem jval (h : x ∈ Ioo (0:ℝ) 1) :
    j x = x*V x - s x*(V x-y x) := by
  rw [mul_sub,sD h,D,← Vt h,s]
  ring
theorem kval (h : x ∈ Ioo (0:ℝ) 1) :
    k x = x*V x + s x*(V x-y x) := by
  linarith only [gap x,jval h,Vt h]
theorem jkval (h : x ∈ Ioo (0:ℝ) 1) :
    j x*k x/s x = V x*V x - s x*(V x-y x)*(V x-y x) := by
  rw [div_eq_iff (sp h).ne',jval h,kval h,s]
  ring
theorem Uval (h : x ∈ Ioo (0:ℝ) 1) :
    Ux x = V x-(V x-1)/s x := by
  unfold Ux W E
  have := sp h
  field_simp
  ring
theorem Zval (h : x ∈ Ioo (0:ℝ) 1) :
    Z x = a0 x*a0 x - s x*(V x-a0 x)*(V x-a0 x) := by
  rw [Z,div_eq_iff (Ep h).ne',jval h,kval h,yval h,a0,E,s]
  ring

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x u : ℝ} {a b : ℕ}

theorem coord {z : ℝ} (e : (den:ℝ)*u = (a:ℝ)+b*z) :
    Fits z (affine a b) u := by
  intro _
  change |(den:ℝ)*u-poly (a:ℤ) (b:ℤ) 0 z| ≤ ((0:ℤ):ℝ)
  simp only [e,poly,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero,sub_self,abs_zero,le_refl]

theorem param (h : room a b) (g : LocalPoly.span a b ((den:ℝ)*u)) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ (den:ℝ)*u = (a:ℝ)+b*(2*z-1) := by
  have p : (0:ℝ) < b := by exact_mod_cast h.1
  let y := ((den:ℝ)*u-a)/b
  have lo : -1 ≤ y := (le_div_iff₀ p).mpr (by linarith only [g.1])
  have hi : y ≤ 1 := (div_le_iff₀ p).mpr (by linarith only [g.2])
  refine ⟨(y+1)/2,by linarith only [lo],by linarith only [hi],?_⟩
  rw [show 2*((y+1)/2)-1=y by ring]
  unfold y
  rw [mul_div_cancel₀ _ p.ne']
  ring

set_option maxHeartbeats 1600000 in
theorem piece_lower (h : x ∈ Ioo (0:ℝ) 1) (l : x ≤ 3/4) :
    Piece false ((den:ℝ)*x) (datum x) := by
  intro a b hb s1
  obtain ⟨z,hz,zu,i⟩ := param hb s1
  refine ⟨z,hz,zu,?_⟩
  let w := 2*z-1
  have t0' : |w| ≤ 1 := valid_time hz zu
  have g : Fits w (affine a b) x := coord i
  have gs : Fits w ((affine a b).times (affine a b)) (s x) := by
    rw [s,sq]
    exact Fits.mul t0' g g
  have e1 : Fits w one 1 := i1 w
  have hi : Fits w half (1/2) := rq1_2 w
  have hh0 := hh_fit w
  have ge := e1.sub gs
  have gv := (v_window h.1 l).pass (sp h) gs t0'
  have gy := (y_window h.1 l).pass (sp h) gs t0'
  have gf := Fits.div t0' (hh0.sub gy) ge
  have gw := gv.sub gy
  have au := hh0.add (Fits.mul t0' gs gf)
  have vu := gv.sub au
  refine ⟨g,gs,ge,?_,?_,gv,gy,gf,?_,?_,?_,?_,?_,hh0⟩
  · change Fits _ _ (p x)
    rw [p,show (1+x)/2 = (1+x)*(1/2) by ring]
    exact Fits.mul t0' (e1.add g) hi
  · change Fits _ _ (e x)
    rw [e,show (1-x)/2 = (1-x)*(1/2) by ring]
    exact Fits.mul t0' (e1.sub g) hi
  · change Fits _ _ (j x)
    rw [jval h]
    exact (Fits.mul t0' g gv).sub (Fits.mul t0' gs gw)
  · change Fits _ _ (k x)
    rw [kval h]
    exact (Fits.mul t0' g gv).add (Fits.mul t0' gs gw)
  · change Fits _ _ (j x*k x/s x)
    rw [jkval h]
    exact (Fits.mul t0' gv gv).sub (Fits.mul t0' (Fits.mul t0' gs gw) gw)
  · change Fits _ _ (Ux x)
    rw [Uval h]
    exact gv.sub ((v_window h.1 l).odd (sp h) gs t0')
  · change Fits _ _ (Z x)
    rw [Zval h]
    exact (Fits.mul t0' au au).sub (Fits.mul t0' (Fits.mul t0' gs vu) vu)

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x : ℝ}

theorem kexp (h : x ∈ Ioo (0:ℝ) 1) : Real.exp (-k x) = 1-x := by
  rw [k,neg_neg,Real.exp_log (sub_pos.mpr h.2)]

theorem diff_log (h : x ∈ Ioo (0:ℝ) 1) : k ((1-x)/2) = logTwo-j x := by
  unfold k logTwo j
  rw [show 1-(1-x)/2=(1+x)/2 by ring,
    Real.log_div (x_right ⟨h.1.le,h.2⟩).ne' (by norm_num)]
  ring

theorem blog (h : x ∈ Ioo (0:ℝ) 1) : (1-x)*bp x = logTwo-j x :=
  mul_div_cancel₀ _ (sub_pos.mpr h.2).ne'

theorem Fform (h : x ∈ Ioo (0:ℝ) 1) :
    F x = (bp x + x*V x - (1+x)*logTwo)*(1/x)*(1/x)/(1+x) := by
  have h0 := h.1
  have hp : 0 < 1+x := by positivity
  have hn := sub_pos.mpr h.2
  rw [Vt h,F,y,D,E,s,bp,show 1-x^2=(1-x)*(1+x) by ring]
  field_simp
  ring

theorem Zform (_h : x ∈ Ioo (0:ℝ) 1) :
    Z x = bp x*(k x+logTwo)/(1+x) := by
  rw [Z,E,s,show 1-x^2=(1-x)*(1+x) by ring,bp,add_comm (k x)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x : ℝ}

set_option maxHeartbeats 1600000 in
theorem piece_upper (h : x ∈ Ioo (0:ℝ) 1) :
    Piece true ((den:ℝ)*k x) (datum x) := by
  intro a b hb s1
  obtain ⟨z,hz,zu,i⟩ := param hb s1
  refine ⟨z,hz,zu,?_⟩
  let w := 2*z-1
  have ht : |w| ≤ 1 := valid_time hz zu
  have g : Fits w (affine a b) (k x) := coord i
  have e1 : Fits w one 1 := i1 w
  have hi : Fits w half (1/2) := rq1_2 w
  have hh0 := hh_fit w
  have gr := Scale.close_spec hb ht i
  rw [kexp h] at gr
  have gx := e1.sub gr
  rw [sub_sub_cancel] at gx
  have gs := Fits.mul ht gx gx
  rw [← sq] at gs
  have gf := e1.add gx
  have ge := Fits.mul ht gr gf
  rw [show (1-x)*(1+x)=E x by unfold E s;ring] at ge
  have ih := Fits.mul ht gr hi
  rw [show (1-x)*(1/2)=(1-x)/2 by ring] at ih
  have hp := half_pos (sub_pos.mpr h.2)
  have bu := (phi_window hp (by linarith only [h.1])).pass hp ih ht
  rw [diff_log h,show 2*((1-x)/2)=1-x by ring] at bu
  change Fits _ _ (bp x) at bu
  have gj := hh0.sub (Fits.mul ht gr bu)
  rw [blog h,sub_sub_cancel] at gj
  have iv := Fits.inv ht gx
  have gv := Fits.mul ht (Fits.mul ht (gj.add g) hi) iv
  rw [show (j x+k x)*(1/2)*(1/x)=V x by unfold V t;ring] at gv
  have gy := Fits.mul ht (Fits.mul ht (gj.sub (Fits.mul ht (Fits.mul ht gr gx) gv)) iv) iv
  rw [show (j x - (1-x)*x*V x)*(1/x)*(1/x)=y x by
    rw [mul_assoc (1-x),Vt h,y,D,s];ring] at gy
  refine ⟨gx,gs,ge,?_,ih,gv,gy,?_,gj,g,?_,?_,?_,hh0⟩
  · change Fits _ _ (p x)
    rw [p,show (1+x)/2=(1+x)*(1/2) by ring]
    exact Fits.mul ht gf hi
  · change Fits _ _ (F x)
    rw [Fform h]
    exact Fits.div ht (Fits.mul ht (Fits.mul ht
      ((bu.add (Fits.mul ht gx gv)).sub (Fits.mul ht gf hh0)) iv) iv) gf
  · change Fits _ _ (j x*k x/s x)
    rw [show j x*k x/s x=j x*k x*(1/x)*(1/x) by unfold s;ring]
    exact Fits.mul ht (Fits.mul ht (Fits.mul ht gj g) iv) iv
  · change Fits _ _ (Ux x)
    rw [show Ux x=(1-E x*V x)*(1/x)*(1/x) by unfold Ux W s;ring]
    exact Fits.mul ht (Fits.mul ht (e1.sub (Fits.mul ht ge gv)) iv) iv
  · change Fits _ _ (Z x)
    rw [Zform h]
    exact Fits.div ht (Fits.mul ht bu (g.add hh0)) gf

end Argument.Pole
end
