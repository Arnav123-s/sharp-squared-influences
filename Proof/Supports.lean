-- SPDX-License-Identifier: Apache-2.0
import Proof.Derivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Continuity, one-sided quadratic supports and the boundary cases of the split.
-/

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

open Filter Topology
variable {x L : ℝ}

theorem compare_open {f g df dg : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (fd : ∀ x ∈ Ioo a b, HasDerivAt f (df x) x)
    (gd : ∀ x ∈ Ioo a b, HasDerivAt g (dg x) x)
    (le : ∀ x ∈ Ioo a b, df x ≤ dg x) : f b-f a ≤ g b-g a := by
  rcases ab.eq_or_lt with t|t
  · simp [t]
  haveI : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT t]; infer_instance
  have i : ∀ᶠ z : ℝ in 𝓝[Ioo a b] a, z ∈ Ioo a b := self_mem_nhdsWithin
  have p : Tendsto f (𝓝[Ioo a b] a) (𝓝 (f a)) :=
    (fc a ⟨le_rfl,ab⟩).mono Ioo_subset_Icc_self
  have q : Tendsto g (𝓝[Ioo a b] a) (𝓝 (g a)) :=
    (gc a ⟨le_rfl,ab⟩).mono Ioo_subset_Icc_self
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub p) (tendsto_const_nhds.sub q)
  refine i.mono ?_
  intro z hz
  have s : Ico z b ⊆ Ioo a b := fun _ v => ⟨hz.1.trans_le v.1,v.2⟩
  exact compare_increments (df:=df) (dg:=dg) hz.2.le
    (fc.mono (Icc_subset_Icc_left hz.1.le)) (gc.mono (Icc_subset_Icc_left hz.1.le))
    (fun _ i => fd _ (s i)) (fun _ i => gd _ (s i)) (fun _ i => le _ (s i))

-- The following continuity proof adapts Mathlib's Real.continuous_mul_log
-- in Analysis/SpecialFunctions/Log/NegMulLog (Apache-2.0).
-- Copyright (c) 2023 Rémy Degenne. All rights reserved.
theorem product_log : Continuous fun z : ℝ => z*Real.log z := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases ne_or_eq z 0 with h|rfl
  · exact continuous_id'.continuousAt.mul (Real.continuousAt_log h)
  rw [ContinuousAt,zero_mul]
  simp_rw [mul_comm _ (Real.log _)]
  nth_rewrite 1 [← nhdsWithin_univ]
  have k : (univ : Set ℝ) = Iio 0 ∪ Ioi 0 ∪ {0} := by ext; simp [em]
  rw [k,nhdsWithin_union,nhdsWithin_union]
  simp only [nhdsWithin_singleton,sup_le_iff,Filter.nonpos_iff,Filter.tendsto_sup]
  refine ⟨⟨tendsto_log_mul_self_nhdsLT_zero,?_⟩,?_⟩
  · simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  · convert tendsto_pure_nhds (fun x => Real.log x*x) 0
    simp

theorem Dcont : Continuous D := by
  have e : D = fun x : ℝ => ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2 := by
    ext x
    unfold D t j k
    ring
  rw [e]
  exact (((product_log.comp (continuous_const.add continuous_id)).add
    (product_log.comp (continuous_const.sub continuous_id))).div_const 2)

theorem Done : D 1 = logTwo := by
  simp [D,j,logTwo,show (1:ℝ)+1 = 2 by norm_num]

theorem J_window (hl : 0 ≤ L) (h : x ∈ Icc (0:ℝ) 1) :
    D x ≤ J L x ∧ J L x ≤ logTwo*s x := by
  rcases h.1.eq_or_lt with g|g
  · simp [← g,Jzero,D0,s]
  rcases h.2.eq_or_lt with r|r
  · simp [r,Jone,Done,s]
  exact J_bounds hl ⟨g,r⟩

theorem J_half (hl : 0 ≤ L) (h : x ∈ Icc (0:ℝ) 1) :
    x^2/2 ≤ J L x := by
  refine le_trans ?_ (J_window hl h).1
  rcases h.2.eq_or_lt with r|r
  · simpa only [r,one_pow,Done] using log_half
  exact D_lower ⟨h.1,r⟩

theorem Jcont (hl : 0 ≤ L) : ContinuousOn (J L) (Icc 0 1) := by
  intro x h
  by_cases e : x = 0 ∨ x = 1
  · have u := Dcont.continuousWithinAt (x:=x) (s:=Icc (0:ℝ) 1)
    have v : ContinuousWithinAt (fun z => logTwo*s z) (Icc 0 1) x :=
      (continuous_const.mul (continuous_id'.pow 2)).continuousWithinAt
    have j : D x = J L x := by
      rcases e with e|e <;> simp [e,Jzero,Jone,Done,D0]
    have m : logTwo*s x = J L x := by
      rcases e with e|e <;> simp [e,Jzero,Jone,s]
    unfold ContinuousWithinAt at *
    change Tendsto _ _ (𝓝 (logTwo*s x)) at v
    rw [j] at u
    rw [m] at v
    have k : ∀ᶠ z : ℝ in 𝓝[Icc 0 1] x, z ∈ Icc (0:ℝ) 1 := self_mem_nhdsWithin
    exact u.squeeze' v (k.mono (fun _ hx => (J_window hl hx).1))
      (k.mono (fun _ hx => (J_window hl hx).2))
  exact (dJ hl ⟨h.1.lt_of_ne (by intro u; exact e (.inl u.symm)),
    h.2.lt_of_ne (by intro u; exact e (.inr u))⟩).continuousAt.continuousWithinAt

theorem J1cont (hl : 0 ≤ L) (hx : x ∈ Ico (0:ℝ) 1) :
    ContinuousOn (J1 L) (Icc 0 x) := by
  intro v hv
  rcases hv.1.eq_or_lt with e|e
  · subst v
    have t0' := (Argument.Rate.dt (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp)).continuousAt
    have p : ContinuousWithinAt (fun z => 2*t z) (Icc 0 x) 0 :=
      (continuousAt_const.mul t0').continuousWithinAt
    unfold ContinuousWithinAt at *
    change Tendsto _ _ (𝓝 (2*t 0)) at p
    rw [t0,mul_zero] at p
    rw [J1zero]
    have s : ∀ᶠ z : ℝ in 𝓝[Icc 0 x] 0, z ∈ Icc (0:ℝ) x := self_mem_nhdsWithin
    exact tendsto_const_nhds.squeeze' p
      (s.mono fun _ i => (Jbound hl ⟨i.1,i.2.trans_lt hx.2⟩).1)
      (s.mono fun _ i => (Jbound hl ⟨i.1,i.2.trans_lt hx.2⟩).2)
  exact (dJ1 hl ⟨e,hv.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {x y L : ℝ}

theorem J2up (hl : 0 ≤ L) : MonotoneOn (J2 L) (Ioo (0:ℝ) 1) := by
  intro x hx y hy xy
  refine grow_core (df:=J3 L) xy ?_ ?_
  · exact fun _ i => dJ2 hl ⟨hx.1.trans_le i.1,i.2.trans_lt hy.2⟩
  · exact fun _ i => J3pos hl ⟨hx.1.trans_le i.1,i.2.trans hy.2⟩

theorem Jup (hl : 0 ≤ L) : MonotoneOn (J L) (Icc (0:ℝ) 1) := by
  intro x hx y hy xy
  rcases xy.eq_or_lt with e|e
  · exact le_of_eq (congrArg _ e)
  have d : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 hy.2
  have u : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1 hy.2
  have z := compare_open (f:=fun _ => 0) (df:=fun _ => 0) (dg:=J1 L)
    e.le continuousOn_const ((Jcont hl).mono d)
    (fun v _ => hasDerivAt_const v (0:ℝ)) (fun _ i => dJ hl (u i))
    (fun _ i => (Jbound hl (Ioo_subset_Ico_self (u i))).1)
  linarith only [z]

theorem basic_slope (hl : 0 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    J1 L x ≤ J2 L x*x := by
  have p := compare_open (g:=fun y => J2 L x*y) (df:=J2 L) (dg:=fun _ => J2 L x)
    hx.1.le (J1cont hl ⟨hx.1.le,hx.2⟩) (continuous_const.mul continuous_id).continuousOn
    (fun _ i => dJ1 hl ⟨i.1,i.2.trans hx.2⟩)
    (fun y _ => by simpa using (hasDerivAt_id' y).const_mul (J2 L x))
    (fun _ i => J2up hl ⟨i.1,i.2.trans hx.2⟩ hx i.2.le)
  simpa only [J1zero,sub_zero,mul_zero] using p

theorem Jcross (hl : 0 ≤ L) (hx : 0 < x) (xy : x ≤ y) (hy : y < 1) :
    J1 L x*y ≤ x*J1 L y := by
  have a : x ∈ Ioo (0:ℝ) 1 := ⟨hx,xy.trans_lt hy⟩
  have b := compare_core (f:=fun z => J2 L x*z) (df:=fun _ => J2 L x) (dg:=J2 L) xy
    (fun u _ => by simpa using (hasDerivAt_id' u).const_mul (J2 L x))
    (fun _ i => dJ1 hl ⟨hx.trans_le i.1,i.2.trans_lt hy⟩)
    (fun _ i => J2up hl a ⟨hx.trans_le i.1,i.2.trans hy⟩ i.1)
  dsimp only at b
  linarith only [mul_le_mul_of_nonneg_right (basic_slope hl a) (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left b hx.le]

theorem C2pos (hl : 0 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < C2 L x := by
  have a := basic_slope hl hx
  have u := Gpos hl hx
  rw [J1G L hx] at a
  have p : 0 < J2 L x := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hx.1) u) a) hx.1.le
  exact half_pos p

theorem ey_pos (hl : 0 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < ey L x := by
  have p := C2pos hl hx
  rw [eform hl hx] at p
  simpa only [zero_mul] using (lt_div_iff₀ (mul_pos (Ep hx) (pow_pos (Xp hl hx) 3))).mp p

theorem shapeJ : Shape J where
  zero l _ := Jzero l
  upper _ _ h t := (J_window h t).2.trans_eq (mul_comm _ _)
  mono _ _ _ h u v r := Jup h ⟨u,v.trans r⟩ ⟨u.trans v,r⟩ v

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

theorem supportsJ {L : ℝ} (hl : 0 ≤ L) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    Supports (J L) m (G L m) (C2 L m) := by
  unfold G C2
  obtain ⟨m0,m1⟩ := hm
  have mem : m ∈ Ioo (0:ℝ) 1 := ⟨m0,m1⟩
  let a := J1 L m / (2*m)
  have eq : 2*m*a = J1 L m := mul_div_cancel₀ _ (by positivity)
  have der (u : ℝ) : HasDerivAt (fun x => a*x^2) (a*(2*u)) u := by
    simpa using ((hasDerivAt_id' u).pow 2).const_mul a
  have up (u : ℝ) (h : u ∈ Ioo (0:ℝ) 1) := dJ hl h
  have ct : ContinuousOn (fun x => a*x^2) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (continuous_id.pow 2).continuousOn
  refine ⟨div_nonneg ((Jbound hl ⟨m0.le,m1⟩).1) (by positivity),?_,?_⟩
  · intro x hx
    change (J L) m + a*(x^2-m^2) ≤ (J L) x
    rcases le_total x m with he|he
    · have h : Icc x m ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 m1.le
      have c : ∀ u ∈ Ioo x m, (J1 L) u ≤ a*(2*u) := by
        intro u t
        apply le_of_mul_le_mul_right _ m0
        linarith only [Jcross hl (hx.1.trans_lt t.1) t.2.le m1,congrArg (fun v => v*u) eq]
      have w := compare_open (df := (J1 L)) (dg := fun u => a*(2*u)) he
        ((Jcont hl).mono h) (ct.mono h) (fun _ t => up _ ⟨hx.1.trans_lt t.1,t.2.trans m1⟩)
        (fun u _ => der u) c
      linarith only [w]
    · have h : Icc m x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc m0.le hx.2
      have c : ∀ u ∈ Ioo m x, a*(2*u) ≤ (J1 L) u := by
        intro u t
        apply le_of_mul_le_mul_right _ m0
        linarith only [Jcross hl m0 t.1.le (t.2.trans_le hx.2),congrArg (fun v => v*u) eq]
      have w := compare_open (df := fun u => a*(2*u)) (dg := (J1 L)) he
        (ct.mono h) ((Jcont hl).mono h) (fun u _ => der u)
        (fun _ t => up _ ⟨m0.trans t.1,t.2.trans_le hx.2⟩) c
      linarith only [w]
  · intro x hx
    have h : Icc m x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc m0.le hx.2
    have w (u : ℝ) (t : u ∈ Ioo m x) : J1 L m + J2 L m*(u-m) ≤ (J1 L) u := by
      have inc := compare_core (f := fun y => J2 L m * y) (g:=(J1 L))
        (df := fun _ => J2 L m) (dg:=(J2 L)) t.1.le
        (fun y _ => by simpa using (hasDerivAt_id' y).const_mul (J2 L m))
        (fun _ k => dJ1 hl ⟨m0.trans_le k.1,k.2.trans_lt (t.2.trans_le hx.2)⟩)
        (fun _ k => J2up hl mem ⟨m0.trans_le k.1,k.2.trans (t.2.trans_le hx.2)⟩ k.1)
      change J2 L m * u - J2 L m * m ≤ (J1 L) u - J1 L m at inc
      linarith only [inc]
    let q := fun y : ℝ => J1 L m*(y-m)+J2 L m/2*(y-m)^2
    have dq (u : ℝ) : HasDerivAt q (J1 L m+J2 L m*(u-m)) u := by
      have d := (hasDerivAt_id' u).sub_const m
      convert (d.const_mul (J1 L m)).add ((d.pow 2).const_mul (J2 L m/2)) using 1
      simp [q]
      ring
    have z := compare_open (f:=q) (df:=fun u => J1 L m+J2 L m*(u-m)) (dg:=(J1 L))
      hx.1 (fun u _ => (dq u).continuousAt.continuousWithinAt)
      ((Jcont hl).mono h) (fun u _ => dq u)
      (fun _ t => dJ hl ⟨m0.trans t.1,t.2.trans_le hx.2⟩) w
    change (J L) m + 2*m*a*(x-m) + J2 L m/2*(x-m)^2 ≤ (J L) x
    rw [eq]
    unfold q at z
    linarith only [z]

end Argument.Pole
end

noncomputable section
open Set LocalPoly Argument.Rate
namespace Argument.Pole

variable {L Q x y0 : ℝ}

theorem diff_J (hq : 0 < Q) (hl : 0 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    J Q x-J L x = M x*N x*(L-Q)/(X Q x*X L x) := by
  rw [Jplus hq.le hx,Jplus hl hx]
  have g := Xp hq.le hx
  have h := Xp hl hx
  field_simp
  unfold X
  ring

theorem J_order (h : Q ≤ L) (hq : 0 < Q) (hx : x ∈ Icc (0:ℝ) 1) :
    J L x ≤ J Q x := by
  rcases hx.1.eq_or_lt with u|u
  · simp [← u,Jzero]
  rcases hx.2.eq_or_lt with v|v
  · simp [v,Jone]
  have s : x ∈ Ioo (0:ℝ) 1 := ⟨u,v⟩
  have l := hq.le.trans h
  have a := Xp hq.le s
  have b := Xp l s
  have w := Np s
  have m := Mp s
  have t := sub_nonneg.mpr h
  rw [← sub_nonneg,diff_J hq l s]
  positivity

theorem X_upper (q : Q ≤ L) (r : 0 ≤ L) (hx : x ∈ Ioo (0:ℝ) 1) :
    X Q x ≤ (1+L)*N x := by
  have k : 1 ≤ N x := by unfold N; linarith only [V1 hx]
  unfold X
  linarith only [q,mul_le_mul_of_nonneg_left k r]

theorem scaled_gain (hq : 0 < Q) (h : 1/2 ≤ L-Q) (hv : x ∈ Icc (0:ℝ) 1) :
    x^2*(1-x^2)/64 ≤ (J Q x-J L x)*(1+L)^2 := by
  rcases hv.1.eq_or_lt with a|a
  · simp [← a,Jzero]
  rcases hv.2.eq_or_lt with b|b
  · simp [b,Jone]
  have v : x ∈ Ioo (0:ℝ) 1 := ⟨a,b⟩
  have q : Q ≤ L := by linarith only [h]
  have l := hq.le.trans q
  have c : N x ≤ 32*F x := by unfold N; linarith only [(F_bounds v).1,V1 v]
  have t : N x ≤ 64*F x*(L-Q) := by
    linarith only [mul_le_mul_of_nonneg_left h (Fp v).le,c]
  have y := Xp hq.le v
  have z := Xp l v
  have n := Np v
  have p : 0 ≤ s x*E x := mul_nonneg (sp v).le (Ep v).le
  have w := mul_le_mul (X_upper q l v) (X_upper le_rfl l v) z.le
    (y.le.trans (X_upper q l v))
  change s x*E x/64 ≤ _
  rw [diff_J hq l v,mrep v,div_mul_eq_mul_div,le_div_iff₀ (mul_pos y z)]
  linarith only [mul_le_mul_of_nonneg_left w p,
    mul_le_mul_of_nonneg_left t (mul_nonneg (mul_nonneg p n.le) (sq_nonneg (1+L)))]

theorem J_lipschitz (hl : logTwo ≤ L) (hx : 0 ≤ x) (xy : x ≤ y0) (hy : y0 ≤ 1) :
    J L y0-J L x ≤ 5*(1+L)*(y0-x) := by
  have l := (logTwo_pos.trans_le hl).le
  have u : Ioo x y0 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx hy
  have z := compare_open (df:=J1 L) (g:=fun v => 5*(1+L)*v) (dg:=fun _ => 5*(1+L))
    xy ((Jcont l).mono (Icc_subset_Icc hx hy)) (continuous_const.mul continuous_id).continuousOn
    (fun _ i => dJ l (u i)) (fun v _ => by simpa using (hasDerivAt_id' v).const_mul (5*(1+L)))
    (fun w i => by
      have b := u i
      have e := mul_le_mul_of_nonneg_left (Grate l b) b.1.le
      change J1 L w ≤ 5*(1+L)
      rw [J1G L b]
      linarith only [e,mul_le_mul_of_nonneg_right b.2.le (show 0 ≤ 1+L by positivity),l])
  rw [mul_sub]
  exact z

theorem J_small (hl : 0 < L) (hx : x ∈ Ioo (0:ℝ) 1) (h : x ≤ 51/100) :
    J1 L x ≤ 2*x := by
  rw [J1G L hx]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) hx.1.le) (Gsmall hl.le hx h)

end Argument.Pole
end

noncomputable section
open Set Filter Topology
namespace Argument.Pole

variable {L q p d e r : ℝ}

theorem fixed_split (hp : 0 < p) (hu : p < 1/2) : Split J p 1 := by
  have h := big_L hp hu
  have u : rate (p*(1+1)) = rate p - logTwo := by
    rw [rate,Real.log_mul hp.ne' (by norm_num),rate,logTwo,one_add_one_eq_two]
    ring
  refine ⟨1,0,zero_le_one,le_rfl,?_,?_⟩
  · rw [Jone _,u]
    linarith
  · intro v w hv _ _
    rw [u]
    simpa using J_order (sub_le_self (rate p) logTwo_pos.le) (sub_pos.mpr h) hv

section

variable {v w m b : ℝ}

theorem cut_big (hl : logTwo ≤ L) (hq : 0 < q) (h : 1/2 ≤ L-q)
    (cut : 4096*e*(1+L)^3 ≤ 1)
    (hv : v ∈ Icc (0:ℝ) 1) (v0 : 1/2 ≤ v)
    (vm : v ≤ m) (hm : m ≤ 1) (gain : m-v ≤ e*(1-v)) : J L m ≤ J q v := by
  have a := logTwo_pos.trans_le hl
  have b := J_lipschitz hl hv.1 vm hm
  have u := b.trans (mul_le_mul_of_nonneg_left gain (by positivity))
  have f : 1-v ≤ 1-v^2 := by nlinarith only [hv.1,hv.2]
  have p : 0 ≤ 1-v := sub_nonneg.mpr hv.2
  have j := mul_le_mul (pow_le_pow_left₀ (by norm_num) v0 2) f p (sq_nonneg v)
  have k := mul_le_mul_of_nonneg_right cut p
  have w := scaled_gain hq h hv
  apply le_of_mul_le_mul_right _ (show 0 < (1+L)^2 by positivity)
  linarith only [k,w,j,p,mul_le_mul_of_nonneg_right u (sq_nonneg (1+L))]

theorem cut_quad (hl : 0 < L) (hr : 0 < r) (he : 0 ≤ e)
    (bx : e ≤ b*r) (er : e*r*(1+L)^2 ≤ 1/512) :
    (128*(1+L)^2+2)*e^2 ≤ b/2 := by
  have z : 1 ≤ (1+L)^2 := by nlinarith
  have h : (128*(1+L)^2+2)*e*r ≤ 1/2 := by
    linarith only [er,mul_le_mul_of_nonneg_left z (mul_nonneg he hr.le)]
  apply le_of_mul_le_mul_right _ hr
  linarith only [bx,mul_le_mul_of_nonneg_right h he]

theorem cut_small (hl : 0 < L) (hq : 0 < q) (hr : 0 < r) (h : 1/2 ≤ L-q)
    (he : 0 ≤ e) (hb : 0 ≤ b) (bx : e ≤ b*r) (er : e*r*(1+L)^2 ≤ 1/512)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (v0 : v ≤ 1/2)
    (vm : v ≤ m) (hm : m ≤ 51/100) (gain : m-v ≤ e*w) :
    J L m ≤ J q v+b*J r w := by
  have a : m ∈ Ico (0:ℝ) 1 := ⟨hv.1.trans vm, by linarith only [hm]⟩
  have u := compare_open (df:=J1 L) (g:=fun t => 2*m*t) (dg:=fun _ => 2*m) vm
    ((Jcont hl.le).mono (Icc_subset_Icc hv.1 a.2.le))
    (continuous_const.mul continuous_id).continuousOn
    (fun _ i => dJ hl.le ⟨hv.1.trans_lt i.1,i.2.trans a.2⟩)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2*m))
    (fun t i => (J_small hl ⟨hv.1.trans_lt i.1,i.2.trans a.2⟩ (i.2.le.trans hm)).trans
      (by change 2*t ≤ 2*m; linarith only [i.2]))
  have o := mul_le_mul_of_nonneg_left gain (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) a.1)
  have p := mul_le_mul_of_nonneg_right gain (mul_nonneg he hw.1)
  have f : J L m-J L v ≤ 2*e*v*w+2*e^2*w^2 := by
    change _ ≤ 2*m*m-2*m*v at u
    linarith only [u,o,p]
  have t : v^2/128 ≤ (J q v-J L v)*(1+L)^2 := by
    have j : 1/2 ≤ 1-v^2 := by nlinarith only [hv.1,v0]
    linarith only [scaled_gain hq h hv,mul_le_mul_of_nonneg_left j (sq_nonneg v)]
  have k : (128*(1+L)^2+2)*e^2*w^2 ≤ b*J r w := by
    linarith only [mul_le_mul_of_nonneg_right (cut_quad hl hr he bx er) (sq_nonneg w),
      mul_le_mul_of_nonneg_left (J_half hr.le hw) hb]
  have n := sq_nonneg (1+L)
  apply le_of_mul_le_mul_right _ (show 0 < (1+L)^2 by positivity)
  linarith only [t,mul_le_mul_of_nonneg_right f n,mul_le_mul_of_nonneg_right k n,
    sq_nonneg (v-128*(1+L)^2*e*w)]

end

end Argument.Pole
end

noncomputable section
open Set Filter Topology
namespace Argument.Pole

variable {L d p e q r : ℝ}

theorem cut_payment (hl : logTwo ≤ L) (hd : d ∈ Icc (0:ℝ) 1) (a : 3/4 ≤ d) :
    J L d+(1-d)/2 ≤ Real.log (1+d) ∧ 1/2 ≤ Real.log (1+d) := by
  have p := shapeJ.upper L d (logTwo_pos.le.trans hl) hd
  have v := mul_le_mul a precise_two.1 (by norm_num) hd.1
  have t : 1/2 ≤ d*logTwo := by linarith only [v]
  exact ⟨by linarith only [p,chord hd,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr hd.2)],
    t.trans (chord hd)⟩

theorem cut_compare (hl : logTwo ≤ L) (hq : 0 < q) (hr : 0 < r) (h : 1/2 ≤ L-q)
    (he : 0 < e) (cut : 4096*e*(1+L)^3 ≤ 1) (hrate : r = L-Real.log (2*e))
    {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    J L ((1-e)*v + e*w) ≤ J q v + e/r*J r w := by
  have hn := logTwo_pos.trans_le hl
  have e1 := cut_size hn he.le cut
  have u : 0 ≤ 1-e := by linarith only [e1]
  have b : 0 ≤ e/r := by positivity
  have v0 := mul_nonneg u hv.1
  have w0 := mul_nonneg he.le hw.1
  have k : 0 ≤ e/r*J r w :=
    mul_nonneg b ((by positivity : 0 ≤ w^2/2).trans (J_half hr.le hw))
  let m := (1-e)*v+e*w
  have m1 : m ≤ 1 := by
    unfold m
    linarith only [mul_le_mul_of_nonneg_left hv.2 u,mul_le_mul_of_nonneg_left hw.2 he.le]
  rcases le_total m v with mv|vm
  · exact le_add_of_le_of_nonneg
      ((shapeJ.mono L m v hn.le (add_nonneg v0 w0) mv hv.2).trans
        (J_order (by linarith only [h]) hq hv)) k
  rcases le_total (1/2) v with l|l
  · have g : m-v ≤ e*(1-v) := by
      unfold m
      linarith only [mul_le_mul_of_nonneg_left hw.2 he.le]
    exact le_add_of_le_of_nonneg (cut_big hl hq h cut hv l vm m1 g) k
  · have g : m-v ≤ e*w := by unfold m; linarith only [mul_nonneg he.le hv.1]
    have j : m ≤ 51/100 := by
      have z := (mul_le_of_le_one_right he.le hw.2).trans e1
      calc
        m ≤ v+e*w := by linarith only [g]
        _ ≤ 1/2+1/4096 := add_le_add l z
        _ ≤ 51/100 := by norm_num
    exact cut_small hn hq hr h he.le b (by rw [div_mul_cancel₀ _ hr.ne'])
      (small_er hn he cut hrate) hv hw l vm j g

theorem cut_split (hp : 0 < p) (hu : p < 1/2) (hd : 0 < d) (dd : d < 1)
    (h : 2048*(1-d)*(1+rate p)^3 ≤ 1) : Split J p d := by
  obtain ⟨hq,hr,eq,er⟩ := split_logs hp hu hd dd
  have hl := (big_L hp hu).le
  let e := (1-d)/2
  have he : 0 < e := half_pos (sub_pos.mpr dd)
  have c : 4096*e*(1+rate p)^3 ≤ 1 := by unfold e; linarith only [h]
  have y := cut_size (logTwo_pos.trans_le hl) he.le c
  have a : 3/4 ≤ d := by unfold e at y; linarith only [y]
  obtain ⟨u,v⟩ := cut_payment hl ⟨hd.le,dd.le⟩ a
  refine ⟨1,e/rate (p*(1-d)),zero_le_one,by positivity,?_,?_⟩
  · rw [div_mul_cancel₀ _ hr.ne']
    unfold e
    linarith only [u,eq]
  · intro x z hx hz _
    rw [show (1+d)/2 = 1-e by unfold e; ring, one_mul]
    exact cut_compare hl hq hr (by linarith only [v,eq]) he c
      (by rw [show 2*e = 1-d by unfold e; ring]; exact er) hx hz

end Argument.Pole
end

noncomputable section
open Set Filter Topology
namespace Argument.Pole

noncomputable def TestAt (L q r p e a b m : ℝ) : Prop :=
  ∃ g h y z : ℝ, Supports (J q) m g y ∧ Supports (J r) m h z ∧
    0 ≤ a*e*g-b*p*h ∧ 0 < a*e^2*g+b*p^2*z ∧
    (m*(a*e*g-b*p*h))^2 ≤ (a*J q m+b*J r m-J L m)*(a*e^2*g+b*p^2*z)

theorem from_tests {p d a b : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1)
    (lt : d < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pay : J (rate p) d + a * rate (p*(1+d)) + b * rate (p*(1-d)) ≤ rate p)
    (tests : ∀ m ∈ Set.Ioc (0:ℝ) d, TestAt (rate p) (rate (p*(1+d)))
      (rate (p*(1-d))) ((1+d)/2) ((1-d)/2) a b m) : Split J p d := by
  refine ⟨a,b,ha,hb,pay,?_⟩
  intro v w hv hw h
  have x : 0 ≤ (1+d)/2 := by linarith only [hd.1]
  have y : 0 ≤ (1-d)/2 := by linarith only [hd.2]
  let m := (1+d)/2*v+(1-d)/2*w
  have m0 : 0 ≤ m := add_nonneg (mul_nonneg x hv.1) (mul_nonneg y hw.1)
  rcases m0.eq_or_lt with t|t
  · have v0 : v = 0 := by
      have u := mul_nonneg y hw.1
      have pv : 0 < (1+d)/2 := by linarith only [hd.1]
      apply le_antisymm _ hv.1
      apply nonpos_of_mul_nonpos_right _ pv
      unfold m at t
      linarith only [t,u]
    have e0 : (1-d)/2*w = 0 := by
      unfold m at t
      rw [v0,mul_zero,zero_add] at t
      exact t.symm
    have w0 := (mul_eq_zero.mp e0).resolve_left (by
      apply ne_of_gt
      exact div_pos (sub_pos.mpr lt) (by norm_num))
    simp [v0,w0,Jzero]
  · obtain ⟨g,u,i,z,sv,sw,r,s,k⟩ := tests m ⟨t,h⟩
    exact combine_supports sv sw hw hv ha hb x (by ring) rfl m0 r s k

end Argument.Pole
end
