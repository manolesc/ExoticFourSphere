import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates

open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

def spatialFDeriv {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (H : ℝ × RealFourSpace → Z) (p : ℝ × RealFourSpace) :
    RealFourSpace →L[ℝ] Z :=
  (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ RealFourSpace)

def partialDerivTime {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (H : ℝ × RealFourSpace → Z) (p : ℝ × RealFourSpace) : Z :=
  fderiv ℝ H p (1, 0)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set RealFourSpace} {H : ℝ × RealFourSpace → Z}

theorem isOpen_univ_prod (hU : IsOpen U) : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU

theorem hasFDerivAt_of_contDiffOn_univ_prod (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) {p : ℝ × RealFourSpace} (hp : p ∈ univ ×ˢ U) :
    HasFDerivAt H (fderiv ℝ H p) p :=
  ((hH.differentiableOn (by simp)) p hp).differentiableAt ((isOpen_univ_prod hU).mem_nhds hp) |>.hasFDerivAt

theorem hasFDerivAt_spatialFDeriv (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) {s : ℝ} {x : RealFourSpace}
    (hx : x ∈ U) : HasFDerivAt (fun y => H (s, y)) (spatialFDeriv H (s, x)) x :=
  (hasFDerivAt_of_contDiffOn_univ_prod hU hH (p := (s, x)) ⟨mem_univ _, hx⟩).comp x (hasFDerivAt_prodMk_right s x)

theorem hasDerivAt_timeDeriv (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (s : ℝ) : HasDerivAt (fun r : ℝ => H (r, x)) (partialDerivTime H (s, x)) s := by
  have h1 := (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (hasFDerivAt_of_contDiffOn_univ_prod hU hH (p := (s, x)) ⟨mem_univ _, hx⟩).comp_hasDerivAt s h1

theorem contDiffOn_fderiv_univ_prod (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fderiv ℝ H) (univ ×ˢ U) :=
  hH.fderiv_of_isOpen (isOpen_univ_prod hU) (by simp)

theorem contDiffOn_spatialFDeriv (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (spatialFDeriv H) (univ ×ˢ U) :=
  (contDiffOn_fderiv_univ_prod hU hH).clm_comp contDiffOn_const

theorem contDiffOn_timeDeriv (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (partialDerivTime H) (univ ×ˢ U) :=
  (contDiffOn_fderiv_univ_prod hU hH).clm_apply contDiffOn_const

theorem timeDeriv_spatialFDeriv_eq (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) {p : ℝ × RealFourSpace}
    (hp : p ∈ univ ×ˢ U) : partialDerivTime (spatialFDeriv H) p = spatialFDeriv (partialDerivTime H) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) p :=
    ((contDiffOn_fderiv_univ_prod hU hH).differentiableOn (by simp) p hp).differentiableAt
      ((isOpen_univ_prod hU).mem_nhds hp)
  have hsym := (hH.contDiffAt ((isOpen_univ_prod hU).mem_nhds hp)).isSymmSndFDerivAt (n := ∞) (by simp only [minSmoothness_of_isRCLikeNormedField]; exact (show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.2 le_top))
  ext h
  have e1 : fderiv ℝ (spatialFDeriv H) p = ((ContinuousLinearMap.compL ℝ RealFourSpace (ℝ × RealFourSpace) Z).flip
      (ContinuousLinearMap.inr ℝ ℝ RealFourSpace)).comp (fderiv ℝ (fderiv ℝ H) p) := by
    unfold spatialFDeriv
    rw [fderiv_clm_comp hd (differentiableAt_const _)]
    simp
  have e2 : fderiv ℝ (partialDerivTime H) p = (fderiv ℝ (fderiv ℝ H) p).flip (1, 0) := by
    unfold partialDerivTime
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [partialDerivTime, spatialFDeriv, ContinuousLinearMap.comp_apply] at *
  rw [e1, e2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply]
  exact hsym _ _

theorem spatialFDeriv_zero_of_forall_eq_zero (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (h0 : ∀ y ∈ U, H (0, y) = 0) : spatialFDeriv H (0, x) = 0 := by
  have h1 := hasFDerivAt_spatialFDeriv hU hH (s := 0) hx
  have h2 : HasFDerivAt (fun y => H (0, y)) (0 : RealFourSpace →L[ℝ] Z) x :=
    (hasFDerivAt_const (0 : Z) x).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => h0 y hy)
  exact h1.unique h2

theorem exists_norm_iteratedFDeriv_le_mul_abs (j : ℕ) : ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (U : Set RealFourSpace)
    (H : ℝ × RealFourSpace → Z), IsOpen U → ContDiffOn ℝ ∞ H (univ ×ˢ U) → (∀ x ∈ U, H (0, x) = 0) →
    (∀ x ∈ U, partialDerivTime H (0, x) = 0) → ∀ K, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y => H (s, y)) x‖ ≤ ε * |s| := by
  induction j with
  | zero =>
    intro Z _ _ U H hU hH h0 hs0 K hK hKU ε hε
    have hc : ContinuousOn (partialDerivTime H) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (contDiffOn_timeDeriv hU hH).continuousOn.mono (prod_mono (subset_univ _) hKU)
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun s hs x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hxU := hKU hx
    have hb : ∀ r ∈ uIcc 0 s, ‖partialDerivTime H (r, x)‖ ≤ ε := by
      intro r hr
      have hr' : |r| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [uIcc_of_le h] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h]; exact hr.2
        · rw [uIcc_of_ge h] at hr; rw [abs_of_nonpos hr.2, abs_of_nonpos h]; linarith [hr.1]
      have hr1 : |r| < 1 := hr'.trans_lt (hs.trans_le (min_le_right _ _))
      have hrd : |r| < δ := hr'.trans_lt (hs.trans_le (min_le_left _ _))
      have hmem : (r, x) ∈ Icc (-1 : ℝ) 1 ×ˢ K := ⟨abs_le.1 hr1.le, hx⟩
      have hmem0 : ((0 : ℝ), x) ∈ Icc (-1 : ℝ) 1 ×ˢ K := ⟨⟨by norm_num, by norm_num⟩, hx⟩
      have hd : dist (r, x) ((0 : ℝ), x) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
        exact max_lt hrd hδ
      have := hu _ hmem _ hmem0 hd
      rw [dist_eq_norm, hs0 x hxU, sub_zero] at this
      exact this.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => H (r, x)) (fun r _ => (hasDerivAt_timeDeriv hU hH hxU r).hasDerivWithinAt) hb
      (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
    simp only [h0 x hxU, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv
  | succ j ih =>
    intro Z _ _ U H hU hH h0 hs0 K hK hKU ε hε
    have hpx := contDiffOn_spatialFDeriv hU hH
    have hpx0 : ∀ x ∈ U, spatialFDeriv H (0, x) = 0 := fun x hx => spatialFDeriv_zero_of_forall_eq_zero hU hH hx h0
    have hps0 : ∀ x ∈ U, partialDerivTime (spatialFDeriv H) (0, x) = 0 := fun x hx => by
      rw [timeDeriv_spatialFDeriv_eq hU hH ⟨mem_univ _, hx⟩]
      exact spatialFDeriv_zero_of_forall_eq_zero hU (contDiffOn_timeDeriv hU hH) hx hs0
    obtain ⟨δ, hδ, hb⟩ := ih (RealFourSpace →L[ℝ] Z) U (spatialFDeriv H) hU hpx hpx0 hps0 K hK hKU ε hε
    refine ⟨δ, hδ, fun s hs x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hev : fderiv ℝ (fun y => H (s, y)) =ᶠ[𝓝 x] fun y => spatialFDeriv H (s, y) :=
      Filter.mem_of_superset (hU.mem_nhds (hKU hx)) fun y hy => (hasFDerivAt_spatialFDeriv hU hH hy).fderiv
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact hb s hs x hx

end SuperpositionOperatorSmoothness
end MonopoleEquations
