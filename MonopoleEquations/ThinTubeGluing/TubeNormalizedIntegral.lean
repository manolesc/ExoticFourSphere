import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem jetNormSq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem integralJetNormSq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (f : RealFourSpace → A) :
    integralJetNormSq K 0 f = ∫ x in K, ‖f x‖ ^ 2 := by
  simp only [integralJetNormSq, jetNormSq_zero]

theorem exists_volumeDensity_bounds_of_isCompact (hC : CoverCoordinateDeckProperties) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ M, 0 < M ∧ ∀ x ∈ K, branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ M ∧ 1 ≤ M * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, hv, hvc, -⟩ := hC
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hvc.continuousOn
  have hic : Continuous fun x => (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ := hvc.inv₀ fun x => ((hv x).2).ne'
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hic.continuousOn
  refine ⟨max (max M1 M₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ⟨?_, ?_⟩⟩
  · have := hM1 x hx
    rw [Real.norm_of_nonneg (hv x).2.le] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hp := (hv x).2
    have := hM₂ x hx
    rw [Real.norm_of_nonneg (inv_nonneg.2 hp.le)] at this
    have h2 : (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ ≤ max (max M1 M₂) 1 :=
      this.trans ((le_max_right _ _).trans (le_max_left _ _))
    calc (1 : ℝ) = (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hp.le

theorem exists_setIntegral_comparable_weighted_of_isCompact (hC : CoverCoordinateDeckProperties) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ M, 0 < M ∧ ∀ u : RealFourSpace → ℝ, ContinuousOn u K → (∀ x ∈ K, 0 ≤ u x) →
      (∫ x in K, u x) ≤ M * (∫ x in K, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
      (∫ x in K, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ M * ∫ x in K, u x := by
  obtain ⟨M, hM, hb⟩ := exists_volumeDensity_bounds_of_isCompact hC hK
  have hvc : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := hC.2.2.1
  refine ⟨M, hM, fun u hu h0 => ⟨?_, ?_⟩⟩
  · rw [← integral_const_mul]
    refine setIntegral_mono_on (hu.integrableOn_compact hK)
      (((hu.mul hvc.continuousOn).integrableOn_compact hK).const_mul M) hK.measurableSet fun x hx => ?_
    have := (hb x hx).2
    nlinarith [h0 x hx]
  · rw [← integral_const_mul]
    refine setIntegral_mono_on ((hu.mul hvc.continuousOn).integrableOn_compact hK)
      ((hu.integrableOn_compact hK).const_mul M) hK.measurableSet fun x hx => ?_
    have := (hb x hx).1
    nlinarith [h0 x hx]

theorem normalizedIntegral_zero_of_nonpos (L : DeckLattice) (u : RealFourSpace → ℝ) {R : ℝ} (hR : R ≤ 0) : L.normalizedIntegral 0 R u = 0 := by
  unfold DeckLattice.normalizedIntegral
  have : L.fundamentalCell ∩ {x | 0 ≤ threeHalvesRadius x ∧ threeHalvesRadius x < R} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    linarith
  rw [this]
  simp

theorem normalizedIntegral_le_of_le (hP : NormalizedIntegralProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ))
    (h0 : ∀ x ∈ tube ρ, 0 ≤ u x) {R J : ℝ} (hRJ : R ≤ J) (hJ : J < ρ) :
    L.normalizedIntegral 0 R u ≤ L.normalizedIntegral 0 J u := by
  obtain ⟨hJn, -, hadd, -⟩ := hP L ρ u hu h0 0 J hJ
  rcases le_or_gt R 0 with hR | hR
  · rw [normalizedIntegral_zero_of_nonpos L u hR]; exact hJn
  · obtain ⟨h1, -⟩ := hP L ρ u hu h0 R J hJ
    rw [hadd R hR.le hRJ]
    linarith

theorem normalizedIntegral_congr (hP : NormalizedIntegralProperties) {L : DeckLattice} {ρ : ℝ} {u u' : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ))
    (h0 : ∀ x ∈ tube ρ, 0 ≤ u x) (hu' : ContinuousOn u' (tube ρ)) (h0' : ∀ x ∈ tube ρ, 0 ≤ u' x)
    (he : ∀ x ∈ tube ρ, u x = u' x) {ρ₁ ρ₂ : ℝ} (h : ρ₂ < ρ) : L.normalizedIntegral ρ₁ ρ₂ u = L.normalizedIntegral ρ₁ ρ₂ u' :=
  le_antisymm ((hP L ρ u hu h0 ρ₁ ρ₂ h).2.2.2.1 u' hu' fun x _ hx => (he x (lt_trans hx h)).le)
    ((hP L ρ u' hu' h0' ρ₁ ρ₂ h).2.2.2.1 u hu fun x _ hx => (he x (lt_trans hx h)).ge)

theorem normalizedIntegral_const_mul (hP : NormalizedIntegralProperties) {L : DeckLattice} {ρ : ℝ} {u : RealFourSpace → ℝ} (hu : ContinuousOn u (tube ρ))
    (h0 : ∀ x ∈ tube ρ, 0 ≤ u x) (c : ℝ) {ρ₁ ρ₂ : ℝ} (h : ρ₂ < ρ) :
    L.normalizedIntegral ρ₁ ρ₂ (fun x => c * u x) = c * L.normalizedIntegral ρ₁ ρ₂ u := by
  have := (hP L ρ u hu h0 ρ₁ ρ₂ h).2.2.2.2.1 (fun _ => 0) c continuousOn_const
  simp only [add_zero] at this
  rw [this]
  simp [DeckLattice.normalizedIntegral]

theorem exists_setIntegral_le_mul_normalizedIntegral (hC : CoverCoordinateDeckProperties) (hP : NormalizedIntegralProperties) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ C R, 0 ≤ C ∧ 0 ≤ R ∧ (∀ x ∈ K, threeHalvesRadius x ≤ R) ∧ ∀ (L : DeckLattice) (ρ : ℝ) (u : RealFourSpace → ℝ), R < ρ →
      L.mesh ≤ 1 → ContinuousOn u (tube ρ) → (∀ x ∈ tube ρ, 0 ≤ u x) → IsDeckInvariant L ρ u →
      (∫ x in K, u x) ≤ C * L.normalizedIntegral 0 R u := by
  have hvc : Continuous fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x) := hC.2.2.1
  have hsc : Continuous threeHalvesRadius := hC.2.2.2.1
  have hs0 : ∀ x, 0 ≤ threeHalvesRadius x := fun x => (hC.2.2.2.2.2.1 x).2.1
  have hbA := hC.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨M, hM, hMcmp⟩ := exists_setIntegral_comparable_weighted_of_isCompact hC hK
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn (s := K))
  obtain ⟨R', hR'⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
  set A := max r 1 with hA
  set R := max R' 0 with hR
  have hA1 : 1 ≤ A := le_max_right _ _
  have hxK : ∀ x ∈ K, |x 1| ≤ A ∧ |x 3| ≤ A ∧ 0 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ R := by
    intro x hx
    have h1 : ‖x‖ ≤ A := (hr x hx).trans (le_max_left _ _)
    refine ⟨?_, ?_, hs0 x, ?_⟩
    · have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      linarith
    · have := PiLp.norm_apply_le x 3
      rw [Real.norm_eq_abs] at this
      linarith
    · have := hR' x hx
      rw [Real.norm_of_nonneg (hs0 x)] at this
      exact this.trans (le_max_left _ _)
  refine ⟨M * (4 * (A + 1) * (A + 1)), R, by positivity, le_max_right _ _,
    fun x hx => (hxK x hx).2.2.2, fun L ρ u hRρ hm hu h0 hD => ?_⟩
  have hsub : annularBox A 0 R ⊆ tube ρ := fun x hx => lt_of_le_of_lt hx.2.2.2 hRρ
  have hcB : IsCompact (annularBox A 0 R) := (hbA A 0 R).1
  have hKB : K ⊆ annularBox A 0 R := fun x hx => hxK x hx
  have hKT : K ⊆ tube ρ := hKB.trans hsub
  have hP' := (hP L ρ u hu h0 0 R hRρ).2.2.2.2.2.2.2 hD 0 0 A A (by positivity) (by positivity)
  simp only [sub_zero] at hP'
  change (∫ x in annularBox A 0 R, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ _ at hP'
  have hn0 : 0 ≤ L.normalizedIntegral 0 R u := (hP L ρ u hu h0 0 R hRρ).1
  have huv : ContinuousOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (annularBox A 0 R) :=
    (hu.mono hsub).mul hvc.continuousOn
  have h2 : (∫ x in K, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ ∫ x in annularBox A 0 R, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
    refine setIntegral_mono_set (huv.integrableOn_compact hcB) ?_ hKB.eventuallyLE
    refine ae_restrict_of_forall_mem hcB.measurableSet fun x hx => ?_
    exact mul_nonneg (h0 x (hsub hx)) (hC.2.1 x).2.le
  have h3 : (A + L.mesh) * (A + L.mesh) ≤ (A + 1) * (A + 1) := by
    have : 0 ≤ L.mesh := (hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.1.le
    nlinarith
  calc (∫ x in K, u x) ≤ M * ∫ x in K, u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) :=
        ((hMcmp u (hu.mono hKT) fun x hx => h0 x (hKT hx)).1)
    _ ≤ M * (4 * (A + L.mesh) * (A + L.mesh) * L.normalizedIntegral 0 R u) :=
        mul_le_mul_of_nonneg_left (h2.trans hP') hM.le
    _ ≤ _ := by
        have h4 := mul_le_mul_of_nonneg_right h3 hn0
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 4 * M)
        nlinarith [h5]

theorem setIntegral_comp_le_of_mapsTo (T : RealFourSpace → RealFourSpace) (hT : Isometry T) (hTm : MeasurePreserving T volume volume)
    {B K' : Set RealFourSpace} (hB : MeasurableSet B) (hK' : IsCompact K') (f : RealFourSpace → ℝ) (hf : ContinuousOn f K')
    (hf0 : ∀ x ∈ K', 0 ≤ f x) (hmap : MapsTo T B K') :
    (∫ x in B, f (T x)) ≤ ∫ x in K', f x := by
  set H := K'.indicator f with hH
  have hHi : Integrable H := (integrable_indicator_iff hK'.measurableSet).2 (hf.integrableOn_compact hK')
  have hemb : MeasurableEmbedding T := hT.continuous.measurableEmbedding hT.injective
  have hH0 : ∀ y, 0 ≤ H y := fun y => indicator_nonneg hf0 y
  have h1 : (∫ x in B, f (T x)) = ∫ x in B, H (T x) :=
    setIntegral_congr_fun hB fun x hx => by simp [hH, indicator_of_mem (hmap hx)]
  rw [h1]
  calc (∫ x in B, H (T x)) ≤ ∫ x, H (T x) :=
        setIntegral_le_integral ((hTm.integrable_comp_emb hemb).2 hHi) (ae_of_all _ fun x => hH0 _)
    _ = ∫ y, H y := hTm.integral_comp hemb H
    _ = ∫ x in K', f x := integral_indicator hK'.measurableSet

end PeriodicTubeKernelCompactness
end MonopoleEquations
