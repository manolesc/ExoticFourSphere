import MonopoleEquations.ThinTubeGluing.BalancedGaugeSlice
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem jetCalculus_properties : LocalJetEstimates := @Fact.out LocalJetEstimates inferInstance

theorem integralJetNormSq_mono_of_finiteDimensional {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ k m, k ≤ m → integralJetNormSq K k f ≤ integralJetNormSq K m f := by
  intro k m hkm
  induction hkm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans ((jetCalculus_properties W W W K U _ hK hU hKU).2.2.2.2 f f hf hf).2.2.2.2

theorem jetNormSq_zero_eq_norm_sq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (x : RealFourSpace) :
    jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem norm_sq_eq_norm_fst_sq_add_norm_snd_sq (v : FieldSpace) : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v

theorem integralJetNormSq_zero_le_mixedIntegralJetNormSq [Fact CoverCoordinateDeckProperties] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f U) : integralJetNormSq K 0 f ≤ DeckPeriodicTubeSolutions.mixedIntegralJetNormSq K 8 f := by
  have hA : ContDiffOn ℝ ∞ (potentialPart f) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf
  have hΦ : ContDiffOn ℝ ∞ (spinorPart f) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hf
  have i1 : IntegrableOn (fun x => ‖(potentialPart f) x‖ ^ 2) K :=
    ((hA.continuousOn.mono hKU).norm.pow 2).integrableOn_compact hK
  have i2 : IntegrableOn (fun x => ‖(spinorPart f) x‖ ^ 2) K :=
    ((hΦ.continuousOn.mono hKU).norm.pow 2).integrableOn_compact hK
  have e : integralJetNormSq K 0 f = integralJetNormSq K 0 (potentialPart f) + integralJetNormSq K 0 (spinorPart f) := by
    simp only [integralJetNormSq, jetNormSq_zero_eq_norm_sq]
    rw [← integral_add i1 i2]
    congr 1; funext x; exact norm_sq_eq_norm_fst_sq_add_norm_snd_sq (f x)
  rw [e]
  unfold DeckPeriodicTubeSolutions.mixedIntegralJetNormSq
  exact add_le_add (integralJetNormSq_mono_of_finiteDimensional hK hU hKU hA 0 8 (by norm_num)) (integralJetNormSq_mono_of_finiteDimensional hK hU hKU hΦ 0 9 (by norm_num))

theorem continuous_volumeDensity_complexCoord [Fact CoverCoordinateDeckProperties] : Continuous (fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  obtain ⟨-, -, h3, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact h3

theorem exists_volumeDensity_complexCoord_le_of_isCompact [Fact CoverCoordinateDeckProperties] {K : Set RealFourSpace} (hK : IsCompact K) : ∃ V, 0 ≤ V ∧ ∀ x ∈ K, branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ V := by
  obtain ⟨V, hV⟩ := hK.exists_bound_of_continuousOn continuous_volumeDensity_complexCoord.continuousOn
  exact ⟨max V 0, le_max_right _ _, fun x hx => (le_abs_self _).trans ((hV x hx).trans (le_max_left _ _))⟩

theorem exists_normalizedIntegral_le_mixedIntegralJetNormSq [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] (R : ℝ) : ∃ Vm, 0 ≤ Vm ∧ ∀ (L : DeckLattice) (ρ : ℝ) (f : RealFourSpace → FieldSpace),
    R + 3 < ρ → L.mesh ≤ 1 / 10 → ContDiffOn ℝ ∞ f (tube ρ) → IsDeckInvariant L ρ (fun x => ‖f x‖ ^ 2) →
    L.normalizedIntegral 0 (R + 3) (fun x => ‖f x‖ ^ 2) ≤ Vm * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 f := by
  obtain ⟨V, hVnonneg, hV⟩ := exists_volumeDensity_complexCoord_le_of_isCompact (isCompact_box 1 (R + 3))
  refine ⟨V, hVnonneg, fun L ρ f hρ hm hf hD => ?_⟩
  have hbT : box 1 (R + 3) ⊆ tube ρ := box_subset_tube_of_lt hρ
  have hcont : ContinuousOn (fun x => ‖f x‖ ^ 2) (tube ρ) := hf.continuousOn.norm.pow 2
  have hP := (Fact.out : NormalizedIntegralProperties) L ρ (fun x => ‖f x‖ ^ 2) hcont (fun _ _ => sq_nonneg _) 0 (R + 3) hρ
  have h1 := (hP.2.2.2.2.2.2.1 hD hm 1 le_rfl (by norm_num)).1
  have hK := isCompact_box 1 (R + 3)
  have hKA := isCompact_annularBox 1 0 (R + 3)
  have hAsub : annularBox 1 0 (R + 3) ⊆ box 1 (R + 3) := annularBox_subset_box
  have hcK : ContinuousOn (fun x => ‖f x‖ ^ 2) (box 1 (R + 3)) := hcont.mono hbT
  have i1 : IntegrableOn (fun x => ‖f x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (annularBox 1 0 (R + 3)) :=
    ((hcK.mono hAsub).mul continuous_volumeDensity_complexCoord.continuousOn).integrableOn_compact hKA
  have i2 : IntegrableOn (fun x => V * ‖f x‖ ^ 2) (box 1 (R + 3)) :=
    (continuousOn_const.mul hcK).integrableOn_compact hK
  have h2 : (∫ x in annularBox 1 0 (R + 3), ‖f x‖ ^ 2 * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ ∫ x in annularBox 1 0 (R + 3), V * ‖f x‖ ^ 2 :=
    setIntegral_mono_on i1 (i2.mono_set hAsub) hKA.isClosed.measurableSet fun x hx => by
      rw [mul_comm V]; exact mul_le_mul_of_nonneg_left (hV x (hAsub hx)) (sq_nonneg _)
  have h3 : (∫ x in annularBox 1 0 (R + 3), V * ‖f x‖ ^ 2) ≤ ∫ x in box 1 (R + 3), V * ‖f x‖ ^ 2 :=
    setIntegral_mono_set i2 (Eventually.of_forall fun x => mul_nonneg hVnonneg (sq_nonneg _))
      (Eventually.of_forall hAsub)
  have h4 : (∫ x in box 1 (R + 3), V * ‖f x‖ ^ 2) = V * integralJetNormSq (box 1 (R + 3)) 0 f := by
    rw [integral_const_mul]; simp only [integralJetNormSq, jetNormSq_zero_eq_norm_sq]
  have h5 := integralJetNormSq_zero_le_mixedIntegralJetNormSq hK (isOpen_tube ρ) hbT hf
  calc L.normalizedIntegral 0 (R + 3) (fun x => ‖f x‖ ^ 2) ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ V * DeckPeriodicTubeSolutions.mixedIntegralJetNormSq (box 1 (R + 3)) 8 f := mul_le_mul_of_nonneg_left h5 hVnonneg

end TubeModelComparison
end MonopoleEquations
