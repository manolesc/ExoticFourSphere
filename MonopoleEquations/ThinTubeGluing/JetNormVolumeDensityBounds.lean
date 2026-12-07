import MonopoleEquations.ThinTubeGluing.GluedKernelCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace KernelCoverL2Bound
open GluedKernelCutoff

theorem jetNormSq_one {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq 1 f x = ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 := by
  simp [jetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]

theorem jetNormSq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem exists_norm_le_of_isCompact {A : Type} [NormedAddCommGroup A] {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → A}
    (hf : Continuous f) : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩

theorem sq_norm_sub_infinitesimalGaugeAction_le_jetNormSq (e : Frame) (zc : RealFourSpace → FieldSpace) (Λ : RealFourSpace → FieldSpace →L[ℝ] GaugeAlgebra) {K : Set RealFourSpace} (hK : IsCompact K)
    (he : Continuous e) (hzc : Continuous zc) (hΛ : ContDiff ℝ ∞ Λ) :
    ∃ C, 0 ≤ C ∧ ∀ (f : RealFourSpace → FieldSpace) (x : RealFourSpace), x ∈ K → DifferentiableAt ℝ f x →
      ‖f x - infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖ ^ 2 ≤ C * jetNormSq 1 f x := by
  obtain ⟨Me, hMe0, hMe⟩ := exists_norm_le_of_isCompact hK he
  obtain ⟨Mz, hMz0, hMz⟩ := exists_norm_le_of_isCompact hK hzc
  obtain ⟨ML, hML0, hML⟩ := exists_norm_le_of_isCompact hK hΛ.continuous
  obtain ⟨MD, hMD0, hMD⟩ := exists_norm_le_of_isCompact hK (hΛ.continuous_fderiv (by simp))
  set C1 := Me * (MD + ML) + ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ * Mz * ML with hC1
  set C2 := ‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ML * Mz with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  refine ⟨2 + 16 * C1 ^ 2 + 2 * C2 ^ 2, by positivity, fun f x hx hf => ?_⟩
  rw [jetNormSq_one]
  set a := ‖f x‖ with ha
  set b := ‖fderiv ℝ f x‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hΛx : DifferentiableAt ℝ Λ x := hΛ.differentiable (by simp) x
  have hξx : ‖Λ x (f x)‖ ≤ ML * a := ((Λ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hML x hx) ha0)
  have hdξ : ‖fderiv ℝ (fun u => Λ u (f u)) x‖ ≤ ML * b + MD * a := by
    rw [fderiv_clm_apply hΛx hf]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((Λ x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hML x hx) hb0)
    · refine ((fderiv ℝ Λ x).flip.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right (hMD x hx) ha0
  have hA : ∀ i, ‖(potentialPart zc x) i‖ ≤ Mz := fun i =>
    (PiLp.norm_apply_le _ i).trans ((GluedKernelCutoff.norm_directSum_fst_le _).trans (hMz x hx))
  have hvec : ∀ i, ‖e.basisVector i x‖ ≤ Me := fun i => by
    refine ((e x).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]; exact hMe x hx
  have hcovi : ∀ i, ‖covariantDerivAlong e (adjointConnection (potentialPart zc)) i (fun u => Λ u (f u)) x‖ ≤ C1 * (a + b) := fun i => by
    simp only [covariantDerivAlong, Frame.directionalDeriv, adjointConnection]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderiv ℝ (fun u => Λ u (f u)) x (e.basisVector i x)‖ ≤ (ML * b + MD * a) * Me :=
      ((fderiv ℝ _ x).le_opNorm _).trans (mul_le_mul hdξ (hvec i) (norm_nonneg _) (by positivity))
    have h2 : ‖InfinitesimalGaugeAlgebra.bracket ((potentialPart zc) x i) (Λ x (f x))‖ ≤ ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ * Mz * (ML * a) := by
      refine ((InfinitesimalGaugeAlgebra.bracket ((potentialPart zc) x i)).le_opNorm _).trans ?_
      refine mul_le_mul ((InfinitesimalGaugeAlgebra.bracket.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hA i) (norm_nonneg _))) hξx
        (norm_nonneg _) (by positivity)
    have : (ML * b + MD * a) * Me + ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ * Mz * (ML * a) ≤ C1 * (a + b) := by
      rw [hC1]; nlinarith [mul_nonneg hMe0 hb0, mul_nonneg hMe0 ha0, mul_nonneg (mul_nonneg hMe0 hML0) ha0,
        mul_nonneg (mul_nonneg hMe0 hMD0) hb0, mul_nonneg (mul_nonneg (norm_nonneg (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)) hMz0) (mul_nonneg hML0 hb0)]
    linarith
  have hcov : ‖covariantDeriv e (adjointConnection (potentialPart zc)) (fun u => Λ u (f u)) x‖ ^ 2 ≤ 8 * C1 ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [covariantDeriv, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.toLp_apply]
    calc ∑ i, ‖covariantDerivAlong e (adjointConnection (potentialPart zc)) i (fun u => Λ u (f u)) x‖ ^ 2 ≤ ∑ _i : Fin 4, (C1 * (a + b)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcovi i) 2
      _ = 4 * (C1 * (a + b)) ^ 2 := by simp
      _ ≤ 8 * C1 ^ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b), sq_nonneg C1]
  have hrho : ‖bifundamentalDoubletFirstRep.infinitesimalAction (Λ x (f x)) (zc x).snd‖ ≤ C2 * a := by
    refine ((bifundamentalDoubletFirstRep.infinitesimalAction (Λ x (f x))).le_opNorm _).trans ?_
    refine (mul_le_mul ((bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm _).trans (mul_le_mul_of_nonneg_left hξx (norm_nonneg _)))
      ((GluedKernelCutoff.norm_directSum_snd_le _).trans (hMz x hx)) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hC2]; ring
  have hinf : ‖infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖ ^ 2 ≤ 8 * C1 ^ 2 * (a ^ 2 + b ^ 2) + C2 ^ 2 * a ^ 2 := by
    have hn : ‖infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖ ^ 2 = ‖covariantDeriv e (adjointConnection (potentialPart zc)) (fun u => Λ u (f u)) x‖ ^ 2 +
        ‖bifundamentalDoubletFirstRep.infinitesimalAction (Λ x (f x)) (zc x).snd‖ ^ 2 := by
      rw [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.prod_norm_sq_eq_of_L2]
      simp [spinorPart]
    have : ‖bifundamentalDoubletFirstRep.infinitesimalAction (Λ x (f x)) (zc x).snd‖ ^ 2 ≤ (C2 * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrho 2
    rw [hn]; nlinarith [hcov]
  have h3 : ‖f x - infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖ ^ 2 ≤ 2 * a ^ 2 + 2 * ‖infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖ ^ 2 := by
    have := norm_sub_le (f x) (infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x)
    nlinarith [norm_nonneg (f x - infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x), norm_nonneg (infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x),
      sq_nonneg (a - ‖infinitesimalGaugeAction e zc (fun u => Λ u (f u)) x‖)]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg C2, mul_nonneg (sq_nonneg C2) (sq_nonneg b)]

theorem infinitesimalGaugeAction_congr (e : Frame) {c c' : RealFourSpace → FieldSpace} (ξ : RealFourSpace → GaugeAlgebra) {x : RealFourSpace} (h : c x = c' x) :
    infinitesimalGaugeAction e c ξ x = infinitesimalGaugeAction e c' ξ x := by
  simp only [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, adjointConnection, potentialPart, spinorPart, h]

theorem continuous_volumeDensity_complexCoord [Fact CoverCoordinateDeckProperties] : Continuous (fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x)) := (Fact.out : CoverCoordinateDeckProperties).2.2.1

theorem volumeDensity_complexCoord_pos [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := ((Fact.out : CoverCoordinateDeckProperties).2.1 x).2

theorem exists_volumeDensity_le_of_isCompact [Fact CoverCoordinateDeckProperties] {K : Set RealFourSpace} (hK : IsCompact K) : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact hK continuous_volumeDensity_complexCoord
  exact ⟨M, hM0, fun x hx => (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM x hx)⟩

theorem exists_le_mul_volumeDensity_of_isCompact [Fact CoverCoordinateDeckProperties] {K : Set RealFourSpace} (hK : IsCompact K) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ M * (t * branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompact hK (continuous_volumeDensity_complexCoord.inv₀ fun x => (volumeDensity_complexCoord_pos x).ne')
  refine ⟨M, hM0, fun x hx t ht => ?_⟩
  have hv := volumeDensity_complexCoord_pos x
  have h1 : (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM x hx)
  have h2 : t = (t * branchedCoverMetric.volumeDensity (planeComplexCoord x)) * (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ := by field_simp
  calc t = (t * branchedCoverMetric.volumeDensity (planeComplexCoord x)) * (branchedCoverMetric.volumeDensity (planeComplexCoord x))⁻¹ := h2
    _ ≤ (t * branchedCoverMetric.volumeDensity (planeComplexCoord x)) * M := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * (t * branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by ring

end KernelCoverL2Bound
end MonopoleEquations
