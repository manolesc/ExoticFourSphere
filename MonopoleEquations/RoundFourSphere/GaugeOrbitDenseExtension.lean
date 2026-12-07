import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped Topology ContDiff Manifold Nat
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeOrbitIsomorphism

theorem map_exp_apply_eq_of_comp_eq_zero {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : H →L[ℝ] H) (E : H →L[ℝ] W) (o : H)
    (hT : ∀ y, E (T y) = 0) : E (NormedSpace.exp T o) = E o := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have h2 := hs.mapL (E.comp (ContinuousLinearMap.apply ℝ H o))
  have hterm : (fun n : ℕ => (E.comp (ContinuousLinearMap.apply ℝ H o)) ((n !⁻¹ : ℝ) • T ^ n)) =
      fun n => if n = 0 then E o else 0 := by
    funext n
    rcases n with _ | n
    · simp
    · simp [pow_succ', hT]
  rw [hterm] at h2
  have h3 : HasSum (fun n : ℕ => if n = 0 then E o else 0) (E o) := hasSum_ite_eq 0 (E o)
  simpa using h2.unique h3

theorem continuousLinearMap_ext_of_denseRange {H W S : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : S → H) (hι : DenseRange ι) (B1 B2 : H →L[ℝ] W)
    (h : ∀ a, B1 (ι a) = B2 (ι a)) : B1 = B2 :=
  DFunLike.coe_injective (hι.equalizer B1.continuous B2.continuous (funext h))

theorem bilinear_ext_of_denseRange {H K W S S' : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : S → H) (hι : DenseRange ι) (ι' : S' → K) (hι' : DenseRange ι') (B1 B2 : H →L[ℝ] K →L[ℝ] W)
    (h : ∀ a b, B1 (ι a) (ι' b) = B2 (ι a) (ι' b)) : B1 = B2 :=
  continuousLinearMap_ext_of_denseRange ι hι B1 B2 fun a => continuousLinearMap_ext_of_denseRange ι' hι' _ _ (h a)

theorem potential_add_apply {r s : ℕ} (v : TwoChartConnection r s) (w : Fin 2 → GaugePotential r s) (a : Fin 2) (y : RealFourSpace) :
    (v.addRoundOneForm w).roundPotentials a y = v.roundPotentials a y + w a y := by
  have hφ : roundConformalFactor y ≠ 0 := by unfold roundConformalFactor; positivity
  fin_cases a <;> simp [TwoChartConnection.roundPotentials, TwoChartConnection.addRoundOneForm, smul_add, smul_smul, hφ]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem denseRange_toCompletedLevel [Fact ContinuousExtensionProperties] {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) :
    DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {Q : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k Q) (u : S) :
    σ.continuousExtension σ' j k Q (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (Q u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 Q h u

theorem bilinearExtension_toCompletedLevel [Fact ContinuousExtensionProperties] {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] [AddCommGroup S''] [Module ℝ S''] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {i j k : ℕ} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

theorem pointEvaluation_algebraScale_toCompletedLevel [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) {m : ℕ} (hm : 4 ≤ m)
    {c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) (u : B.fibreAlgebraCocycle.smoothSections) :
    pointEvaluation 𝒮.algebraScale m c x (𝒮.algebraScale.toCompletedLevel m u) = u.1 c x :=
  ((Fact.out : PointEvaluationProperties) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.2.2.1
    𝒮.algebraScale geo.algebraScale_isEquivalent m hm).1 c x hx u

theorem pointEvaluation_infinitesimalScale_toCompletedLevel [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) {m : ℕ} (hm : 4 ≤ m)
    {c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) (u : B.adjointCocycle.smoothSections) :
    pointEvaluation 𝒮.infinitesimalScale m c x (𝒮.infinitesimalScale.toCompletedLevel m u) = u.1 c x :=
  ((Fact.out : PointEvaluationProperties) X 𝒜 (InfinitesimalGaugeAlgebra r s) B.adjointCocycle ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.2.1
    𝒮.infinitesimalScale geo.infinitesimalScale_isEquivalent m hm).1 c x hx u

variable [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties]

set_option maxHeartbeats 1600000 in
theorem pointEvaluation_algebraScale_mul (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) {m : ℕ} (hm : 7 ≤ m)
    {c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) (y z : 𝒮.algebraScale.CompletedLevel m) :
    pointEvaluation 𝒮.algebraScale m c x (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul y z) =
      (pointEvaluation 𝒮.algebraScale m c x y).mul (pointEvaluation 𝒮.algebraScale m c x z) := by
  have hW := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨Lm, hLm⟩ := hW.1
  have hB : (ContinuousLinearMap.compL ℝ _ _ _ (pointEvaluation 𝒮.algebraScale m c x)) ∘L
      (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul) = Lm.bilinearComp (pointEvaluation 𝒮.algebraScale m c x) (pointEvaluation 𝒮.algebraScale m c x) := by
    apply bilinear_ext_of_denseRange (𝒮.algebraScale.toCompletedLevel m) (denseRange_toCompletedLevel _ _) (𝒮.algebraScale.toCompletedLevel m) (denseRange_toCompletedLevel _ _)
    intro a b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.bilinearComp_apply]
    rw [bilinearExtension_toCompletedLevel (hV.mul_isTameBilinear m m hm le_rfl).1, pointEvaluation_algebraScale_toCompletedLevel hP geo (by omega) hx, pointEvaluation_algebraScale_toCompletedLevel hP geo (by omega) hx,
      pointEvaluation_algebraScale_toCompletedLevel hP geo (by omega) hx, geo.mul_apply a b c x hx, hLm]
  have := congrArg (fun B => B y z) hB
  simpa [hLm] using this

set_option maxHeartbeats 1600000 in
theorem pointEvaluation_extension_algebraInclusion (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) {m : ℕ} (hm : 7 ≤ m)
    {c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) (ξ : 𝒮.infinitesimalScale.CompletedLevel m) :
    pointEvaluation 𝒮.algebraScale m c x (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding ξ) = P.infinitesimalToFibreAlgebra (pointEvaluation 𝒮.infinitesimalScale m c x ξ) := by
  obtain ⟨Lj, hLj⟩ := ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.2.2.2.2.2.2.2.1
  have hB : (pointEvaluation 𝒮.algebraScale m c x).comp (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding) = Lj.comp (pointEvaluation 𝒮.infinitesimalScale m c x) := by
    apply continuousLinearMap_ext_of_denseRange (𝒮.infinitesimalScale.toCompletedLevel m) (denseRange_toCompletedLevel _ _)
    intro ζ
    simp only [ContinuousLinearMap.comp_apply]
    rw [continuousExtension_toCompletedLevel (hV.isBoundedLinear_generatorInclusion m), pointEvaluation_algebraScale_toCompletedLevel hP geo (by omega) hx, geo.infinitesimalInclusion_apply ζ c x hx, pointEvaluation_infinitesimalScale_toCompletedLevel hP geo (by omega) hx, hLj]
  have := congrArg (fun B => B ξ) hB
  simpa [hLj] using this

set_option maxHeartbeats 1600000 in
theorem pointEvaluation_exp_eq_one_of_eval_eq_zero (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) {m : ℕ} (hm : 7 ≤ m)
    {c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget c) (ξ : 𝒮.infinitesimalScale.CompletedLevel m) (hξ : pointEvaluation 𝒮.infinitesimalScale m c x ξ = 0) :
    pointEvaluation 𝒮.algebraScale m c x (𝒮.expLevel m (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding ξ)) = FibreAlgebra.mk 1 1 1 1 := by
  obtain ⟨Lj, hLj⟩ := ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Lm, hLm⟩ := ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP).1
  unfold ScaledGaugeSystem.expLevel
  rw [map_exp_apply_eq_of_comp_eq_zero _ _ _ ?_, pointEvaluation_algebraScale_toCompletedLevel hP geo (by omega) hx, geo.one_apply c x hx]
  intro y
  rw [pointEvaluation_algebraScale_mul hP geo hV hm hx, pointEvaluation_extension_algebraInclusion hP geo hV hm hx, hξ, ← hLj, map_zero, ← hLm, map_zero,
    ContinuousLinearMap.zero_apply]

end
end GaugeOrbitIsomorphism
end MonopoleEquations
