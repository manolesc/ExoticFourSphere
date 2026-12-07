import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ReflectionChartSections
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ReflectionDegreeNegation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open ReflectionDegreeFlip

theorem existsOppositeOrientationRealization_holds [Fact DegreeNaturalityUnderIso] [Fact DegreeWellDefined] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom]
    [Fact SignFiniteRankEqDetSign] [Fact RealizationPerturbationAdmissible] [Fact HasSmoothSectionCalculus] [Fact BundleCocyclesOrthogonal] : ExistsOppositeOrientationRealization := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B hX hV 𝒟 J ℛ
  have hκ : B.equationCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.1
  obtain ⟨p⟩ := hX
  have hp : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
  have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart (𝒜.chartIndex p)).map_source hp
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨s0, hs0⟩ := exists_smoothSections_apply_eq (@Fact.out HasSmoothSectionCalculus _) (𝒟.metric 0).frameGeometry hκ (𝒜.chartIndex p) hx
    (WithLp.toLp 2 ((0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)), v) : EquationFibre r s V)
  have hs0' : s0 ≠ 0 := fun h0 => hv (by
    have := congrArg (fun w : EquationFibre r s V => w.snd) hs0
    rw [h0] at this
    simpa using this.symm)
  set y0 : (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7) × RealCoordinateSpace 0 := ((ℛ.scaledSystem.equationScale.toCompletedLevel 7 s0, 0), 0) with hy0def
  have hy0 : y0 ≠ 0 := fun h0 => toCompletedLevel_ne_zero ℛ.scaledSystem.equationScale 7 hs0' (by
    have := congrArg (fun z : (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7) × RealCoordinateSpace 0 => z.1.1) h0
    simpa [y0] using this)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ y0 (norm_ne_zero_iff.2 hy0)
  set φ : (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7) × RealCoordinateSpace 0 →L[ℝ] ℝ := ‖y0‖⁻¹ • g with hφdef
  have hφ : φ y0 = 1 := by
    have : ‖y0‖ ≠ 0 := norm_ne_zero_iff.2 hy0
    simp [φ, hg, this]
  have hρI := isInvertible_reflection hφ
  have hfin := isFiniteRank_reflection_sub_one φ y0
  have hgd := isOrientedIndexZero_comp_of_isFiniteRank ℛ.gaugeSystem (Fact.out : RelativeSignCalculus) (Fact.out : ApproximableIsClosedIdeal) hρI hfin ℛ.isOrientedIndexZero
  refine ⟨OrientedCompletedRealization.mk ℛ.scaledSystem ℛ.isGeometric ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion _ hgd, ?_⟩
  intro N O t n _ hN hO hn
  have hgood : (ℛ.perturbedSystem N O).IsOrientedIndexZero ℛ.referenceOperator :=
    (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.2
  exact hasDeg_comp_neg_of_compactPerturbationSign_eq_neg_one (ℛ.perturbedSystem N O) (Fact.out : DegreeNaturalityUnderIso) (Fact.out : DegreeWellDefined) (Fact.out : RelativeSignCalculus)
    (Fact.out : ApproximableIsClosedIdeal) (Fact.out : SignIsLocallyConstantHom) hρI hfin (compactPerturbationSign_reflection (Fact.out : SignFiniteRankEqDetSign) hφ) hgood t n hn

instance instFactRealizationSignFlip
    [Fact DegreeNaturalityUnderIso] [Fact DegreeWellDefined] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom]
    [Fact SignFiniteRankEqDetSign] [Fact RealizationPerturbationAdmissible] [Fact HasSmoothSectionCalculus] [Fact BundleCocyclesOrthogonal] : Fact ExistsOppositeOrientationRealization := ⟨existsOppositeOrientationRealization_holds⟩
end MonopoleEquations
