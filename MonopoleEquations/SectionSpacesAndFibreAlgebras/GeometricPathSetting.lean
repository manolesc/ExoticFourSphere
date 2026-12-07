import MonopoleEquations.SectionSpacesAndFibreAlgebras.BundleIsoNaturality
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalSmoothConvergence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AllNormsConvergence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {b ε δ δ' : ℝ} {𝒮 : B.ScaledSystem} {Θ : B.SectionThickening p.numWords} {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections}
  {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints}

structure GeometricPathSetting (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε δ δ' : ℝ) (𝒮 : B.ScaledSystem) (Θ : B.SectionThickening p.numWords)
    (σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections) (κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints) : Prop where
  representation_valid : P.IsQuaternionicUnitary
  atlas_star : 𝒜.HasConvexCharts
  chosen : IsGoodThickeningOnRegion 𝒟 p b ε δ
  smallRadius_pos : 0 < δ'
  smallRadius_le : δ' ≤ δ
  isGeometric : 𝒟.IsGeometric 𝒮
  isGeometricThickening : 𝒟.IsGeometricThickening p Θ
  isGeometricExtension : 𝒟.IsGeometricExtension p.extension σ κ
  mem_dom_iff : ∀ t u, (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ') ↔ (t, u) ∈ 𝒟.boundedRegion p.extension b δ'

theorem transportMetric_self (hB : GaugeEquivalentOffFinite B B) (M : ℝ → CompatibleMetric B) : LiftedPrincipalBundle.EquivalentOffFinite.metric (B := B) ⟨B, hB⟩ M = M := rfl

theorem GeometricPathSetting.innerProduct_eq_extendedInner [Fact GeometricThickeningFormulas] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (t : ℝ) (ξ ξ' : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    Θ.innerProduct t ξ ξ' = ThickeningChoice.spinorParameterInner (𝒟.metric t) (toExtendedFamily ξ) (toExtendedFamily ξ') :=
  ((Fact.out : GeometricThickeningFormulas) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric p C.chosen.isAdmissible_and_bounds.1 Θ C.isGeometricThickening t 0).2.1 ξ ξ'

theorem GeometricPathSetting.isRegularRegionPoint_iff [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (t : ℝ) (u : B.configCocycle.smoothSections)
    (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε t u ξ ↔ (t, u) ∈ 𝒟.boundedRegion p.extension b δ' ∧
      (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧ toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric ∧ (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2 := by
  have h1 := ((Fact.out : ThickenedZeroIffSolution) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion Θ C.isGeometricThickening σ κ C.isGeometricExtension t u ξ).1
  unfold ThickeningData.IsRegularRegionPoint
  rw [C.mem_dom_iff, h1, C.innerProduct_eq_extendedInner, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [h]; rfl

theorem isRegular_of_isSolution [Fact TopologicalChargeIndepConnection] (hP : P.IsQuaternionicUnitary) (hB : GaugeEquivalentOffFinite B B) {t : ℝ} {u : B.configCocycle.smoothSections}
    {ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} (h : (t, u) ∈ 𝒟.boundedRegion p.extension b δ') (hs : (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation)
    (hn : (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2) : MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (𝒟.thickenedState t u ξ) :=
  ⟨hs, fun a x hx => (h.2.2 a x hx).1, fun a x hx => (h.2.2 a x hx).2, hn,
    fun f => (Fact.out (p := TopologicalChargeIndepConnection) (𝒟.metric t) hP (𝒟.isConnection_referencePotential t) hs.isSmoothConfiguration.isConnection f).le, h.1⟩

theorem GeometricPathSetting.free_and_onto_of_isSolution [Fact TopologicalChargeIndepConnection] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B) {t : ℝ} {u : B.configCocycle.smoothSections}
    {ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} (h : (t, u) ∈ 𝒟.boundedRegion p.extension b δ') (hs : (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation)
    (hn : (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2) : (𝒟.metric t).StabilizerActsTrivially (𝒟.configuration t u.1) ∧ p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1) ∧
      (𝒟.thickenedState t u ξ).LinearizationSurjective (𝒟.metric t) (𝒟.coupling t) := by
  have ht : t ∈ Icc (-δ) (1 + δ) := ⟨by linarith [h.2.1.1, C.smallRadius_le], by linarith [h.2.1.2, C.smallRadius_le]⟩
  obtain ⟨-, h2, h3, -, h5⟩ := C.chosen.good_region _ _ (isRegular_of_isSolution C.representation_valid hB h hs hn) ht
  exact ⟨h2, h3, h5⟩

theorem GeometricPathSetting.index_add_eq_finrankSpan_of_onto [Fact ThickeningDimensionFormula] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hq : ∀ t, B.deformationPair.index (𝒟.metric t).frameGeometry = p.extension.numConstraints)
    {t : ℝ} {u : B.configCocycle.smoothSections} (h : p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1)) :
    -B.spinorPair.index (𝒟.metric 0).frameGeometry + 2 * p.numWords + p.extension.numConstraints = p.numWords + p.finrankSpan (𝒟.metric t) (𝒟.configuration t u.1) ∧
      0 < -B.spinorPair.index (𝒟.metric 0).frameGeometry + 2 * p.numWords := by
  obtain ⟨-, h2, h3, h4, h5⟩ := (Fact.out : ThickeningDimensionFormula) X 𝒜 r s V P C.representation_valid B 𝒟 p C.chosen.isAdmissible_and_bounds.1 Θ C.isGeometricThickening t u h
  have h6 := h5 0
  have h7 := hq t
  have h8 := C.chosen.isAdmissible_and_bounds.2.1
  constructor <;> omega

theorem GeometricPathSetting.exists_pos_isGoodSection_dimension [Fact ThickeningDimensionFormula] [Fact SmallSolutionRegionIsGood] [Fact TopologicalChargeIndepConnection] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution]
    (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B) (hq : ∀ t, B.deformationPair.index (𝒟.metric t).frameGeometry = p.extension.numConstraints)
    {J : Set ℝ} (hJ : Ioo (-δ') (1 + δ') ⊆ J) : ∃ k : ℕ, 0 < k ∧
    Θ.IsRegularRegion 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε J k ∧ ∀ t u ξ,
      Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε t u ξ →
      k + p.extension.numConstraints = p.numWords + p.finrankSpan (𝒟.metric t) (𝒟.configuration t u.1) := by
  have key : ∀ t u ξ, Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε t u ξ →
      p.IsBlockwiseSurjective (𝒟.metric t) (𝒟.configuration t u.1) := fun t u ξ h => by
    obtain ⟨h1, h2, -, h4⟩ := (C.isRegularRegionPoint_iff t u ξ).1 h
    exact (C.free_and_onto_of_isSolution hB h1 h2 h4).2.1
  by_cases h0 : 0 < -B.spinorPair.index (𝒟.metric 0).frameGeometry + 2 * p.numWords
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0.le
    refine ⟨k, by omega, ((Fact.out : SmallSolutionRegionIsGood) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion Θ C.isGeometricThickening σ κ
      C.isGeometricExtension b ε δ' J k hJ hk fun t u ξ h1 h2 h3 => C.free_and_onto_of_isSolution hB h1 h2 h3).1, fun t u ξ h => ?_⟩
    have := (C.index_add_eq_finrankSpan_of_onto hq (key t u ξ h)).1
    omega
  · exact ⟨1, one_pos, fun t u ξ h => absurd (C.index_add_eq_finrankSpan_of_onto hq (key t u ξ h)).2 h0,
      fun t u ξ h => absurd (C.index_add_eq_finrankSpan_of_onto hq (key t u ξ h)).2 h0⟩

section
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection k Y} {u : K.chartIndexType → Y → B.configCocycle.smoothSections}
  {ξ : K.chartIndexType → Y → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} {χ : K.chartIndexType → Y → Fin k → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}

theorem GeometricPathSetting.isRegular_of_isRegionLift [Fact TopologicalChargeIndepConnection] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B)
    (hd : ∀ t u ξ, Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε t u ξ →
      k + p.extension.numConstraints = p.numWords + p.finrankSpan (𝒟.metric t) (𝒟.configuration t u.1))
    (L : Θ.IsRegionLift 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε K u ξ χ) (i : K.chartIndexType) (y : Y)
    (hy : y ∈ (K.chart i).source) :
    MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (𝒟.thickenedState (K.time y) (u i y) (ξ i y)) ∧ (𝒟.thickenedState (K.time y) (u i y) (ξ i y)).time = K.time y ∧
    p.IsOrthonormalSolutionBasis (𝒟.metric (K.time y)) (𝒟.thickenedState (K.time y) (u i y) (ξ i y)).configuration (fun a => toExtendedFamily (χ i y a)) ∧
    k + p.extension.numConstraints = p.numWords + p.finrankSpan (𝒟.metric (K.time y)) (𝒟.thickenedState (K.time y) (u i y) (ξ i y)).configuration ∧
    ∀ j, K.localSection i y j = ThickeningChoice.spinorParameterInner (𝒟.metric (K.time y)) ((𝒟.thickenedState (K.time y) (u i y) (ξ i y)).stabilizedSection 𝒟.metric) (toExtendedFamily (χ i y j)) := by
  obtain ⟨h1, h2, h3⟩ := L.mem_region_and_isFrame i y hy
  obtain ⟨g1, g2, g3, hregFrame⟩ := (C.isRegularRegionPoint_iff _ _ _).1 h1
  refine ⟨isRegular_of_isSolution C.representation_valid hB g1 g2 hregFrame, rfl, ((Fact.out : ThickenedZeroIffSolution) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion
    Θ C.isGeometricThickening σ κ C.isGeometricExtension _ _ (ξ i y)).2.2 k _ h2, hd _ _ _ h1, fun j => ?_⟩
  rw [h3, C.innerProduct_eq_extendedInner, g3]

theorem GeometricPathSetting.negativeAction_apply_eq_act [Fact GeometricThickeningFormulas] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : B.fibreAlgebraCocycle.smoothSections}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) (ψ : B.negativeActionCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (Θ.sectionRep w ψ).1 a x = P.groupAction (g a x) (ψ.1 a x) :=
  ((Fact.out : GeometricThickeningFormulas) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric p C.chosen.isAdmissible_and_bounds.1 Θ C.isGeometricThickening 0 0).2.2.2.2.2 g w h ψ a x hx

theorem GeometricPathSetting.thickenedState_act_eqOn_gauge [Fact GeometricSystemCorrespondence] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : B.fibreAlgebraCocycle.smoothSections}
    (hg : B.IsGaugeTransformation g) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) (t : ℝ) (u : B.configCocycle.smoothSections)
    (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    (𝒟.thickenedState t (𝒮.gaugeAction t w u) (Θ.extendedGaugeAction w ξ)).EqOnTargets ((𝒟.thickenedState t u ξ).gaugeTransform 𝒟.metric g) := by
  have := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric t).2.2.2.1 g w hg h u
  exact ⟨rfl, this.1, this.2, rfl, rfl⟩

theorem GeometricPathSetting.exists_gauge_thickenedState_eqOn_of_overlap [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ)
    (L : Θ.IsRegionLift 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε K u ξ χ) (i j : K.chartIndexType) (y : Y)
    (hy : y ∈ (K.chart i).source ∩ (K.chart j).source) : ∃ h, B.IsGaugeTransformation h ∧
    (𝒟.thickenedState (K.time y) (u i y) (ξ i y)).EqOnTargets ((𝒟.thickenedState (K.time y) (u j y) (ξ j y)).gaugeTransform 𝒟.metric h) ∧ ∀ a,
      𝒜.EqOnTargets (toExtendedFamily (χ i y a)).1 (∑ c, (K.transition i j y).entry a c • ThickenedTargetSpace.gaugeTransform P h (toExtendedFamily (χ j y c))).1 ∧
      (toExtendedFamily (χ i y a)).2 = (∑ c, (K.transition i j y).entry a c • toExtendedFamily (χ j y c)).2 := by
  obtain ⟨w, hw, h1, h2, h3⟩ := L.exists_gauge_related i j y hy
  obtain ⟨g, hg, hwg⟩ := (C.isGeometric.mem_gaugeGroup_iff w).1 hw
  refine ⟨g, hg, ?_, fun a => ⟨fun a' x hx => ?_, ?_⟩⟩
  · rw [h1, h2]; exact C.thickenedState_act_eqOn_gauge hg hwg _ _ _
  · rw [h3]
    simp only [toExtendedFamily, ThickenedTargetSpace.gaugeTransform, ThickeningData.extendedGaugeAction, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, C.negativeAction_apply_eq_act hwg _ a' x hx]
  · rw [h3]
    simp only [toExtendedFamily, ThickeningData.extendedGaugeAction, Prod.snd_sum, Prod.smul_snd]
end

end ThickeningSmoothConvergence
end MonopoleEquations
