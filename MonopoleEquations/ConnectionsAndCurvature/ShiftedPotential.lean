import MonopoleEquations.ConnectionsAndCurvature.GaugeEquivalenceOffFinset
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B B' : LiftedPrincipalBundle P 𝒜} {S : Finset X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem isSmoothSection_cutoffSection [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hS : HasSameSpinTransitions B B')
    (hg : IsGaugeEquivOffFinset B B' S g) {A A1 : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (hA1 : (M.ofSameSpinTransitions hS).IsConnection A1)
    {β : 𝒜.LocalFamily ℝ} (hβs : 𝒜.IsSmooth β) (hβf : 𝒜.IsCompatible β)
    (hβ0 : ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∈ S → β b =ᶠ[𝓝 x] 0) :
    (B'.adjointCocycle.cotangentTensor (M.ofSameSpinTransitions hS).frameGeometry).IsSmoothSection (weightedPotentialDiff β (gaugeTransformedPotential M g A) A1) := by
  refine ⟨fun b => ?_, fun b c x hx => ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hxS : (𝒜.chart b).symm x ∈ S
    · obtain ⟨t, ht, hto, hxt⟩ := _root_.mem_nhds_iff.mp (hβ0 b x hx hxS)
      refine ⟨t, hto, hxt, (contDiffOn_const (c := (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)))).congr fun y hy => ?_⟩
      have : β b y = 0 := ht hy.2
      simp [weightedPotentialDiff, this]
    · refine ⟨𝒜.chartTargetOver (↑S)ᶜ b, h𝒜.isOpen_chartImage _ isOpen_compl_finset b, ⟨hx, hxS⟩, ?_⟩
      exact ((hβs b).mono Set.inter_subset_left).smul
        (((gaugeTransformedPotential_contDiffOn h𝒜 M hg hA b).mono Set.inter_subset_right).sub
          ((hA1.smooth b).mono Set.inter_subset_left))
  · have hxU : x ∈ 𝒜.chartTarget b := h𝒜.overlap_subset b c hx
    have hβbc : β b x = β c (𝒜.transition b c x) := hβf b c x hx
    by_cases hxS : (𝒜.chart b).symm x ∈ S
    · have h0 : β b x = 0 := (hβ0 b x hxU hxS).self_of_nhds
      have h0' : β c (𝒜.transition b c x) = 0 := hβbc ▸ h0
      simp [weightedPotentialDiff, h0, h0']
    · have hx' : x ∈ 𝒜.overlap b c ∩ 𝒜.chartTargetOver (↑S)ᶜ b := ⟨hx, hxU, hxS⟩
      have e1 := gaugeTransformedPotential_eq_transitionPotential h𝒜 M hS hg hA b c x hx'
      have e2 : A1 b x = transitionPotential (M.frame b) (𝒜.transition b c) (B'.liftedTransition b c) (A1 c) x := hA1.eq_transitionPotential b c x hx
      have e3 := (Fact.out (p := TransitionGroupoidLaws)).transitionPotential_sub (M.frame b) (𝒜.transition b c) (B'.liftedTransition b c) (gaugeTransformedPotential M g A c) (A1 c) x
      simp only [weightedPotentialDiff]
      rw [e1, e2, e3, ← hβbc]
      simp only [TransitionCocycle.cotangentTensor, LiftedPrincipalBundle.adjointCocycle, CompatibleMetric.frameGeometry, CompatibleMetric.ofSameSpinTransitions, map_smul]

def shiftedPotential (M : CompatibleMetric B) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (A A1 : Fin 𝒜.numCharts → GaugePotential r s) (β : 𝒜.LocalFamily ℝ) :
    Fin 𝒜.numCharts → GaugePotential r s := fun b x => A1 b x + weightedPotentialDiff β (gaugeTransformedPotential M g A) A1 b x

theorem shiftedPotential_isConnection [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (h𝒜 : 𝒜.IsAdmissible)
    (M : CompatibleMetric B) (hS : HasSameSpinTransitions B B') (hg : IsGaugeEquivOffFinset B B' S g) {A A1 : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    (hA1 : (M.ofSameSpinTransitions hS).IsConnection A1) {β : 𝒜.LocalFamily ℝ} (hβs : 𝒜.IsSmooth β) (hβf : 𝒜.IsCompatible β)
    (hβ0 : ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∈ S → β b =ᶠ[𝓝 x] 0) :
    (M.ofSameSpinTransitions hS).IsConnection (shiftedPotential M g A A1 β) :=
  ((Fact.out (p := HasSmoothOperations)) (M.ofSameSpinTransitions hS) 0 hP).isConnection_add_of_isSmoothSection hA1
    (isSmoothSection_cutoffSection h𝒜 M hS hg hA hA1 hβs hβf hβ0)

theorem shiftedPotential_eq_of_eq_one {M : CompatibleMetric B} {A A1 : Fin 𝒜.numCharts → GaugePotential r s} {β : 𝒜.LocalFamily ℝ} {b : Fin 𝒜.numCharts} {y : RealFourSpace}
    (h : β b y = 1) : shiftedPotential M g A A1 β b y = gaugeTransformedPotential M g A b y := by
  simp [shiftedPotential, weightedPotentialDiff, h]

end PotentialExtensionOffFinset
end MonopoleEquations
