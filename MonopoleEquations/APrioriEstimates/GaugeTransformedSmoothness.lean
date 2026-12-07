import MonopoleEquations.APrioriEstimates.GaugeTransformedFields
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
variable (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}

theorem contDiffOn_gaugeTransformed (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (gaugeTransformedMatterField S c O α φ a) (𝒜.chartTargetOver O a) ∧ ContDiffOn ℝ ∞ (gaugeTransformedPotential S c O α φ a) (𝒜.chartTargetOver O a) := by
  constructor
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨r, hr, hsub, hU, heq⟩ := isUnitarySliceGaugeAt_localUnitaryGauge S c O h hx
    have hvg := isUnitarySliceGaugeAt_of_ball hsub hU heq
    have hst : ContDiffOn ℝ ∞ (fun z => star (localUnitaryGauge S c O α φ a x z)) (ball x r) :=
      (QuaternionStarNorm.starContinuousLinearMap (r := 2) (s := 2)).contDiff.comp_contDiffOn hU.contDiffOn
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_⟩
    refine (((hV.contDiff_groupAction.comp_contDiffOn hst).clm_apply ((h a).1.contDiffOn_spinor.mono hsub)).congr
      fun z hz => (gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h (hvg z hz)).1).mono inter_subset_right
  · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨r, hr, hsub, hU, heq⟩ := isUnitarySliceGaugeAt_localUnitaryGauge S c O h hx
    have hvg := isUnitarySliceGaugeAt_of_ball hsub hU heq
    have hst : ContDiffOn ℝ ∞ (fun z => star (localUnitaryGauge S c O α φ a x z)) (ball x r) :=
      (QuaternionStarNorm.starContinuousLinearMap (r := 2) (s := 2)).contDiff.comp_contDiffOn hU.contDiffOn
    refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_⟩
    have hα := (h a).1.contDiffOn_potential.mono hsub
    refine (contDiffOn_piLp' 2 fun i => ?_).mono inter_subset_right
    have hαi : ContDiffOn ℝ ∞ (fun z => α a z i) (ball x r) :=
      (piLpProj (InfinitesimalGaugeAlgebra 2 2) i).contDiff.comp_contDiffOn hα
    refine ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hst).clm_apply hαi).congr fun z hz => ?_
    rw [(gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h (hvg z hz)).2, cotangentTensorMap_one_apply]
    rfl

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem star_mul_mul_star {h G : GaugeAmbientAlgebra 2 2} : star (h * G * star h) = h * star G * star h := by
  rw [star_mul, star_mul, star_star, ← mul_assoc]

theorem star_mul_mul_star_mul_of_mem_unitary {h G : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    star (h * G * star h) * h = h * star G := by
  rw [star_mul_mul_star, mul_assoc, Unitary.star_mul_self_of_mem hh, mul_one]

theorem gaugeTransformed_eq_inChart (hUG : LocalUnitaryGaugeExistsUnique) (hTC : ConnectionTransitionCovariance) (hTCo : TransitionGroupoidLaws) (hTE : FieldEquationTransitionCovariance) (hLP : InterpolatedPotentialIsConnection)
    (hSB : SeedAndUnitaryGaugeReduction) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hA : 𝒜.IsAdmissible) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {O : Set X}
    (hO : IsOpen O) (hOΩ : O ⊆ Ω) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}
    (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) (a b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) :
    gaugeTransformedMatterField S c O α φ a x = matterFieldInChart B a b (gaugeTransformedMatterField S c O α φ b) x ∧
      gaugeTransformedPotential S c O α φ a x = potentialInChart B a b (gaugeTransformedPotential S c O α φ b) x := by
  have hψx := transition_mem_chartTargetOver hx.1 hx.2
  have hgb := isUnitarySliceGaugeAt_localUnitaryGauge S c O h hψx
  have hta := isUnitarySliceGaugeAt_conj_transition hTC hTCo hTE hLP hV hA hT S hok hc hO hOΩ hx hgb
  have hcp := eq_inChart_of_isUnitaryGaugeOnCharts hUG hTC hTCo hTE hLP hSB hV hA hT S hok hc hO hOΩ h a b
  have hva := (hta.congr_of_eqOn (fun z hz => (hcp z hz).1.symm) (fun z hz => (hcp z hz).2.symm)).mono
    inter_subset_right
  obtain ⟨e1, e2⟩ := gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h hva
  obtain ⟨f1, f2⟩ := gaugeTransformed_eq_of_isUnitarySliceGaugeAt S c O hV hT h hgb
  have hu := gaugePart_liftedTransition_mem_unitary hTE hV (B := B) hx.1
  constructor
  · rw [e1, (hcp x hx).2]
    show bifundamentalDoubletFirstRep.groupAction (star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * localUnitaryGauge S c O α φ b (𝒜.transition a b x) (𝒜.transition a b x) *
      star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))) (bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (φ b (𝒜.transition a b x))) =
      bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (gaugeTransformedMatterField S c O α φ b (𝒜.transition a b x))
    rw [f1, star_mul_mul_star]
    exact groupAction_conj_transition hV (B.liftedTransition a b x) hu _ _
  · rw [e2, (hcp x hx).1]
    show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * localUnitaryGauge S c O α φ b (𝒜.transition a b x) (𝒜.transition a b x) *
      star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)))) (pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
        (α b (𝒜.transition a b x))) = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
          (gaugeTransformedPotential S c O α φ b (𝒜.transition a b x))
    rw [f2, cotangentTensorMap_one_cotangentTensorMap, cotangentTensorMap_cotangentTensorMap_one]
    congr 1
    congr 1
    show InfinitesimalGaugeAlgebra.adjointAction _ * InfinitesimalGaugeAlgebra.adjointAction _ = InfinitesimalGaugeAlgebra.adjointAction _ * InfinitesimalGaugeAlgebra.adjointAction _
    rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, ← InfinitesimalGaugeAlgebra.adjointAction_mul, star_mul_mul_star_mul_of_mem_unitary hu]

end

end GlobalUnitaryGauge
end MonopoleEquations
