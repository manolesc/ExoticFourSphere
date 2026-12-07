import MonopoleEquations.BubbleTreeModels.LocalSmoothConvergenceUnitaryBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem integral_comp_affine_eq (E : RealFourSpace ≃L[ℝ] RealFourSpace) (b : RealFourSpace) (g : RealFourSpace → ℝ) :
    ∫ z, g (b + E z) = |(LinearMap.det (E : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| * ∫ u, g u := by
  have hdet : LinearMap.det (E : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := by
    exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure RealFourSpace) hdet
  have h1 : ∫ z, g (b + E z) = ∫ u, g (b + u) ∂(Measure.map E volume) := by
    have := integral_map_equiv (μ := (volume : Measure RealFourSpace)) E.toHomeomorph.toMeasurableEquiv
      (fun u => g (b + u))
    simpa using this.symm
  rw [h1, show ((E : RealFourSpace →ₗ[ℝ] RealFourSpace) : RealFourSpace → RealFourSpace) = E from rfl] at *
  rw [hmap, integral_smul_measure, integral_add_left_eq_self (fun u => g u) b,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

theorem volume_preimage_affine_eq_zero (E : RealFourSpace ≃L[ℝ] RealFourSpace) (b : RealFourSpace) {N : Set RealFourSpace} (hN : volume N = 0) :
    volume ((fun z => b + E z) ⁻¹' N) = 0 := by
  have : (fun z => b + E z) ⁻¹' N = E ⁻¹' ((fun u => b + u) ⁻¹' N) := rfl
  rw [this, Measure.addHaar_preimage_continuousLinearEquiv, measure_preimage_add, hN, mul_zero]

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  refine ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A
    ⟨he.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ he contDiffOn_id
    (mapsTo_id U) (fun x hx => ?_) hA).1
  ext1 v
  simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {x u : RealFourSpace} (hx : x ∈ U) (hu : u ∈ U) : segmentParallelTransport A x u ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : SegmentTransportProperties) r s U A hU hUc hA).1 x hx u hu).1

theorem continuousOn_segmentParallelTransport [Fact SegmentTransportProperties] {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) : ContinuousOn (segmentParallelTransport A x) U := by
  have h : ContinuousOn (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A w.1 w.2) (U ×ˢ U) :=
    ((Fact.out : SegmentTransportProperties) r s U A hU hUc hA).2.1.continuousOn
  have h2 : ContinuousOn (fun u : RealFourSpace => ((x, u) : RealFourSpace × RealFourSpace)) U :=
    (continuous_const.prodMk continuous_id).continuousOn
  have h3 := h.comp h2 fun u hu => ⟨hx, hu⟩
  intro u hu
  exact h3 u hu

variable (P : QuaternionicRepresentation r s V)

theorem continuous_cutoff_mul_inner_groupAction [Fact SegmentTransportProperties] (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) {χ : RealFourSpace → V} (hχ : ContinuousOn χ U) {rt : RealFourSpace → ℝ}
    (hrt : Continuous rt) (hrtU : tsupport rt ⊆ U) (g : GaugeAmbientAlgebra r s) (v : V) :
    Continuous fun u => rt u * ⟪v, P.groupAction (star (segmentParallelTransport A x u * g)) (χ u)⟫ := by
  refine continuous_mul_of_tsupport_subset hU hrt hrtU ?_
  have hact : Continuous P.groupAction := hP.contDiff_groupAction.continuous
  have h1 : ContinuousOn (fun u => P.groupAction (star (segmentParallelTransport A x u * g))) U :=
    hact.comp_continuousOn ((continuous_star.comp_continuousOn ((continuousOn_segmentParallelTransport hU hUc hA hx).mul continuousOn_const)))
  have h2 : ContinuousOn (fun u => P.groupAction (star (segmentParallelTransport A x u * g)) (χ u)) U :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := V)).continuous.comp_continuousOn (h1.prodMk hχ)
  exact continuousOn_const.inner h2

theorem abs_cutoff_mul_inner_transport_le [Fact SegmentTransportProperties] (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) {rt : RealFourSpace → ℝ} (hrtU : tsupport rt ⊆ U)
    (hrt0 : ∀ u, 0 ≤ rt u) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (χ : RealFourSpace → V) (v : V) (u : RealFourSpace) :
    |rt u * ⟪v, P.groupAction (star (segmentParallelTransport A x u * g)) (χ u)⟫| ≤ ‖v‖ * (rt u * ‖χ u‖) := by
  by_cases hu : rt u = 0
  · simp [hu]
  have huU : u ∈ U := hrtU (subset_tsupport _ hu)
  have hpu : star (segmentParallelTransport A x u * g) ∈ unitary (GaugeAmbientAlgebra r s) :=
    Unitary.star_mem (Submonoid.mul_mem _ (segmentParallelTransport_mem_unitary hU hUc hA hx huU) hg)
  rw [abs_mul, abs_of_nonneg (hrt0 u)]
  have := inner_groupAction_le_of_mem_unitary P hP hpu v (χ u)
  nlinarith [hrt0 u]

end SampleFunctionalConvergence
end MonopoleEquations
