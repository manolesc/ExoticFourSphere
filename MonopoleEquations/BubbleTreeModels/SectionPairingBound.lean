import MonopoleEquations.BubbleTreeModels.CutoffIntegralBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem norm_eq_one_of_mem_unitary_spinGaugeMonoid {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) :
    ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h1 := Unitary.star_mul_self_of_mem h
  have h2 := Unitary.mul_star_self_of_mem h
  refine ⟨quaternion_norm_eq_one_of_star_mul_self (by simpa using congrArg Prod.fst h1),
    quaternion_norm_eq_one_of_star_mul_self (by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.1) h1),
    Unitary.mem_iff.mpr ⟨by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h1,
      by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h2⟩⟩

theorem norm_gaugeGroup_one_zero_apply (u : GaugeGroup 1 0) : ‖u.1.1 0‖ = 1 := by
  have h1 := Unitary.star_mul_self_of_mem u.2
  have h2 := congrArg (fun x : GaugeAmbientAlgebra 1 0 => x.1 0) h1
  simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_star, Pi.star_apply, Prod.fst_one, Pi.one_apply] at h2
  exact quaternion_norm_eq_one_of_star_mul_self h2

theorem det_smul_comp (lam : ℝ) (E O : RealFourSpace →L[ℝ] RealFourSpace) : (lam • (E ∘L O)).det = lam ^ 4 * E.det * O.det := by
  show LinearMap.det ((lam • (E ∘L O) : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul,
    show ((E ∘L O : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = (E : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (O : RealFourSpace →ₗ[ℝ] RealFourSpace) from rfl,
    LinearMap.det_comp, finrank_euclideanSpace_fin]
  simp only [ContinuousLinearMap.det]; ring

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] {U : Set RealFourSpace} {A : GaugePotential r s} (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) {x y : RealFourSpace} (hx : x ∈ U) (hy : y ∈ U) : segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out (p := SegmentTransportProperties)) r s U A hU hc hA).1 x hx y hy).1

theorem outerCutoff_eq_one_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (h : C.innerCutoff a y ≠ 0) :
    C.outerCutoff a y = 1 ∧ y ∈ tsupport (C.outerCutoff a) ∧ y ∈ 𝒜.chartTarget a := by
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y (subset_tsupport _ h)
  have h2 : y ∈ tsupport (C.outerCutoff a) := subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  exact ⟨h1, h2, (C.hasCompactSupport_outerCutoff a).2 h2⟩

theorem mem_chartTarget_of_outerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (h : C.outerCutoff a y ≠ 0) : y ∈ 𝒜.chartTarget a :=
  (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ h)

open Classical in
theorem cutoff_ne_zero_of_weightDensity_ne_zero {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (ε₀ : ℝ) (h : T.weightDensity M C σ as θ ε₀ ≠ 0) :
    (∀ a, (if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) ≠ 0) ∧
    ∀ i, (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  classical
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    refine ⟨fun a => (Finset.prod_ne_zero_iff.mp h1) a (Finset.mem_univ _), fun i => ?_⟩
    have h3 := (Finset.prod_ne_zero_iff.mp h2) i (Finset.mem_univ _)
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul h3))))
  · exact absurd rfl h

theorem abs_sectionPairing_le (hP : P.IsQuaternionicUnitary) {k : ℕ} (Λ : ChartPotentialData r s V k) (y : RealFourSpace) (g : GaugeGroup r s) (κ : RealFourSpace → RealFourSpace) (c : ℝ)
    (u : RealFourSpace → V) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V)
    (hu : ∀ z, Λ.outerCutoff (κ z) ≠ 0 → Λ.radialGauge y g (κ z) ∈ unitary (GaugeAmbientAlgebra r s))
    (hF : Integrable fun z => c ^ 2 * ‖v‖ ^ 2 * (Λ.outerCutoff (κ z) ^ 2 * ‖u (κ z)‖ ^ 2)) :
    |Λ.sectionPairing P y g κ c u φ v| ≤
      ((∫ z, φ z ^ 2) + ∫ z, c ^ 2 * ‖v‖ ^ 2 * (Λ.outerCutoff (κ z) ^ 2 * ‖u (κ z)‖ ^ 2)) / 2 := by
  unfold ChartPotentialData.sectionPairing
  refine abs_integral_mul_le_half_add (integrable_sq_of_isSmoothTestFunction hφ) hF fun z => ?_
  by_cases hz : Λ.outerCutoff (κ z) = 0
  · simp [hz]
  have hi := abs_inner_groupAction_le hP (hu z hz) v (u (κ z))
  have h2 : ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫ ^ 2 ≤ (‖v‖ * ‖u (κ z)‖) ^ 2 :=
    sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
  have h3 : (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫) ^ 2 =
      (c * Λ.outerCutoff (κ z)) ^ 2 * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫ ^ 2 := by ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (c * Λ.outerCutoff (κ z)))
  nlinarith [h4]

end SampleFunctionalBounds
end MonopoleEquations
