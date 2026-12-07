import MonopoleEquations.BubbleTreeModels.NeckEnergyLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]

theorem integrable_mul_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f φ : E → ℝ} (hf : ContinuousOn f U)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => φ x * f x) μ := by
  have hcont : Continuous fun x => φ x * f x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hφ.continuousAt.mul (hf.continuousAt (hU.mem_nhds hx))
    · have : x ∉ tsupport φ := fun h => hx (hs h)
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 this
      have : (fun x => φ x * f x) =ᶠ[𝓝 x] fun _ => 0 := h0.mono fun y hy => by simp [hy]
      exact continuousAt_const.congr this.symm
  exact hcont.integrable_of_hasCompactSupport hc.mul_right

theorem eqOn_of_integral_mul_eq {U : Set E} (hU : IsOpen U) {f g : E → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ φ : E → ℝ, IsSmoothTestFunction φ → tsupport φ ⊆ U →
      ∫ x, φ x * f x ∂μ = ∫ x, φ x * g x ∂μ) : EqOn f g U := by
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (f := fun x => f x - g x)
    ((hf.sub hg).locallyIntegrableOn hU.measurableSet) (fun φ h1 h2 h3 => by
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub (integrable_mul_of_tsupport_subset μ hU hf h1.continuous h2 h3) (integrable_mul_of_tsupport_subset μ hU hg h1.continuous h2 h3),
        h φ ⟨h1, h2⟩ h3, sub_self])
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU hf hg
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  exact hae.mono fun x hx hxU => sub_eq_zero.1 (hx hxU)

theorem eq_of_integral_mul_inner_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : Set E} (hU : IsOpen U) {c : E → ℝ} {F G : E → V}
    (hc : ContinuousOn c U) (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ (φ : E → ℝ) (v : V), IsSmoothTestFunction φ → tsupport φ ⊆ U →
      ∫ x, φ x * (c x * ⟪v, F x⟫) ∂μ = ∫ x, φ x * (c x * ⟪v, G x⟫) ∂μ) :
    ∀ x ∈ U, c x ≠ 0 → F x = G x := fun x hx h0 => by
  refine ext_inner_left ℝ fun v => ?_
  exact mul_left_cancel₀ h0 (eqOn_of_integral_mul_eq μ hU (hc.mul (continuousOn_const.inner (𝕜 := ℝ) hF))
    (hc.mul (continuousOn_const.inner (𝕜 := ℝ) hG)) (fun φ h1 h2 => h φ v h1 h2) hx)

theorem sum_mul_integral_eq_integral_mul_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : IsSmoothTestFunction φ) (hs : tsupport φ ⊆ U) {F : ι → E → ℝ} (hF : ∀ j, ContinuousOn (F j) U) :
    ∑ j ∈ s, c j * ∫ x, φ x * F j x ∂μ = ∫ x, φ x * ∑ j ∈ s, c j * F j x ∂μ := by
  have hi : ∀ j, Integrable (fun x => φ x * F j x) μ := fun j =>
    integrable_mul_of_tsupport_subset μ hU (hF j) hφ.1.continuous hφ.2 hs
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s (fun j _ => (hi j).const_mul (c j))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem eq_zero_of_groupAction_star_eq_zero (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) {x : V}
    (h : P.groupAction (star g) x = 0) : x = 0 :=
  calc x = P.groupAction (g * star g) x := by rw [(Unitary.mem_iff.1 hg).2, hP.groupAction_one]; rfl
    _ = P.groupAction g (P.groupAction (star g) x) := by rw [hP.groupAction_mul]; rfl
    _ = 0 := by rw [h, map_zero]

theorem eq_zero_of_quaternionAction_star_eq_zero (hP : P.IsQuaternionicUnitary) {h : ℍ} (hn : ‖h‖ = 1) {x : V} (hx : P.quaternionMul (star h) x = 0) : x = 0 := by
  have e : h * star h = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn, mul_one]; rfl
  calc x = P.quaternionMul (h * star h) x := by rw [e, hP.quaternionMul_one]; rfl
    _ = P.quaternionMul h (P.quaternionMul (star h) x) := by rw [hP.quaternionMul_mul]; rfl
    _ = 0 := by rw [hx, map_zero]

theorem one_val_fst_zero : (1 : GaugeGroup 1 0).1.1 0 = 1 := rfl

end ChartTreeParameters
end MonopoleEquations
