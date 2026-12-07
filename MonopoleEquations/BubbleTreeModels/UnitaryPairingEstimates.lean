import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

theorem abs_integral_mul_le_half_add {φ g F : RealFourSpace → ℝ} (hφ : Integrable (fun z => φ z ^ 2)) (hF : Integrable F)
    (hg : ∀ z, g z ^ 2 ≤ F z) : |∫ z, φ z * g z| ≤ ((∫ z, φ z ^ 2) + ∫ z, F z) / 2 := by
  have hb : Integrable (fun z => (φ z ^ 2 + F z) / 2) := (hφ.add hF).div_const 2
  have h1 := norm_integral_le_of_norm_le (f := fun z => φ z * g z) hb (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    have := two_mul_le_add_sq |φ z| |g z|
    have h2 : |g z| ^ 2 ≤ F z := by rw [sq_abs]; exact hg z
    have h3 : |φ z| ^ 2 = φ z ^ 2 := sq_abs _
    show |φ z| * |g z| ≤ (φ z ^ 2 + F z) / 2
    nlinarith)
  rw [Real.norm_eq_abs] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [integral_div, integral_add hφ hF]

theorem integrable_comp_affine_and_integral_eq {H : RealFourSpace → ℝ} (hH : Integrable H) (y : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (hL : L.det ≠ 0) :
    Integrable (fun z => H (y + L z)) ∧ ∫ z, H (y + L z) = |L.det|⁻¹ * ∫ u, H u := by
  have hL' : LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := hL
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure RealFourSpace) hL'
  have hH' : Integrable (fun u => H (y + u)) := hH.comp_add_left y
  have hc : ENNReal.ofReal |(LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLm : AEMeasurable (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume := L.continuous.aemeasurable
  have hmap' : Measure.map (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume =
      ENNReal.ofReal |(LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| • volume := hmap
  have hI : Integrable (fun u => H (y + u)) (Measure.map (fun z => (L : RealFourSpace →ₗ[ℝ] RealFourSpace) z) volume) := by
    rw [hmap']; exact hH'.smul_measure hc
  refine ⟨(integrable_map_measure hI.aestronglyMeasurable hLm).mp hI, ?_⟩
  have := integral_map hLm hI.aestronglyMeasurable
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, show Measure.map (fun z => L z) volume = _ from hmap, integral_smul_measure, integral_add_left_eq_self, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, abs_inv]

theorem integrable_sq_of_isSmoothTestFunction {φ : RealFourSpace → ℝ} (h : IsSmoothTestFunction φ) : Integrable (fun z => φ z ^ 2) :=
  by
  have h2 : HasCompactSupport (φ * φ) := h.2.mul_right
  have : (fun z => φ z ^ 2) = φ * φ := by funext z; simp [sq]
  rw [this]
  exact (h.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport h2

theorem continuous_mul_of_tsupport_subset {E : Type} [TopologicalSpace E] {ρ k : E → ℝ} {U : Set E} (hρ : Continuous ρ)
    (hU : IsOpen U) (hs : tsupport ρ ⊆ U) (hk : ContinuousOn k U) : Continuous (fun x => ρ x * k x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hρ.continuousAt.mul (hk.continuousAt (hU.mem_nhds hx))
  · have h0 : (fun x => ρ x * k x) =ᶠ[𝓝 x] fun _ => 0 := by
      have := (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h))
      filter_upwards [this] with z hz
      simp [hz]
    exact (continuousAt_const.congr h0.symm)

theorem quaternion_norm_eq_one_of_star_mul_self {a : ℍ} (h : star a * a = 1) : ‖a‖ = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self] at h
  have h2 : ‖a‖ * ‖a‖ = 1 := by simpa using congrArg QuaternionAlgebra.re h
  nlinarith [norm_nonneg a]

theorem star_mul_self_eq_one_of_norm_eq_one {a : ℍ} (h : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp

theorem norm_quaternionMul_of_norm_eq_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r s : ℕ} {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (w : V) : ‖P.quaternionMul a w‖ = ‖w‖ := by
  have h1 : ⟪P.quaternionMul a w, P.quaternionMul a w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, star_mul_self_eq_one_of_norm_eq_one ha, hP.quaternionMul_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (P.quaternionMul a w); have := norm_nonneg w
  nlinarith

theorem norm_groupAction_of_mem_unitary {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r s : ℕ} {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (w : V) : ‖P.groupAction g w‖ = ‖w‖ := by
  have h1 : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hP.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (P.groupAction g w); have := norm_nonneg w
  nlinarith

theorem abs_inner_groupAction_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r s : ℕ} {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) :
    |⟪v, P.groupAction (star g) w⟫| ≤ ‖v‖ * ‖w‖ := by
  have := abs_real_inner_le_norm v (P.groupAction (star g) w)
  rwa [norm_groupAction_of_mem_unitary hP (Unitary.star_mem hg)] at this

end SampleFunctionalBounds
end MonopoleEquations
