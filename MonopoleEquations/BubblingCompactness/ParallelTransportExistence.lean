import MonopoleEquations.BubblingCompactness.RescaledParallelTransport
open scoped ContDiff Topology Quaternion
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportIntegralEquation

variable {r s : ℕ} {U : Set RealFourSpace} {b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s}

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun c => ?_)
  · simp only [Prod.fst_star, Pi.star_apply, Prod.fst_neg, Pi.neg_apply]
    ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion]
  · simp only [Prod.snd_star, Pi.star_apply, Prod.snd_neg, Pi.neg_apply]
    apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem mul_eq_one_comm_of_mul_eq_one {a c : GaugeAmbientAlgebra r s} (h : a * c = 1) : c * a = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 : a.1 i * c.1 i = 1 := by
      have := congrFun (congrArg Prod.fst h) i; simpa using this
    show c.1 i * a.1 i = 1
    rw [eq_inv_of_mul_eq_one_right h1, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h1)]
  · have h1 : a.2 i * c.2 i = 1 := by
      have := congrFun (congrArg Prod.snd h) i; simpa using this
    show c.2 i * a.2 i = 1
    rw [eq_inv_of_mul_eq_one_right h1, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h1)]

def starL : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => Prod.ext (funext fun i => by ext <;> simp)
      (funext fun i => by apply Complex.ext <;> simp) }

theorem gaugeAlgebraStarCLM_apply (a : GaugeAmbientAlgebra r s) : starL a = star a := rfl

theorem fderiv_transportAtOne_time_of_ne_zero (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (transportAtOne b) (τ, x) (1, 0) = transportAtOne b (τ, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (τ, x)) := by
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = 2 * τ := ⟨_, rfl⟩
  have hT : T ≠ 0 := by rw [hTd]; exact mul_ne_zero two_ne_zero hτ
  have hTh : T * (1 / 2) = τ := by rw [hTd]; ring
  have hF : Continuous fun u => extendToReal (integralEquationSolution (rescaledCoeffPath b (T, x))) u * extendToReal (rescaledCoeffPath b (T, x)) u :=
    (continuous_extendToReal _).mul (continuous_extendToReal _)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq : ∀ σ ∈ Icc (0 : ℝ) 1, transportAtOne b (T * σ, x) = 1 + ∫ u in (0 : ℝ)..σ,
      extendToReal (integralEquationSolution (rescaledCoeffPath b (T, x))) u * extendToReal (rescaledCoeffPath b (T, x)) u := by
    intro σ hσ
    have := transportAtOne_mul_eq_integralEquationSolution hb hx T ⟨σ, hσ⟩
    rw [this]
    conv_lhs => rw [integralEquationSolution_eq]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, mulPrimitiveOperator_apply]
  have hev : (fun σ => transportAtOne b (T * σ, x)) =ᶠ[𝓝 (1 / 2)] fun σ => 1 + ∫ u in (0 : ℝ)..σ,
      extendToReal (integralEquationSolution (rescaledCoeffPath b (T, x))) u * extendToReal (rescaledCoeffPath b (T, x)) u := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with σ hσ using heq σ hσ
  have h1 := ((hF.integral_hasStrictDerivAt 0 (1 / 2)).hasDerivAt.const_add 1).congr_of_eventuallyEq
    hev
  have hd : DifferentiableAt ℝ (transportAtOne b) (T * (1 / 2), x) := by
    rw [hTh]
    exact ((contDiffOn_transportAtOne hU hb).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩)
  have hc : HasDerivAt (fun σ : ℝ => (T * σ, x)) (T * 1, (0 : RealFourSpace)) (1 / 2) :=
    ((hasDerivAt_id (1 / 2)).const_mul T).prodMk (hasDerivAt_const _ x)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (1 / 2) hc
  have h3 := h2.unique h1
  rw [hTh] at h3
  have hF2 : extendToReal (integralEquationSolution (rescaledCoeffPath b (T, x))) (1 / 2) * extendToReal (rescaledCoeffPath b (T, x)) (1 / 2) =
      transportAtOne b (τ, x) * (T • InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (τ, x))) := by
    rw [extendToReal_rescaledCoeffPath hb hx hhalf, extendToReal_of_mem_Icc _ hhalf, hTh]
    have := transportAtOne_mul_eq_integralEquationSolution hb hx T ⟨1 / 2, hhalf⟩
    rw [hTh] at this
    rw [this]
  have h4 : fderiv ℝ (transportAtOne b) (τ, x) (T * 1, 0) = T • fderiv ℝ (transportAtOne b) (τ, x) (1, 0) := by
    rw [← map_smul]; congr 1; ext <;> simp
  rw [h4, hF2, mul_smul_comm] at h3
  exact smul_right_injective _ hT h3

theorem hasDerivAt_transportAtOne (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (τ : ℝ) : HasDerivAt (fun t => transportAtOne b (t, x)) (transportAtOne b (τ, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (τ, x))) τ := by
  have hV := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hsm := contDiffOn_transportAtOne hU hb
  have hmem : ∀ t : ℝ, (t, x) ∈ (univ ×ˢ U : Set (ℝ × RealFourSpace)) := fun t => ⟨mem_univ _, hx⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t => transportAtOne b (t, x)) (fderiv ℝ (transportAtOne b) (t, x) (1, 0)) t := by
    intro t
    have hdt : DifferentiableAt ℝ (transportAtOne b) (t, x) :=
      (hsm.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hmem t))
    exact hdt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hc1 : Continuous fun t : ℝ => fderiv ℝ (transportAtOne b) (t, x) (1, 0) := by
    have := (hsm.continuousOn_fderiv_of_isOpen hV (by simp)).comp_continuous
      (by fun_prop : Continuous fun t : ℝ => (t, x)) hmem
    exact (ContinuousLinearMap.apply ℝ (GaugeAmbientAlgebra r s) ((1 : ℝ), (0 : RealFourSpace))).continuous.comp this
  have hc2 : Continuous fun t : ℝ => transportAtOne b (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (t, x)) :=
    (hsm.continuousOn.comp_continuous (by fun_prop) hmem).mul
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp (hb.continuousOn.comp_continuous (by fun_prop) hmem))
  have heq := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc1 hc2
    (fun t ht => fderiv_transportAtOne_time_of_ne_zero hU hb hx ht)
  have := hd τ
  rwa [show fderiv ℝ (transportAtOne b) (τ, x) (1, 0) = _ from congrFun heq τ] at this

theorem transportAtOne_mem_unitary (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (τ : ℝ) : transportAtOne b (τ, x) ∈ unitary (GaugeAmbientAlgebra r s) := by
  have hd := hasDerivAt_transportAtOne hU hb hx
  have hp : ∀ t, HasDerivAt (fun t => transportAtOne b (t, x) * star (transportAtOne b (t, x))) 0 t := by
    intro t
    have hs : HasDerivAt (fun t => star (transportAtOne b (t, x))) (star (transportAtOne b (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (t, x)))) t :=
      starL.hasFDerivAt.comp_hasDerivAt t (hd t)
    exact ((hd t).mul hs).congr_deriv (by rw [star_mul, star_toGaugeAlgebra]; noncomm_ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hp t).differentiableAt) (fun t => (hp t).deriv) τ 0
  rw [transportAtOne_zero hb hx, star_one, mul_one] at hc
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm_of_mul_eq_one hc, hc⟩

end ParallelTransportIntegralEquation

open ParallelTransportIntegralEquation in
theorem parallelTransportExists : ParallelTransportExists := by
  intro r s U b hU hb
  refine ⟨transportAtOne b, ⟨(contDiffOn_transportAtOne hU hb).mono (prod_mono (subset_univ _) subset_rfl), ?_⟩,
    fun x hx => transportAtOne_zero hb hx, fun t _ x hx => hasDerivAt_transportAtOne hU hb hx t⟩
  rintro ⟨t, x⟩ ⟨_, hx⟩
  exact transportAtOne_mem_unitary hU hb hx t

instance instFactParallelTransportExists : Fact ParallelTransportExists := ⟨parallelTransportExists⟩

end MonopoleEquations
