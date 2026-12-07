import MonopoleEquations.ConnectionsAndCurvature.FundamentalSolutionSmoothness
import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LinearODEFundamentalSolution

open ParallelTransportIntegralEquation

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {U : Set RealFourSpace} {L : ℝ × RealFourSpace → R}

theorem fderiv_fundamentalSolutionValue_one_zero_of_ne_zero (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (fundamentalSolutionValue L) (τ, x) (1, 0) = L (τ, x) * fundamentalSolutionValue L (τ, x) := by
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = 2 * τ := ⟨_, rfl⟩
  have hT : T ≠ 0 := by rw [hTd]; exact mul_ne_zero two_ne_zero hτ
  have hTh : T * (1 / 2) = τ := by rw [hTd]; ring
  have hF : Continuous fun u => extendByConst (rescaledCoeffPath L (T, x)) u * extendByConst (fundamentalSolution (rescaledCoeffPath L (T, x))) u :=
    (continuous_extendByConst _).mul (continuous_extendByConst _)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq : ∀ σ ∈ Icc (0 : ℝ) 1, fundamentalSolutionValue L (T * σ, x) = 1 + ∫ u in (0 : ℝ)..σ,
      extendByConst (rescaledCoeffPath L (T, x)) u * extendByConst (fundamentalSolution (rescaledCoeffPath L (T, x))) u := by
    intro σ hσ
    have := fundamentalSolutionValue_mul_eq hL hx T ⟨σ, hσ⟩
    rw [this]
    conv_lhs => rw [fundamentalSolution_eq_one_add]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, primitiveMulCLM_apply]
  have hev : (fun σ => fundamentalSolutionValue L (T * σ, x)) =ᶠ[𝓝 (1 / 2)] fun σ => 1 + ∫ u in (0 : ℝ)..σ,
      extendByConst (rescaledCoeffPath L (T, x)) u * extendByConst (fundamentalSolution (rescaledCoeffPath L (T, x))) u := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with σ hσ using heq σ hσ
  have h1 := ((hF.integral_hasStrictDerivAt 0 (1 / 2)).hasDerivAt.const_add 1).congr_of_eventuallyEq
    hev
  have hd : DifferentiableAt ℝ (fundamentalSolutionValue L) (T * (1 / 2), x) := by
    rw [hTh]
    exact ((contDiffOn_fundamentalSolutionValue hU hL).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩)
  have hc : HasDerivAt (fun σ : ℝ => (T * σ, x)) (T * 1, (0 : RealFourSpace)) (1 / 2) :=
    ((hasDerivAt_id (1 / 2)).const_mul T).prodMk (hasDerivAt_const _ x)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (1 / 2) hc
  have h3 := h2.unique h1
  rw [hTh] at h3
  have hF2 : extendByConst (rescaledCoeffPath L (T, x)) (1 / 2) * extendByConst (fundamentalSolution (rescaledCoeffPath L (T, x))) (1 / 2) =
      (T • L (τ, x)) * fundamentalSolutionValue L (τ, x) := by
    rw [extendByConst_rescaledCoeffPath hL hx hhalf, extendByConst_of_mem_Icc _ hhalf, hTh]
    have := fundamentalSolutionValue_mul_eq hL hx T ⟨1 / 2, hhalf⟩
    rw [hTh] at this
    rw [this]
  have h4 : fderiv ℝ (fundamentalSolutionValue L) (τ, x) (T * 1, 0) = T • fderiv ℝ (fundamentalSolutionValue L) (τ, x) (1, 0) := by
    rw [← map_smul]; congr 1; ext <;> simp
  rw [h4, hF2, smul_mul_assoc] at h3
  exact smul_right_injective _ hT h3

theorem hasDerivAt_fundamentalSolutionValue (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (τ : ℝ) : HasDerivAt (fun t => fundamentalSolutionValue L (t, x)) (L (τ, x) * fundamentalSolutionValue L (τ, x)) τ := by
  have hV := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hsm := contDiffOn_fundamentalSolutionValue hU hL
  have hmem : ∀ t : ℝ, (t, x) ∈ (univ ×ˢ U : Set (ℝ × RealFourSpace)) := fun t => ⟨mem_univ _, hx⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t => fundamentalSolutionValue L (t, x)) (fderiv ℝ (fundamentalSolutionValue L) (t, x) (1, 0)) t := by
    intro t
    have hdt : DifferentiableAt ℝ (fundamentalSolutionValue L) (t, x) :=
      (hsm.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hmem t))
    exact hdt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hc1 : Continuous fun t : ℝ => fderiv ℝ (fundamentalSolutionValue L) (t, x) (1, 0) := by
    have := (hsm.continuousOn_fderiv_of_isOpen hV (by simp)).comp_continuous
      (by fun_prop : Continuous fun t : ℝ => (t, x)) hmem
    exact (ContinuousLinearMap.apply ℝ R ((1 : ℝ), (0 : RealFourSpace))).continuous.comp this
  have hc2 : Continuous fun t : ℝ => L (t, x) * fundamentalSolutionValue L (t, x) :=
    (hL.continuousOn.comp_continuous (by fun_prop) hmem).mul
      (hsm.continuousOn.comp_continuous (by fun_prop) hmem)
  have heq := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc1 hc2
    (fun t ht => fderiv_fundamentalSolutionValue_one_zero_of_ne_zero hU hL hx ht)
  have := hd τ
  rwa [show fderiv ℝ (fundamentalSolutionValue L) (τ, x) (1, 0) = _ from congrFun heq τ] at this

end LinearODEFundamentalSolution

open LinearODEFundamentalSolution in
theorem linearODEWellPosed : LinearODEWellPosed := by
  intro A _ _ _ U L hU hL s₀ hs₀
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hV : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  refine ⟨⟨fun p => fundamentalSolutionValue L p (s₀ p.2), ?_, ?_, ?_⟩, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => s₀ p.2) (univ ×ˢ U) :=
      hs₀.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
    exact ((contDiffOn_fundamentalSolutionValue hU hL).clm_apply h1).mono (prod_mono (subset_univ _) subset_rfl)
  · intro x hx
    simp only
    rw [fundamentalSolutionValue_zero hL hx]; rfl
  · intro x hx τ _
    have := (hasDerivAt_fundamentalSolutionValue hU hL hx τ).clm_apply (hasDerivAt_const τ (s₀ x))
    refine this.congr_deriv ?_
    simp [ContinuousLinearMap.mul_apply]
  · intro x hx w hw0 hw τ hτ
    have hcont : ContinuousOn (fun t : ℝ => L (t, x)) (Icc (-1) 2) :=
      (hL.continuousOn.comp_continuous (by fun_prop) (fun t => ⟨mem_univ t, hx⟩)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    have hlip : ∀ t ∈ Ioo (-1 : ℝ) 2, LipschitzOnWith K (fun v => L (t, x) v) univ := by
      intro t ht
      refine ((L (t, x)).lipschitz.weaken ?_).lipschitzOnWith
      rw [← NNReal.coe_le_coe]
      exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
    have := ODE_solution_unique_of_mem_Ioo (v := fun t v => L (t, x) v) (s := fun _ => univ)
      (f := w) (g := fun _ => (0 : A)) hlip (t₀ := 0) ⟨by norm_num, by norm_num⟩
      (fun t ht => ⟨hw t ht, mem_univ _⟩)
      (fun t _ => ⟨(hasDerivAt_const t (0 : A)).congr_deriv (by simp), mem_univ _⟩) hw0
    exact this hτ

instance instFactLinearODEWellPosed : Fact LinearODEWellPosed := ⟨linearODEWellPosed⟩

end MonopoleEquations
