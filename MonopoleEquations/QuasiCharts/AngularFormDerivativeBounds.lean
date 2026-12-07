import MonopoleEquations.QuasiCharts.AngularFormDerivative
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace AngularFormPrimitive
open TubeModelGeometry

lemma exists_bound_norm_iteratedFDeriv_argStep (i : ℕ) (hi : i ≠ 0) : ∃ B, 0 ≤ B ∧ ∀ t, ‖iteratedFDeriv ℝ i argStep t‖ ≤ B := by
  have hcont : Continuous (fun t => iteratedFDeriv ℝ i argStep t) :=
    argStep_contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact (hB t ht).trans (le_max_left _ _)
  · have h0 : iteratedFDeriv ℝ i argStep t = 0 := by
      rcases not_and_or.1 ht with h | h
      · have e : argStep =ᶠ[𝓝 t] fun _ => π := by
          filter_upwards [Iio_mem_nhds (show t < -1 by linarith)] with s hs
          exact argStep_eq_pi_of_le_neg_one (le_of_lt hs)
        rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi]; rfl
      · have e : argStep =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Ioi_mem_nhds (show 1 < t by linarith)] with s hs
          exact argStep_eq_zero_of_one_le (le_of_lt hs)
        rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi]; rfl
    rw [h0, norm_zero]; exact le_max_right _ _

def argStepFirstCoord (y : RealFourSpace) : ℝ := argStep (y 0)

lemma exists_bound_norm_iteratedFDeriv_fderiv_argStepFirstCoord (j : ℕ) : ∃ B, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j (fderiv ℝ argStepFirstCoord) x‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_norm_iteratedFDeriv_argStep (j + 1) (Nat.succ_ne_zero j)
  refine ⟨B * ‖coordProj 0‖ ^ (j + 1), by positivity, fun x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  have e : argStepFirstCoord = argStep ∘ coordProj 0 := rfl
  rw [e, (coordProj 0).iteratedFDeriv_comp_right argStep_contDiff x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

lemma iteratedFDeriv_argOneForm_add_of_evenCoords_eq_zero (j : ℕ) (c : RealFourSpace) (hc0 : c 0 = 0) (hc2 : c 2 = 0) (w : RealFourSpace) :
    iteratedFDeriv ℝ j argOneForm (w + c) = iteratedFDeriv ℝ j argOneForm w := by
  rw [← iteratedFDeriv_comp_add_right]
  have : (fun y => argOneForm (y + c)) = argOneForm := funext (argOneForm_add_of_evenCoords_eq_zero c hc0 hc2)
  rw [this]

def complexEmbeddingLinearMap : ℂ →ₗ[ℝ] RealFourSpace where
  toFun := complexToEvenCoords
  map_add' x y := by ext i; fin_cases i <;> simp [complexToEvenCoords]
  map_smul' c x := by ext i; fin_cases i <;> simp [complexToEvenCoords]

def complexEmbeddingCLM : ℂ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap complexEmbeddingLinearMap

lemma evenCoordsToComplex_complexToEvenCoords (z : ℂ) : evenCoordsToComplex (complexToEvenCoords z) = z := by
  apply Complex.ext <;> simp [evenCoordsToComplex, complexToEvenCoords]

lemma iteratedFDeriv_argOneForm_eq_complexToEvenCoords (j : ℕ) (x : RealFourSpace) :
    iteratedFDeriv ℝ j argOneForm x = iteratedFDeriv ℝ j argOneForm (complexToEvenCoords (evenCoordsToComplex x)) := by
  have h := iteratedFDeriv_argOneForm_add_of_evenCoords_eq_zero j (x - complexToEvenCoords (evenCoordsToComplex x)) (by simp [complexToEvenCoords]) (by simp [complexToEvenCoords]) (complexToEvenCoords (evenCoordsToComplex x))
  rwa [add_sub_cancel] at h

lemma exists_bound_norm_iteratedFDeriv_argOneForm (j : ℕ) : ∃ C, ∀ x, invTubeRadius / 10 ≤ ‖evenCoordsToComplex x‖ → ‖iteratedFDeriv ℝ j argOneForm x‖ ≤ C := by
  have hr : (0 : ℝ) < invTubeRadius / 10 := by unfold invTubeRadius; norm_num
  set Ann : Set ℂ := {z | invTubeRadius / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} with hAnn
  have hAc : IsCompact Ann :=
    (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => by simpa using hz.2)
  have hK : IsCompact (complexEmbeddingCLM '' Ann) := hAc.image complexEmbeddingCLM.continuous
  have hKc : ContinuousOn (fun y => iteratedFDeriv ℝ j argOneForm y) (complexEmbeddingCLM '' Ann) := by
    rintro _ ⟨z, hz, rfl⟩
    have hne : evenCoordsToComplex (complexEmbeddingCLM z) ≠ 0 := by
      show evenCoordsToComplex (complexToEvenCoords z) ≠ 0
      rw [evenCoordsToComplex_complexToEvenCoords]; intro h0; rw [h0, hAnn] at hz; have h1 := hz.1; rw [norm_zero] at h1; linarith
    exact ((argOneForm_contDiffAt hne).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hKc
  obtain ⟨B, hB0, hB⟩ := exists_bound_norm_iteratedFDeriv_fderiv_argStepFirstCoord j
  refine ⟨max C1 B, fun x hx => ?_⟩
  by_cases h4 : ‖evenCoordsToComplex x‖ ≤ 4
  · rw [iteratedFDeriv_argOneForm_eq_complexToEvenCoords]
    exact (hC1 _ ⟨evenCoordsToComplex x, ⟨hx, h4⟩, rfl⟩).trans (le_max_left _ _)
  have h3 : 3 < ‖evenCoordsToComplex x‖ := by linarith [not_le.1 h4]
  have o2 : IsOpen {y : RealFourSpace | 0 < y 2} := isOpen_lt continuous_const (coordProj 2).continuous
  have o2' : IsOpen {y : RealFourSpace | y 2 < 0} := isOpen_lt (coordProj 2).continuous continuous_const
  have o0 : IsOpen {y : RealFourSpace | 1 < |y 0|} :=
    isOpen_lt continuous_const (continuous_abs.comp (coordProj 0).continuous)
  rcases lt_trichotomy (x 2) 0 with h2 | h2 | h2
  · have e : argOneForm =ᶠ[𝓝 x] -(fderiv ℝ argStepFirstCoord) := by
      filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds h3, o2'.mem_nhds h2] with y hy1 hy2
      exact (argOneForm_eq_fderiv_argStep_of_three_lt_norm y hy1).2.1 hy2
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
    exact (hB x).trans (le_max_right _ _)
  · have h0 : 1 < |x 0| := by
      have := Complex.norm_le_abs_re_add_abs_im (evenCoordsToComplex x)
      rw [evenCoordsToComplex_re, evenCoordsToComplex_im, h2, abs_zero, add_zero] at this; linarith
    have e : argOneForm =ᶠ[𝓝 x] fun _ => (0 : RealFourSpace →L[ℝ] ℝ) := by
      filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds h3, o0.mem_nhds h0] with y hy1 hy2
      exact (argOneForm_eq_fderiv_argStep_of_three_lt_norm y hy1).2.2 hy2
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact le_max_of_le_right hB0
  · have e : argOneForm =ᶠ[𝓝 x] fderiv ℝ argStepFirstCoord := by
      filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds h3, o2.mem_nhds h2] with y hy1 hy2
      exact (argOneForm_eq_fderiv_argStep_of_three_lt_norm y hy1).1 hy2
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hB x).trans (le_max_right _ _)

end AngularFormPrimitive
end MonopoleEquations
