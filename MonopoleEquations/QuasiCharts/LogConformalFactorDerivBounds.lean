import MonopoleEquations.QuasiCharts.CoshWeightBounds
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace CoshWeights
open TubeModelGeometry

theorem exists_bound_iteratedFDeriv_of_eq_zero_of_one_le_norm (f : ℂ → ℝ) (hf : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) (h0 : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (c : ℝ) (hc : 0 < c) (j : ℕ) : ∃ C, ∀ z, c ≤ ‖z‖ → ‖iteratedFDeriv ℝ j f z‖ ≤ C := by
  set K : Set ℂ := {z | c ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hKdef
  have hcl : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hsub : K ⊆ Metric.closedBall 0 2 := fun z hz => by simpa using hz.2
  have hK : IsCompact K := (isCompact_closedBall 0 2).of_isClosed_subset hcl hsub
  have hcont : ContinuousOn (iteratedFDeriv ℝ j f) K := fun z hz => by
    have hz0 : z ≠ 0 := by
      intro h; have h1 := hz.1; rw [h, norm_zero] at h1; linarith
    exact ((hf z hz0).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, fun z hz => ?_⟩
  rcases le_or_gt ‖z‖ 2 with h2 | h2
  · exact (hC z ⟨hz, h2⟩).trans (le_max_left _ _)
  · have hev : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_norm (z := z) (r := 1) (by linarith)] with w hw
      exact h0 w hw.le
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp

theorem contDiff_log_coshReWeight_sub_log_cosh_re : ContDiff ℝ ∞ (fun w : ℂ => Real.log (coshReWeight w) - Real.log (Real.cosh w.re)) :=
  (contDiff_coshReWeight.log fun w => (lt_of_lt_of_le one_pos (one_le_coshReWeight w)).ne').sub
    ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).log fun w => (Real.cosh_pos _).ne')

theorem contDiff_log_coshImWeight_sub_log_cosh_im : ContDiff ℝ ∞ (fun w : ℂ => Real.log (coshImWeight w) - Real.log (Real.cosh w.im)) :=
  (contDiff_coshImWeight.log fun w => (lt_of_lt_of_le one_pos (one_le_coshImWeight w)).ne').sub
    ((Real.contDiff_cosh.comp Complex.imCLM.contDiff).log fun w => (Real.cosh_pos _).ne')

theorem exists_bound_iteratedFDeriv_logConformalFactor_logWeights (c : ℝ) (j : ℕ) (hc : 0 < c) : ∃ C, ∀ z, c ≤ ‖z‖ → ‖iteratedFDeriv ℝ j logConformalFactor z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ j (fun w => Real.log (coshReWeight w) - Real.log (Real.cosh w.re)) z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ j (fun w => Real.log (coshImWeight w) - Real.log (Real.cosh w.im)) z‖ ≤ C := by
  obtain ⟨C1, h1⟩ := exists_bound_iteratedFDeriv_of_eq_zero_of_one_le_norm logConformalFactor (fun z hz => contDiffAt_logConformalFactor hz) (fun z hz => logConformalFactor_eq_zero_of_one_le_norm hz) c hc j
  obtain ⟨C2, h2⟩ := exists_bound_iteratedFDeriv_of_eq_zero_of_one_le_norm _ (fun z _ => contDiff_log_coshReWeight_sub_log_cosh_re.contDiffAt)
    (fun z hz => by rw [coshReWeight_eq_cosh_re_of_one_le_norm hz, sub_self]) c hc j
  obtain ⟨C3, h3⟩ := exists_bound_iteratedFDeriv_of_eq_zero_of_one_le_norm _ (fun z _ => contDiff_log_coshImWeight_sub_log_cosh_im.contDiffAt)
    (fun z hz => by rw [coshImWeight_eq_cosh_im_of_one_le_norm hz, sub_self]) c hc j
  refine ⟨max C1 (max C2 C3), fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact (h1 z hz).trans (le_max_left _ _)
  · exact (h2 z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L ((piLpProj ℝ 0 : RealFourSpace →L[ℝ] ℝ).prod (piLpProj ℝ 2))

theorem evenCoordsToComplexCLM_apply (x : RealFourSpace) : evenCoordsToComplexCLM x = evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplexCLM, evenCoordsToComplex]

theorem norm_evenCoordsToComplex_le (x : RealFourSpace) : ‖evenCoordsToComplex x‖ ≤ ‖x‖ := by
  have h1 : ‖evenCoordsToComplex x‖ ^ 2 = x 0 ^ 2 + x 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [evenCoordsToComplex]; ring
  have h2 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_four] at h2
  have : ‖evenCoordsToComplex x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h1, h2]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem norm_evenCoordsToComplexCLM_le_one : ‖evenCoordsToComplexCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [evenCoordsToComplexCLM_apply, one_mul]; exact norm_evenCoordsToComplex_le x

theorem evenCoordsToComplex_complexToEvenCoords (z : ℂ) : evenCoordsToComplex (complexToEvenCoords z) = z := by
  apply Complex.ext <;> simp [evenCoordsToComplex, complexToEvenCoords]

end CoshWeights
end MonopoleEquations
