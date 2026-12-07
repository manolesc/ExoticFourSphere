import MonopoleEquations.APrioriEstimates.APrioriHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

section
theorem stepCutoff_eq_one_of_le {a t : ℝ} (h : t ≤ a) : stepCutoff a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem stepCutoff_eq_zero_of_add_one_le {a t : ℝ} (h : a + 1 ≤ t) : stepCutoff a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem stepCutoff_nonneg (a t : ℝ) : 0 ≤ stepCutoff a t := Real.smoothTransition.nonneg _
theorem stepCutoff_le_one (a t : ℝ) : stepCutoff a t ≤ 1 := Real.smoothTransition.le_one _
theorem stepCutoff_mono {a b t : ℝ} (h : a ≤ b) : stepCutoff a t ≤ stepCutoff b t :=
  Real.smoothTransition.monotone (by linarith)
theorem smoothStepUp_eq_one_of_le {a t : ℝ} (h : a ≤ t) : smoothStepUp a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem smoothStepUp_eq_zero_of_le_sub {a t : ℝ} (h : t ≤ a - 1 / 4) : smoothStepUp a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem smoothStepUp_nonneg (a t : ℝ) : 0 ≤ smoothStepUp a t := Real.smoothTransition.nonneg _

theorem exists_abs_deriv_smoothTransition_le : ∃ cs : ℝ, 0 ≤ cs ∧ ∀ t, |deriv Real.smoothTransition t| ≤ cs := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  rcases le_or_gt t 1 with h1 | h1
  · exact (hM t ⟨h0, h1⟩).trans (le_max_left _ _)
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem covariantDeriv_stepCutoff_comp {e : Frame} {h : RealFourSpace → ℝ} {x : RealFourSpace} (hd : DifferentiableAt ℝ h x) (b : ℝ) :
    covariantDeriv e (0 : Connection ℝ) (fun y => stepCutoff b (h y)) x =
      (-deriv Real.smoothTransition (b + 1 - h x)) • covariantDeriv e (0 : Connection ℝ) h x := by
  have hf : HasFDerivAt (fun y => stepCutoff b (h y))
      (deriv Real.smoothTransition (b + 1 - h x) • ((0 : RealFourSpace →L[ℝ] ℝ) - fderiv ℝ h x)) x :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.hasDerivAt.comp_hasFDerivAt x
      ((hasFDerivAt_const (b + 1) x).sub hd.hasFDerivAt)
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hf.fderiv]

theorem norm_covariantDeriv_stepCutoff_comp_le {e : Frame} {h : RealFourSpace → ℝ} {x : RealFourSpace} (hd : DifferentiableAt ℝ h x) (b : ℝ)
    {cs : ℝ} (hcs : ∀ t, |deriv Real.smoothTransition t| ≤ cs) :
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => stepCutoff b (h y)) x‖ ≤ cs * ‖covariantDeriv e (0 : Connection ℝ) h x‖ := by
  rw [covariantDeriv_stepCutoff_comp hd, norm_smul, Real.norm_eq_abs, abs_neg]
  exact mul_le_mul_of_nonneg_right (hcs _) (norm_nonneg _)
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩
theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_const_mul (k : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => k * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩
theorem isContinuous_congr {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (h : ∀ a x, g a x = f a x) : 𝒜.IsContinuous g := by
  have : g = f := funext fun a => funext fun x => h a x
  rw [this]; exact hf
theorem tsupport_subset_of_isClosed {f : X → ℝ} {F : Set X} (hF : IsClosed F) (h : ∀ p, f p ≠ 0 → p ∈ F) :
    tsupport f ⊆ F :=
  closure_minimal (fun p hp => h p hp) hF
end

end LocalIntegralEstimate
end MonopoleEquations
