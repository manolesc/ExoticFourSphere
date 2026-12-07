import MonopoleEquations.ControlledCharts.SmoothRampLogRatioTerm
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem traceSecondDeriv_logRatioTermAtZero_comp {A : ℝ} {u : ℂ → ℝ} {z : ℂ} (hA : 0 < A) (hu : IsSmoothNear u z) (hp : 0 < A + u z) :
    traceSecondDeriv (fun y => logRatioTermAtZero A (u y)) z = -2 / (A + u z) * traceSecondDeriv u z + 2 / (A + u z) ^ 2 * gradNormSq u z := by
  rw [(traceSecondDerivRules_holds.traceSecondDeriv_comp hu (isSmoothNear_logRatioTermAtZero hA hp)).1, deriv_logRatioTermAtZero hA hp, deriv_deriv_logRatioTermAtZero hA hp]

theorem le_traceSecondDeriv_logRatioTermAtZero_comp {A : ℝ} {u : ℂ → ℝ} {z : ℂ} (hA : 0 < A) (hu : IsSmoothNear u z) (hp : 0 < A + u z) :
    -2 / (A + u z) * traceSecondDeriv u z ≤ traceSecondDeriv (fun y => logRatioTermAtZero A (u y)) z := by
  rw [traceSecondDeriv_logRatioTermAtZero_comp hA hu hp]
  have := (traceSecondDerivRules_holds.abs_traceSecondDeriv_le u z).2.1
  have : 0 ≤ 2 / (A + u z) ^ 2 * gradNormSq u z := mul_nonneg (by positivity) this
  linarith

theorem isSmoothNear_re (z : ℂ) : IsSmoothNear (fun l : ℂ => l.re) z := isSmoothNear_of_contDiff Complex.reCLM.contDiff z

theorem isSmoothNear_and_derivs_affine_re (c d : ℝ) (z : ℂ) : IsSmoothNear (fun l : ℂ => c * l.re + d) z ∧ traceSecondDeriv (fun l : ℂ => c * l.re + d) z = 0 ∧
    gradNormSq (fun l : ℂ => c * l.re + d) z = c ^ 2 := by
  have hF : IsSmoothNear (fun x : ℝ => c * x + d) z.re := isSmoothNear_of_contDiff (by fun_prop) _
  have h := traceSecondDerivRules_holds.traceSecondDeriv_comp (isSmoothNear_re z) hF
  have e1 : deriv (fun x : ℝ => c * x + d) = fun _ => c := by funext x; simp
  have hr := traceSecondDerivRules_holds.traceSecondDeriv_re z
  refine ⟨isSmoothNear_comp hF (isSmoothNear_re z), ?_, ?_⟩
  · rw [h.1, e1, hr.1]; simp
  · rw [h.2, e1, hr.2]; simp

theorem continuousAt_traceSecondDeriv {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ ∞ u z) : ContinuousAt (traceSecondDeriv u) z := by
  have h2 : ContDiffAt ℝ 0 (iteratedFDeriv ℝ 2 u) z := hu.iteratedFDeriv_right
    (by first | (rw [zero_add]; exact WithTop.coe_le_coe.2 le_top) | (simp; exact WithTop.coe_le_coe.2 le_top) |
      (rw [zero_add]; exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) | (simp; done))
  have hc := h2.continuousAt
  have e : ∀ v : Fin 2 → ℂ, ContinuousAt (fun y => iteratedFDeriv ℝ 2 u y v) z := fun v =>
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ v).continuous.continuousAt).comp hc
  exact (e _).add (e _)

theorem continuousAt_fderiv {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ ∞ u z) : ContinuousAt (fderiv ℝ u) z :=
  (hu.fderiv_right (m := 0) (by norm_num)).continuousAt

theorem exists_pos_le_of_isCompact_of_pos {K : Set ℂ} {f : ℂ → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hp : ∀ x ∈ K, 0 < f x) : ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x, hp x hx, fun y hy => hmin hy⟩

theorem exists_abs_le_of_isCompact {K : Set ℂ} {f : ℂ → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => le_trans (hC x hx) (le_max_left _ _)⟩

theorem exists_bounds_slice_of_isSmoothNear_of_eq_zero {Rc : ComplexTwoSpace → ℝ} (hR : IsSmoothNear Rc 0) (h0 : Rc 0 = 0) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ < r →
    IsSmoothNear (fun s : ℂ => Rc (0, s)) s ∧ |Rc (0, s)| ≤ C * ‖s‖ ∧ ‖fderiv ℝ (fun s : ℂ => Rc (0, s)) s‖ ≤ C ∧
      |traceSecondDeriv (fun s : ℂ => Rc (0, s)) s| ≤ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hR
  set ρ : ℂ → ℝ := fun s => Rc (0, s) with hρdef
  have hemb : ∀ s : ℂ, ContDiffAt ℝ ∞ (fun s : ℂ => ((0 : ℂ), s)) s := fun s =>
    contDiffAt_const.prodMk contDiffAt_id
  have hρ : ∀ s : ℂ, ‖s‖ < ε → ContDiffAt ℝ ∞ ρ s := fun s hs =>
    (hball (by simpa [dist_zero_right, Prod.norm_def] using hs)).comp s (hemb s)
  set r := ε / 2
  have hK : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
  have hsub : ∀ s ∈ closedBall (0 : ℂ) r, ‖s‖ < ε := fun s hs => by
    simp only [mem_closedBall, dist_zero_right] at hs
    have : ‖s‖ ≤ ε / 2 := hs
    linarith
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ ρ)
    fun s hs => (continuousAt_fderiv (hρ s (hsub s hs))).continuousWithinAt
  obtain ⟨C2, -, hC2⟩ := exists_abs_le_of_isCompact hK (f := traceSecondDeriv ρ) fun s hs => (continuousAt_traceSecondDeriv (hρ s (hsub s hs))).continuousWithinAt
  set C := max (max C1 C2) 0
  refine ⟨r, C, by positivity, le_max_right _ _, fun s hs => ?_⟩
  have hsK : s ∈ closedBall (0 : ℂ) r := by simp [le_of_lt hs]
  refine ⟨?_, ?_, le_trans (hC1 s hsK) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (hC2 s hsK) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  · have hs' : ‖s‖ < ε := hsub s hsK
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs')] with y hy
    exact hρ y (mem_ball_zero_iff.1 hy)
  · have hmv := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le (f := ρ) (C := C)
      (fun x hx => (hρ x (hsub x hx)).differentiableAt (by simp))
      (fun x hx => le_trans (hC1 x hx) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (mem_closedBall_self (by positivity)) hsK
    have e0 : ρ 0 = 0 := by simp [hρdef, ← h0]; rfl
    simpa [e0] using hmv

end MonopoleEquations.LogEndCoordinateBounds
