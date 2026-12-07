import MonopoleEquations.ExponentialDecay.ShiftedPotentialDerivBounds
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace UniformIteratedDerivBounds

theorem iteratedFDerivNorm_const_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (i : ℕ) (x : ℂ) :
    iteratedFDerivNorm i (fun _ : ℂ => c) x ≤ ‖c‖ := by
  cases i with
  | zero =>
    show ‖iteratedFDeriv ℝ 0 (fun _ : ℂ => c) x‖ ≤ ‖c‖
    rw [norm_iteratedFDeriv_zero]
  | succ n =>
    show ‖iteratedFDeriv ℝ (n + 1) (fun _ : ℂ => c) x‖ ≤ ‖c‖
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    simp

theorem exp_two_coneExponent_mul_re_le (τ s₁ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : 0 ≤ s₁) (w : ℂ) (hw : w.re ≤ s₁) :
    Real.exp (2 * coneExponent τ * w.re) ≤ Real.exp (2 * s₁) := by
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ coneExponent τ := by simp only [coneExponent]; linarith [hτ.1]
  have h2 : coneExponent τ ≤ 1 := by simp only [coneExponent]; linarith [hτ.2]
  rcases le_total w.re 0 with h | h
  · nlinarith
  · nlinarith

theorem exists_uniform_iteratedFDerivBoundedOn [Fact LocalHigherOrderBoundsInGauge] [Fact TransitionFunctionBounds] [Fact MetricCoefficientsBounded] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    (t₀ t' : ℝ) (ht₀ : 1 ≤ t₀) (ht' : 2 < t') (M Y s₁ μ : ℝ) (hs₁ : 0 ≤ s₁) (hμ : 0 < μ) (j : ℕ) :
    ∃ K, ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u → ∀ w : ℂ, w.re ≤ s₁ →
      IteratedFDerivBoundedOn j K (potentialIm (cylinderMetric τ) u) {w} ∧ IteratedFDerivBoundedOn j K (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K (spinorField u) {w} := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ y ∈ closedBall (0 : Fin 4 → ℝ) Y, ‖torusVector y‖ ≤ T := by
    have hc : Continuous torusVector := by unfold torusVector; fun_prop
    exact (isCompact_closedBall (0 : Fin 4 → ℝ) Y).exists_bound_of_continuousOn hc.continuousOn
  have hAh : ∀ (j : ℕ) (K₀ : ℝ), ∃ K, ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u →
      (∀ w : ℂ, w.re ≤ s₁ → IteratedFDerivBoundedOn j K₀ (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K₀ (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K₀ (spinorField u) {w}) →
      ∀ w : ℂ, w.re ≤ s₁ → IteratedFDerivBoundedOn j K (potentialIm (cylinderMetric τ) u) {w} := by
    intro j K₀
    obtain ⟨CA, hCA⟩ := iteratedFDerivNorm_shiftedPotentialIm_le_exp t₀ t' M Y s₁ μ hs₁ hμ j K₀
    refine ⟨|CA| * Real.exp (2 * s₁) + T, fun τ y u hu hf w hw i hi x hx => ?_⟩
    rw [Set.mem_singleton_iff.1 hx]
    have hU := isOpen_leftHalfPlane (s₁ + μ)
    have hwU : w ∈ leftHalfPlane (s₁ + μ) := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
    obtain ⟨hmU, -, -⟩ := (Fact.out : MetricCoefficientsBounded).1 (s₁ + μ) |>.choose_spec τ hu.parameter_mem_Icc
    have hσ : ContDiffOn ℝ ∞ (cylinderMetric τ).logConformalFactor (leftHalfPlane (s₁ + μ)) := hmU.contDiffOn_logConformalFactor.mono (Set.subset_univ _)
    have hApS : ContDiffOn ℝ ∞ (shiftedPotentialIm τ y u) (leftHalfPlane (s₁ + μ)) := (contDiffOn_potentialIm hσ hu.contDiffOn).add contDiffOn_const
    have e : potentialIm (cylinderMetric τ) u = fun z => shiftedPotentialIm τ y u z + (-torusVector y) := by
      ext1 z; simp [shiftedPotentialIm]
    have h1 := iteratedFDerivNorm_add_le hU hApS (contDiffOn_const (c := -torusVector y)) hwU i
    rw [← e] at h1
    have h2 := hCA τ y u hu hf i hi w hw
    have h3 := iteratedFDerivNorm_const_le (-torusVector y) i w
    rw [norm_neg] at h3
    have h4 : ‖torusVector y‖ ≤ T := hT y (by simpa using hu.norm_le)
    have h5 : CA * Real.exp (2 * coneExponent τ * w.re) ≤ |CA| * Real.exp (2 * s₁) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (exp_two_coneExponent_mul_re_le τ s₁ hu.parameter_mem_Icc hs₁ w hw) (abs_nonneg _))
    change iteratedFDerivNorm i (potentialIm (cylinderMetric τ) u) w ≤ _
    linarith
  induction j with
  | zero =>
    obtain ⟨K, hK⟩ := hAh 0 M
    have hM : ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u → ∀ w : ℂ, w.re ≤ s₁ →
        IteratedFDerivBoundedOn 0 M (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn 0 M (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn 0 M (spinorField u) {w} := by
      intro τ y u hu w hw
      have hwU : w ∈ leftHalfPlane (s₁ + μ) := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
      obtain ⟨-, -, hp, h1, h3⟩ := hu.fieldEquations_eq_zero w hwU
      refine ⟨fun i hi x hx => ?_, fun i hi x hx => ?_, fun i hi x hx => ?_⟩ <;>
      · rw [Set.mem_singleton_iff.1 hx, Nat.le_zero.1 hi, norm_iteratedFDeriv_zero]
        assumption
    refine ⟨max K M, fun τ y u hu w hw => ?_⟩
    obtain ⟨h1, h3, hp⟩ := hM τ y u hu w hw
    exact ⟨iteratedFDerivBoundedOn_mono (hK τ y u hu (hM τ y u hu) w hw) le_rfl (le_max_left _ _),
      iteratedFDerivBoundedOn_mono h1 le_rfl (le_max_right _ _), iteratedFDerivBoundedOn_mono h3 le_rfl (le_max_right _ _),
      iteratedFDerivBoundedOn_mono hp le_rfl (le_max_right _ _)⟩
  | succ j ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨CB, hCB⟩ := iteratedFDerivBoundedOn_succ_fiberPotentials_of_potentialIm t₀ t' ht₀ ht' M Y s₁ μ hμ j K
    obtain ⟨KA, hKA⟩ := hAh (j + 1) CB
    have hf : ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u → ∀ w : ℂ, w.re ≤ s₁ →
        IteratedFDerivBoundedOn (j + 1) CB (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn (j + 1) CB (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn (j + 1) CB (spinorField u) {w} :=
      fun τ y u hu w hw => hCB τ y u hu w hw (hK τ y u hu w hw).1
    refine ⟨max KA CB, fun τ y u hu w hw => ?_⟩
    obtain ⟨h1, h3, hp⟩ := hf τ y u hu w hw
    exact ⟨iteratedFDerivBoundedOn_mono (hKA τ y u hu (hf τ y u hu) w hw) le_rfl (le_max_left _ _),
      iteratedFDerivBoundedOn_mono h1 le_rfl (le_max_right _ _), iteratedFDerivBoundedOn_mono h3 le_rfl (le_max_right _ _),
      iteratedFDerivBoundedOn_mono hp le_rfl (le_max_right _ _)⟩

end UniformIteratedDerivBounds

open UniformIteratedDerivBounds in
theorem uniformExpBoundsOnLeftHalfPlane_holds [Fact LocalHigherOrderBoundsInGauge] [Fact TransitionFunctionBounds] [Fact MetricCoefficientsBounded] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : UniformExpBoundsOnLeftHalfPlane := by
  intro t₀ t' ht₀ ht' M Y s₁ μ hs₁ hμ
  have hS := fun j => exists_uniform_iteratedFDerivBoundedOn t₀ t' ht₀ ht' M Y s₁ μ hs₁ hμ j
  choose K hK using hS
  have hA := fun j => iteratedFDerivNorm_shiftedPotentialIm_le_exp t₀ t' M Y s₁ μ hs₁ hμ j (K j)
  choose CA hCA using hA
  have hB := fun j => exists_iteratedFDerivBoundedOn_comp_prod (fun p : GaugeAlgebra × GaugeAlgebra => p) contDiff_id j (K j)
  choose Cb hCb using hB
  refine ⟨fun j => max (max (CA j) (Cb j)) (K j), fun τ hτ y u hy hsm hall hdec => ?_⟩
  have hu : SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u := ⟨hτ, hy, hsm, hall, hdec⟩
  have hU := isOpen_leftHalfPlane (s₁ + μ)
  refine ⟨fun j w hw => ?_, fun j w hw => ?_, fun j w hw => ?_⟩
  · have h := hCA j τ y u hu (fun w hw => (hK j τ y u hu w hw).2) j le_rfl w hw
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) (Real.exp_pos _).le)
  · have hwU : w ∈ leftHalfPlane (s₁ + μ) := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
    obtain ⟨-, h1, h3, -⟩ := hK j τ y u hu w hw
    have h := hCb j (firstFiberPotential u) (secondFiberPotential u) (leftHalfPlane (s₁ + μ)) w hU hwU (contDiffOn_firstFiberPotential hsm) (contDiffOn_secondFiberPotential hsm) h1 h3
    beta_reduce at h
    have := h j le_rfl w rfl
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact this.trans (le_max_of_le_left (le_max_right _ _))
  · obtain ⟨-, -, -, hp⟩ := hK j τ y u hu w hw
    have := hp j le_rfl w rfl
    simp only [zero_mul, Real.exp_zero, mul_one]
    exact this.trans (le_max_right _ _)

instance instFactUniformTipEstimate
    [Fact LocalHigherOrderBoundsInGauge] [Fact TransitionFunctionBounds] [Fact MetricCoefficientsBounded] [Fact FieldEquationsCoordFormulas] [Fact GaugeActionCoordFormulas] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact UniformExpBoundsOnLeftHalfPlane := ⟨uniformExpBoundsOnLeftHalfPlane_holds⟩

end MonopoleEquations
