import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

theorem norm_smul_sub_smul_le {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a a' : ℝ) (v v' : E) :
    ‖a • v - a' • v'‖ ≤ |a - a'| * ‖v‖ + |a'| * ‖v - v'‖ := by
  have : a • v - a' • v' = (a - a') • v + a' • (v - v') := by rw [sub_smul, smul_sub]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem norm_smul_sub_smul_le_of_ne_zero {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a a' : ℝ} {v v' : E} {L M d : ℝ}
    (hL : 0 ≤ L) (hd : 0 ≤ d) (ha : |a - a'| ≤ L * d) (hM : |a'| ≤ M) (hv : a ≠ 0 → ‖v‖ ≤ M)
    (hv' : a' ≠ 0 → ‖v'‖ ≤ M) (hvv : a ≠ 0 → a' ≠ 0 → ‖v - v'‖ ≤ L * d) :
    ‖a • v - a' • v'‖ ≤ 2 * M * L * d := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hLd : 0 ≤ L * d := mul_nonneg hL hd
  by_cases h : a = 0 <;> by_cases h' : a' = 0
  · subst h h'; simp; positivity
  · subst h
    rw [zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    have : |a'| ≤ L * d := by simpa using ha
    nlinarith [norm_nonneg v', hv' h', abs_nonneg a']
  · subst h'
    rw [zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
    have : |a| ≤ L * d := by simpa using ha
    nlinarith [norm_nonneg v, hv h, abs_nonneg a]
  · refine (norm_smul_sub_smul_le a a' v v').trans ?_
    nlinarith [norm_nonneg v, hv h, abs_nonneg (a - a'), abs_nonneg a', hvv h h', norm_nonneg (v - v')]

theorem dist_integral_le_mul_measure_of_support {A Θ E : Type} [PseudoMetricSpace A] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Θ) (F : A → Θ → E) (U : Set A) (K : Set Θ) (hK : MeasurableSet K)
    (hKf : μ K < ⊤) (L : ℝ) (hint : ∀ x ∈ U, Integrable (F x) μ) (h0 : ∀ x ∈ U, ∀ᵐ θ ∂μ, θ ∉ K → F x θ = 0)
    (hF : ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K, ‖F x θ - F x' θ‖ ≤ L * dist x x') :
    ∀ x ∈ U, ∀ x' ∈ U, dist (∫ θ, F x θ ∂μ) (∫ θ, F x' θ ∂μ) ≤ (L * μ.real K) * dist x x' := by
  intro x hx x' hx'
  rw [dist_eq_norm, ← integral_sub (hint x hx) (hint x' hx')]
  have hi : Integrable (K.indicator fun _ => L * dist x x') μ :=
    (integrableOn_const (C := L * dist x x') (hs := hKf.ne)).integrable_indicator hK
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [h0 x hx, h0 x' hx'] with θ h1 h2
    by_cases hθ : θ ∈ K
    · simp only [indicator_of_mem hθ]; exact hF x hx x' hx' θ hθ
    · simp [indicator_of_notMem hθ, h1 hθ, h2 hθ]
  · rw [integral_indicator hK, setIntegral_const, smul_eq_mul]; apply le_of_eq; ring

theorem dist_sum_le_sum_mul {A E ι : Type} [PseudoMetricSpace A] [SeminormedAddCommGroup E] (s : Finset ι)
    (f : ι → A → E) (U : Set A) (L : ι → ℝ)
    (h : ∀ i ∈ s, ∀ x ∈ U, ∀ x' ∈ U, dist (f i x) (f i x') ≤ L i * dist x x') :
    ∀ x ∈ U, ∀ x' ∈ U, dist (∑ i ∈ s, f i x) (∑ i ∈ s, f i x') ≤ (∑ i ∈ s, L i) * dist x x' := by
  intro x hx x' hx'
  rw [Finset.sum_mul]
  exact dist_sum_sum_le_of_le s fun i hi => h i hi x hx x' hx'

theorem exists_nnreal_dist_controlled_of_dist_le {A E : Type} [PseudoMetricSpace A] [PseudoMetricSpace E] {f : A → E} {U : Set A} {L : ℝ}
    (h : ∀ x ∈ U, ∀ x' ∈ U, dist (f x) (f x') ≤ L * dist x x') : ∃ L' : ℝ≥0, LipschitzOnWith L' f U := by
  refine ⟨L.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => (h x hx x' hx').trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg

theorem norm_le_sum_abs_coord {ι : Type} [Fintype ι] (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

theorem exists_abs_sub_le_and_abs_le_of_isSmoothTestFunction {m : ℕ} {Ψ : StandardInnerSpace m → ℝ} (h : IsSmoothTestFunction Ψ) :
    ∃ C, 0 ≤ C ∧ (∀ x y, |Ψ x - Ψ y| ≤ C * ‖x - y‖) ∧ ∀ x, |Ψ x| ≤ C := by
  obtain ⟨C1, h1⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.2 h.1 (by simp)
  obtain ⟨C2, h2⟩ := h.2.exists_bound_of_continuous h.1.continuous
  refine ⟨max C1 C2, le_max_of_le_left C1.2, fun x y => ?_, fun x => ?_⟩
  · have := h1.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (h2 x).trans (le_max_right _ _)

theorem contDiff_moments (k L J : ℕ) : ContDiff ℝ 1 (FrameSamples.moments (r := k) (L := L) J) := by
  unfold FrameSamples.moments
  refine (PiLp.contDiff_toLp (p := 2)).comp ?_
  refine contDiff_pi.2 fun I => contDiff_prod fun i _ => ?_
  exact (EuclideanSpace.proj (I.2 i) : FrameSamples k L →L[ℝ] ℝ).contDiff

theorem exists_norm_moments_sub_le (k L J : ℕ) (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ X Y : FrameSamples k L, ‖X‖ ≤ b → ‖Y‖ ≤ b →
    ‖FrameSamples.moments J X - FrameSamples.moments J Y‖ ≤ C * ‖X - Y‖ := by
  obtain ⟨C, hC⟩ := (contDiff_moments k L J).contDiffOn.exists_lipschitzOnWith (s := closedBall 0 b) one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨C, C.2, fun X Y hX hY => ?_⟩
  have := hC.dist_le_mul X (by simpa using hX) Y (by simpa using hY)
  rwa [dist_eq_norm, dist_eq_norm] at this

theorem exists_norm_moments_le (k L J : ℕ) (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ X : FrameSamples k L, ‖X‖ ≤ b → ‖FrameSamples.moments J X‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : FrameSamples k L) b).exists_bound_of_continuousOn
    (contDiff_moments k L J).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun X hX => (hC X (by simpa using hX)).trans (le_max_left _ _)⟩

theorem norm_smul_moments_sub_le {m k L J : ℕ} {Ψ : StandardInnerSpace m → ℝ} {CΨ Cp Bp b Lw Lc Ls Ma d : ℝ}
    (hΨl : ∀ x y, |Ψ x - Ψ y| ≤ CΨ * ‖x - y‖) (hΨb : ∀ x, |Ψ x| ≤ CΨ)
    (hCp : ∀ X Y : FrameSamples k L, ‖X‖ ≤ b → ‖Y‖ ≤ b → ‖FrameSamples.moments J X - FrameSamples.moments J Y‖ ≤ Cp * ‖X - Y‖)
    (hBp : ∀ X : FrameSamples k L, ‖X‖ ≤ b → ‖FrameSamples.moments J X‖ ≤ Bp) (hC0 : 0 ≤ CΨ) (hBp0 : 0 ≤ Bp)
    (hLw : 0 ≤ Lw) (hLc : 0 ≤ Lc) (hLs : 0 ≤ Ls) (hCp0 : 0 ≤ Cp) (hd : 0 ≤ d) {a a' : ℝ} {cv cv' : StandardInnerSpace m}
    {Y Y' : FrameSamples k L} (ha : |a - a'| ≤ Lw * d) (hMa : |a'| ≤ Ma) (hY : a ≠ 0 → ‖Y‖ ≤ b)
    (hY' : a' ≠ 0 → ‖Y'‖ ≤ b) (hc : a ≠ 0 → a' ≠ 0 → ‖cv - cv'‖ ≤ Lc * d)
    (hs : a ≠ 0 → a' ≠ 0 → ‖Y - Y'‖ ≤ Ls * d) :
    ‖(a * Ψ cv) • FrameSamples.moments J Y - (a' * Ψ cv') • FrameSamples.moments J Y'‖ ≤
      2 * max Ma (CΨ * Bp) * (Lw + CΨ * Bp * Lc + CΨ * Cp * Ls) * d := by
  rw [mul_smul, mul_smul]
  have hv : ∀ {c : StandardInnerSpace m} {Z : FrameSamples k L}, ‖Z‖ ≤ b → ‖Ψ c • FrameSamples.moments J Z‖ ≤ max Ma (CΨ * Bp) := by
    intro c Z hZ
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hΨb c) (hBp Z hZ) (norm_nonneg _) hC0).trans (le_max_right _ _)
  refine norm_smul_sub_smul_le_of_ne_zero (by positivity) hd ?_ (hMa.trans (le_max_left _ _)) (fun h => hv (hY h)) (fun h => hv (hY' h))
    fun h h' => ?_
  · refine ha.trans (mul_le_mul_of_nonneg_right ?_ hd)
    have : 0 ≤ CΨ * Bp * Lc + CΨ * Cp * Ls := by positivity
    linarith
  · refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have e1 := mul_le_mul ((hΨl cv cv').trans (mul_le_mul_of_nonneg_left (hc h h') hC0)) (hBp Y (hY h))
      (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul (hΨb cv') ((hCp Y Y' (hY h) (hY' h')).trans (mul_le_mul_of_nonneg_left (hs h h') hCp0))
      (norm_nonneg _) hC0
    have : CΨ * (Lc * d) * Bp + CΨ * (Cp * (Ls * d)) ≤ (Lw + CΨ * Bp * Lc + CΨ * Cp * Ls) * d := by
      nlinarith [mul_nonneg hLw hd]
    linarith

end MonopoleEquations.MomentDistControlledDependence
