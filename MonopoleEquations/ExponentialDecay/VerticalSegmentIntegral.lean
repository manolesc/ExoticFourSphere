import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace VerticalSegmentIntegral
open PlanarFieldEquations

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def verticalSegmentIntegral (G : ℂ → F) (s : ℝ) : F := ∫ θ in (0 : ℝ)..Real.pi, G (s + θ * Complex.I)

lemma isOpen_leftHalfPlane (s₁ : ℝ) : IsOpen (leftHalfPlane s₁) := isOpen_lt Complex.continuous_re continuous_const

lemma add_mul_I_mem_leftHalfPlane {s₁ s : ℝ} (hs : s < s₁) (θ : ℝ) : ((s : ℂ) + θ * Complex.I) ∈ leftHalfPlane s₁ := by
  simp [leftHalfPlane, hs]

lemma add_pi_mul_I_mem_leftHalfPlane {s₁ : ℝ} {w : ℂ} (hw : w ∈ leftHalfPlane s₁) : w + Real.pi * Complex.I ∈ leftHalfPlane s₁ := by
  simpa [leftHalfPlane] using hw

lemma continuous_comp_vertical_line {G : ℂ → F} {s₁ s : ℝ} (hG : ContinuousOn G (leftHalfPlane s₁)) (hs : s < s₁) :
    Continuous (fun θ : ℝ => G (s + θ * Complex.I)) :=
  hG.comp_continuous (by fun_prop) (fun θ => add_mul_I_mem_leftHalfPlane hs θ)

lemma contDiffOn_fderiv_apply {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z v) (leftHalfPlane s₁) :=
  (hG.fderiv_of_isOpen (isOpen_leftHalfPlane s₁) (m := ∞) (by simp)).clm_apply contDiffOn_const

lemma contDiffOn_derivAlongReal {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) :
    ContDiffOn ℝ ∞ (derivAlongReal G) (leftHalfPlane s₁) := contDiffOn_fderiv_apply hG 1

lemma contDiffOn_derivAlongImag {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) :
    ContDiffOn ℝ ∞ (derivAlongImag G) (leftHalfPlane s₁) := contDiffOn_fderiv_apply hG Complex.I

lemma differentiableAt_of_mem_leftHalfPlane {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {z : ℂ} (hz : z ∈ leftHalfPlane s₁) :
    DifferentiableAt ℝ G z :=
  (hG.differentiableOn (by simp)).differentiableAt ((isOpen_leftHalfPlane s₁).mem_nhds hz)

lemma hasDerivAt_horizontal_derivAlongReal {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {x : ℝ} (hx : x < s₁)
    (θ : ℝ) : HasDerivAt (fun x : ℝ => G (x + θ * Complex.I)) (derivAlongReal G (x + θ * Complex.I)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + θ * Complex.I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const (θ * Complex.I)
  exact (differentiableAt_of_mem_leftHalfPlane hG (add_mul_I_mem_leftHalfPlane hx θ)).hasFDerivAt.comp_hasDerivAt x h1

lemma hasDerivAt_vertical_derivAlongImag {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁)
    (θ : ℝ) : HasDerivAt (fun θ : ℝ => G (s + θ * Complex.I)) (derivAlongImag G (s + θ * Complex.I)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ) + θ * Complex.I) Complex.I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)
  exact (differentiableAt_of_mem_leftHalfPlane hG (add_mul_I_mem_leftHalfPlane hs θ)).hasFDerivAt.comp_hasDerivAt θ h1

lemma hasDerivAt_verticalSegmentIntegral {G : ℂ → F} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {s : ℝ} (hs : s < s₁) :
    HasDerivAt (verticalSegmentIntegral G) (verticalSegmentIntegral (derivAlongReal G) s) s := by
  set ε := (s₁ - s) / 2 with hε
  have ε_pos : 0 < ε := by rw [hε]; linarith
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
      (Set.Icc (s - ε) (s + ε) ×ˢ Set.Icc 0 Real.pi)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
      (Set.Icc (s - ε) (s + ε) ×ˢ Set.Icc 0 Real.pi)) ⊆ leftHalfPlane s₁ := by
    rintro _ ⟨⟨x, θ⟩, ⟨hx, _⟩, rfl⟩
    exact add_mul_I_mem_leftHalfPlane (by rw [hε] at hx; linarith [hx.2]) θ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((contDiffOn_derivAlongReal hG).continuousOn.mono hKs)
  have hball : ∀ x ∈ ball s ε, x < s₁ ∧ x ∈ Set.Icc (s - ε) (s + ε) := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    refine ⟨by rw [hε] at hx; linarith [hx.2], by constructor <;> linarith [hx.1, hx.2]⟩
  have hΙ : ∀ θ, θ ∈ Set.uIoc (0 : ℝ) Real.pi → θ ∈ Set.Icc 0 Real.pi := by
    intro θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    exact ⟨hθ.1.le, hθ.2⟩
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (a := 0) (b := Real.pi) (F := fun (x θ : ℝ) => G (x + θ * Complex.I))
    (F' := fun (x θ : ℝ) => derivAlongReal G (x + θ * Complex.I)) (bound := fun _ => C) (ball_mem_nhds s ε_pos)
    (by
      filter_upwards [Iio_mem_nhds hs] with x hx
      exact (continuous_comp_vertical_line hG.continuousOn hx).aestronglyMeasurable)
    ((continuous_comp_vertical_line hG.continuousOn hs).intervalIntegrable _ _)
    ((continuous_comp_vertical_line (contDiffOn_derivAlongReal hG).continuousOn hs).aestronglyMeasurable)
    (ae_of_all _ fun θ hθ x hx => hC _ ⟨(x, θ), ⟨(hball x hx).2, hΙ θ hθ⟩, rfl⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ x hx => hasDerivAt_horizontal_derivAlongReal hG (hball x hx).1 θ)
  exact this.2

lemma contDiffOn_verticalSegmentIntegral (k : ℕ) : ∀ {G : ℂ → F} {s₁ : ℝ}, ContDiffOn ℝ ∞ G (leftHalfPlane s₁) →
    ContDiffOn ℝ k (verticalSegmentIntegral G) (Set.Iio s₁) := by
  induction k with
  | zero =>
    intro G s₁ hG
    simp only [CharP.cast_eq_zero, contDiffOn_zero]
    exact fun x hx => (hasDerivAt_verticalSegmentIntegral hG hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro G s₁ hG
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun x hx => (hasDerivAt_verticalSegmentIntegral hG hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (contDiffOn_derivAlongReal hG)).congr fun x hx => (hasDerivAt_verticalSegmentIntegral hG hx).deriv
end

lemma integral_inner_le_sqrt_mul_sqrt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : ℝ → E}
    (hu : Continuous u) (hv : Continuous v) :
    |∫ θ in (0 : ℝ)..Real.pi, ⟪u θ, v θ⟫| ≤
      √(∫ θ in (0 : ℝ)..Real.pi, ‖u θ‖ ^ 2) * √(∫ θ in (0 : ℝ)..Real.pi, ‖v θ‖ ^ 2) := by
  set A := ∫ θ in (0 : ℝ)..Real.pi, ‖u θ‖ ^ 2
  set B := ∫ θ in (0 : ℝ)..Real.pi, ‖v θ‖ ^ 2
  set C := ∫ θ in (0 : ℝ)..Real.pi, ⟪u θ, v θ⟫
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity
  have key : ∀ x : ℝ, 0 ≤ B * (x * x) + 2 * C * x + A := by
    intro x
    have h0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖u θ + x • v θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => by positivity
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, ‖u θ + x • v θ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, (‖u θ‖ ^ 2 + (2 * x) * ⟪u θ, v θ⟫ + (x * x) * ‖v θ‖ ^ 2) := by
      congr 1; funext θ
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hi1 : IntervalIntegrable (fun θ => ‖u θ‖ ^ 2) volume 0 Real.pi :=
      (by fun_prop : Continuous fun θ => ‖u θ‖ ^ 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => (2 * x) * ⟪u θ, v θ⟫) volume 0 Real.pi :=
      ((hu.inner hv).const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => (x * x) * ‖v θ‖ ^ 2) volume 0 Real.pi :=
      (by fun_prop : Continuous fun θ => (x * x) * ‖v θ‖ ^ 2).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have hC2 : C ^ 2 ≤ A * B := by nlinarith
  calc |C| ≤ √(A * B) := Real.abs_le_sqrt hC2
    _ = √A * √B := Real.sqrt_mul hA B

end VerticalSegmentIntegral
end MonopoleEquations
