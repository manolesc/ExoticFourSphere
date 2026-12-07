import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped RealInnerProductSpace ContDiff Topology Interval
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CircleOscillationL2
open PlanarFieldEquations

def leftHalfPlane (s₁ : ℝ) : Set ℂ := {w | w.re < s₁}

lemma isOpen_leftHalfPlane (s₁ : ℝ) : IsOpen (leftHalfPlane s₁) := isOpen_lt Complex.continuous_re continuous_const

def ofReIm (s θ : ℝ) : ℂ := (s : ℂ) + (θ : ℂ) * Complex.I

lemma ofReIm_re (s θ : ℝ) : (ofReIm s θ).re = s := by simp [ofReIm]

lemma ofReIm_mem_leftHalfPlane {s₁ s : ℝ} (hs : s < s₁) (θ : ℝ) : ofReIm s θ ∈ leftHalfPlane s₁ := by
  show (ofReIm s θ).re < s₁
  rw [ofReIm_re]; exact hs

lemma ofReIm_add_two_pi (s θ : ℝ) : ofReIm s (θ + 2 * Real.pi) = ofReIm s θ + 2 * Real.pi * Complex.I := by
  simp only [ofReIm]; push_cast; ring

lemma ofReIm_two_pi (s : ℝ) : ofReIm s (2 * Real.pi) = ofReIm s 0 + 2 * Real.pi * Complex.I := by
  simpa using ofReIm_add_two_pi s 0

lemma continuous_ofReIm_right (s : ℝ) : Continuous fun θ : ℝ => ofReIm s θ := by unfold ofReIm; fun_prop

lemma continuous_ofReIm : Continuous fun p : ℝ × ℝ => ofReIm p.1 p.2 := by unfold ofReIm; fun_prop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def verticalSegmentIntegral (G : ℂ → E) (s : ℝ) : E := ∫ θ in (0 : ℝ)..2 * Real.pi, G (ofReIm s θ)

lemma continuous_comp_ofReIm {G : ℂ → E} {s₁ s : ℝ} (hG : ContinuousOn G (leftHalfPlane s₁)) (hs : s < s₁) :
    Continuous fun θ : ℝ => G (ofReIm s θ) :=
  hG.comp_continuous (continuous_ofReIm_right s) (fun θ => ofReIm_mem_leftHalfPlane hs θ)

lemma hasDerivAt_comp_ofReIm_re {G : ℂ → E} {s θ : ℝ} (hG : DifferentiableAt ℝ G (ofReIm s θ)) :
    HasDerivAt (fun x : ℝ => G (ofReIm x θ)) (derivAlongReal G (ofReIm s θ)) s := by
  have h1 : HasDerivAt (fun x : ℝ => ofReIm x θ) 1 s := by
    have := ((hasDerivAt_id s).ofReal_comp).add_const ((θ : ℂ) * Complex.I)
    simpa [ofReIm] using this
  exact hG.hasFDerivAt.comp_hasDerivAt s h1

lemma hasDerivAt_comp_ofReIm_im {G : ℂ → E} {s θ : ℝ} (hG : DifferentiableAt ℝ G (ofReIm s θ)) :
    HasDerivAt (fun x : ℝ => G (ofReIm s x)) (derivAlongImag G (ofReIm s θ)) θ := by
  have h1 : HasDerivAt (fun x : ℝ => ofReIm s x) Complex.I θ := by
    have := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)
    simpa [ofReIm] using this
  exact hG.hasFDerivAt.comp_hasDerivAt θ h1

lemma differentiableAt_of_mem_leftHalfPlane {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {w : ℂ} (hw : w ∈ leftHalfPlane s₁) :
    DifferentiableAt ℝ G w :=
  (hG.differentiableOn (by simp) w hw).differentiableAt ((isOpen_leftHalfPlane s₁).mem_nhds hw)

lemma contDiffOn_fderiv {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) :
    ContDiffOn ℝ ∞ (fderiv ℝ G) (leftHalfPlane s₁) :=
  hG.fderiv_of_isOpen (isOpen_leftHalfPlane s₁) (le_of_eq rfl)

lemma contDiffOn_fderiv_apply {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun w => fderiv ℝ G w v) (leftHalfPlane s₁) :=
  (contDiffOn_fderiv hG).clm_apply contDiffOn_const

lemma contDiffOn_derivAlongReal {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) : ContDiffOn ℝ ∞ (derivAlongReal G) (leftHalfPlane s₁) :=
  contDiffOn_fderiv_apply hG 1

lemma contDiffOn_derivAlongImag {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) : ContDiffOn ℝ ∞ (derivAlongImag G) (leftHalfPlane s₁) :=
  contDiffOn_fderiv_apply hG Complex.I

lemma hasDerivAt_verticalSegmentIntegral [CompleteSpace E] {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {s : ℝ}
    (hs : s < s₁) : HasDerivAt (verticalSegmentIntegral G) (verticalSegmentIntegral (derivAlongReal G) s) s := by
  set ε := (s₁ - s) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set K := (fun p : ℝ × ℝ => ofReIm p.1 p.2) '' (Set.Icc (s - ε) (s + ε) ×ˢ Set.Icc 0 (2 * Real.pi))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image continuous_ofReIm
  have hKH : K ⊆ leftHalfPlane s₁ := by
    rintro _ ⟨⟨x, θ⟩, ⟨hx, _⟩, rfl⟩
    show (ofReIm x θ).re < s₁
    rw [ofReIm_re]; linarith [hx.2]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((contDiffOn_derivAlongReal hG).continuousOn.mono hKH)
  have hball : ∀ x ∈ ball s ε, x < s₁ := by
    intro x hx
    rw [mem_ball, Real.dist_eq] at hx
    have := (abs_lt.1 hx).2; linarith
  have hmem : ∀ x ∈ ball s ε, ∀ θ ∈ Ι (0 : ℝ) (2 * Real.pi), ofReIm x θ ∈ K := by
    intro x hx θ hθ
    rw [mem_ball, Real.dist_eq] at hx
    rw [Set.uIoc_of_le (by positivity)] at hθ
    refine ⟨(x, θ), ⟨⟨?_, ?_⟩, ⟨hθ.1.le, hθ.2⟩⟩, rfl⟩
    · linarith [(abs_lt.1 hx).1]
    · linarith [(abs_lt.1 hx).2]
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * Real.pi) (F := fun x θ => G (ofReIm x θ)) (F' := fun x θ => derivAlongReal G (ofReIm x θ))
    (x₀ := s) (s := ball s ε) (bound := fun _ => B) (ball_mem_nhds s hεpos)
    (by
      filter_upwards [ball_mem_nhds s hεpos] with x hx
      exact (continuous_comp_ofReIm hG.continuousOn (hball x hx)).aestronglyMeasurable)
    ((continuous_comp_ofReIm hG.continuousOn hs).intervalIntegrable _ _)
    ((continuous_comp_ofReIm (contDiffOn_derivAlongReal hG).continuousOn hs).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ hθ x hx => hB _ (hmem x hx θ hθ))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx => hasDerivAt_comp_ofReIm_re (differentiableAt_of_mem_leftHalfPlane hG (ofReIm_mem_leftHalfPlane (hball x hx) θ)))
  exact this.2

lemma contDiffOn_verticalSegmentIntegral [CompleteSpace E] (n : ℕ) : ∀ {G : ℂ → E} {s₁ : ℝ}, ContDiffOn ℝ ∞ G (leftHalfPlane s₁) →
    ContDiffOn ℝ n (verticalSegmentIntegral G) (Set.Iio s₁) := by
  induction n with
  | zero =>
    intro G s₁ hG
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun s hs => (hasDerivAt_verticalSegmentIntegral hG hs).continuousAt.continuousWithinAt
  | succ k ih =>
    intro G s₁ hG
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun s hs => (hasDerivAt_verticalSegmentIntegral hG hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (contDiffOn_derivAlongReal hG)).congr fun s hs => (hasDerivAt_verticalSegmentIntegral hG hs).deriv

lemma fderiv_apply_add_two_pi_mul_I_of_periodic {G : ℂ → E} {s₁ : ℝ}
    (hper : ∀ w : ℂ, w.re < s₁ → G (w + 2 * Real.pi * Complex.I) = G w) (v : ℂ) :
    ∀ w : ℂ, w.re < s₁ → fderiv ℝ G (w + 2 * Real.pi * Complex.I) v = fderiv ℝ G w v := by
  intro w hw
  have hev : G =ᶠ[𝓝 w] fun z => G (z + 2 * Real.pi * Complex.I) := by
    filter_upwards [(isOpen_leftHalfPlane s₁).mem_nhds (show w ∈ leftHalfPlane s₁ from hw)] with z hz
    exact (hper z hz).symm
  rw [hev.fderiv_eq, fderiv_comp_add_right]

lemma derivAlongReal_add_two_pi_mul_I_of_periodic {G : ℂ → E} {s₁ : ℝ}
    (hper : ∀ w : ℂ, w.re < s₁ → G (w + 2 * Real.pi * Complex.I) = G w) :
    ∀ w : ℂ, w.re < s₁ → derivAlongReal G (w + 2 * Real.pi * Complex.I) = derivAlongReal G w := fderiv_apply_add_two_pi_mul_I_of_periodic hper 1

lemma derivAlongReal_derivAlongImag_comm {G : ℂ → E} {s₁ : ℝ} (hG : ContDiffOn ℝ ∞ G (leftHalfPlane s₁)) {w : ℂ} (hw : w ∈ leftHalfPlane s₁) :
    derivAlongReal (derivAlongImag G) w = derivAlongImag (derivAlongReal G) w := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ G) w := differentiableAt_of_mem_leftHalfPlane (contDiffOn_fderiv hG) hw
  have e : ∀ u v : ℂ, fderiv ℝ (fun z => fderiv ℝ G z v) w u = fderiv ℝ (fderiv ℝ G) w u v := by
    intro u v
    rw [fderiv_clm_apply h2 (differentiableAt_const v)]
    simp
  have hs := (hG.contDiffAt ((isOpen_leftHalfPlane s₁).mem_nhds hw)).isSymmSndFDerivAt (n := ∞)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  show fderiv ℝ (fun z => fderiv ℝ G z Complex.I) w 1 = fderiv ℝ (fun z => fderiv ℝ G z 1) w Complex.I
  rw [e, e, hs]

end CircleOscillationL2
end MonopoleEquations
