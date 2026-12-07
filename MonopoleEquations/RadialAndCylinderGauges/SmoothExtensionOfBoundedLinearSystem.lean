import MonopoleEquations.RadialAndCylinderGauges.DifferentiableExtensionAtOrigin
open scoped ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
namespace PuncturedDiscSmoothExtension
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def reSmulRight (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : A →L[ℝ] ℂ →L[ℝ] A :=
  ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM

def imSmulRight (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : A →L[ℝ] ℂ →L[ℝ] A :=
  ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM

lemma eq_reSmulRight_add_imSmulRight (T : ℂ →L[ℝ] A) : T = reSmulRight A (T 1) + imSmulRight A (T Complex.I) := by
  ext v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have e : T v = T (v.re • (1 : ℂ) + v.im • Complex.I) := by rw [← hv]
  rw [e, map_add, map_smul, map_smul]
  simp [reSmulRight, imSmulRight]

lemma isOpen_puncturedDisc (δ : ℝ) : IsOpen (puncturedDisc δ) := isOpen_ball.sdiff isClosed_singleton

lemma fderiv_eq_reSmulRight_add_imSmulRight (G : ℂ → A) (y : ℂ) : fderiv ℝ G y = reSmulRight A (derivAlongReal G y) + imSmulRight A (derivAlongImag G y) :=
  eq_reSmulRight_add_imSmulRight _

lemma differentiableAt_of_contDiffOn_puncturedDisc (G : ℂ → A) {δ : ℝ} (hG : ContDiffOn ℝ ∞ G (puncturedDisc δ)) {y : ℂ} (hy : y ∈ puncturedDisc δ) :
    DifferentiableAt ℝ G y :=
  (hG.contDiffAt ((isOpen_puncturedDisc δ).mem_nhds hy)).differentiableAt (by simp)

lemma exists_pos_norm_le_norm_zero_add_one (L : ℂ → A →L[ℝ] A) (hL : ContinuousAt L 0) :
    ∃ r > 0, ∀ y : ℂ, ‖y‖ < r → ‖L y‖ ≤ ‖L 0‖ + 1 := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hL 1 one_pos
  refine ⟨r, hr, fun y hy => ?_⟩
  have := h (by simpa [dist_zero_right] using hy)
  rw [dist_eq_norm] at this
  have := norm_le_insert' (L y) (L 0)
  linarith [norm_sub_rev (L y) (L 0)]

theorem extendsSmoothlyOverOrigin_of_bounded_linear_system [FiniteDimensional ℝ A] (ρ : ℝ) (G : ℂ → A) (L₁ L₂ : ℂ → A →L[ℝ] A) (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ ∞ G (puncturedDisc (2 * ρ))) (hB : ∃ C, ∀ z ∈ puncturedDisc (2 * ρ), ‖G z‖ ≤ C)
    (hE : ∀ z ∈ puncturedDisc (2 * ρ), derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z))
    (hL₁ : ContDiffOn ℝ ∞ L₁ (ball 0 (2 * ρ))) (hL₂ : ContDiffOn ℝ ∞ L₂ (ball 0 (2 * ρ))) :
    ExtendsSmoothlyOverOrigin (2 * ρ) G := by
  haveI : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨M, hM⟩ := hB
  have h2ρ : 0 < 2 * ρ := by positivity
  have hfd : ∀ y ∈ puncturedDisc (2 * ρ), fderiv ℝ G y = reSmulRight A (L₁ y (G y)) + imSmulRight A (L₂ y (G y)) := by
    intro y hy; rw [fderiv_eq_reSmulRight_add_imSmulRight, (hE y hy).1, (hE y hy).2]
  have c₁ : ContinuousAt L₁ 0 := hL₁.continuousOn.continuousAt (ball_mem_nhds 0 h2ρ)
  have c₂ : ContinuousAt L₂ 0 := hL₂.continuousOn.continuousAt (ball_mem_nhds 0 h2ρ)
  obtain ⟨r₁, hr₁, b₁⟩ := exists_pos_norm_le_norm_zero_add_one L₁ c₁
  obtain ⟨r₂, hr₂, b₂⟩ := exists_pos_norm_le_norm_zero_add_one L₂ c₂
  set δ := min (min r₁ r₂) (2 * ρ)
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) h2ρ
  have hsub : ∀ y ∈ puncturedDisc δ, y ∈ puncturedDisc (2 * ρ) := fun y hy =>
    ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
  set M' := max M 0
  set K := ‖reSmulRight A‖ * ((‖L₁ 0‖ + 1) * M') + ‖imSmulRight A‖ * ((‖L₂ 0‖ + 1) * M')
  have hK : 0 ≤ K := by positivity
  have H : ∀ y ∈ puncturedDisc δ, DifferentiableAt ℝ G y ∧ ‖fderiv ℝ G y‖ ≤ K := by
    intro y hy
    have hy2 := hsub y hy
    have hny : ‖y‖ < δ := ((mem_puncturedDisc_iff δ y).1 hy).1
    have hG' : ‖G y‖ ≤ M' := (hM y hy2).trans (le_max_left _ _)
    have l1 : ‖L₁ y‖ ≤ ‖L₁ 0‖ + 1 := b₁ y (hny.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have l2 : ‖L₂ y‖ ≤ ‖L₂ 0‖ + 1 := b₂ y (hny.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine ⟨differentiableAt_of_contDiffOn_puncturedDisc G hG hy2, ?_⟩
    rw [hfd y hy2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine ((reSmulRight A).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((L₁ y).le_opNorm _).trans (mul_le_mul l1 hG' (norm_nonneg _) (by positivity))
    · refine ((imSmulRight A).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((L₂ y).le_opNorm _).trans (mul_le_mul l2 hG' (norm_nonneg _) (by positivity))
  obtain ⟨c, hc⟩ := exists_tendsto_nhdsWithin_zero_of_norm_fderiv_le G hδ hK H
  set Φ := reSmulRight A (L₁ 0 c) + imSmulRight A (L₂ 0 c)
  have tap : ∀ L : ℂ → A →L[ℝ] A, ContinuousAt L 0 →
      Tendsto (fun y => L y (G y)) (𝓝[≠] 0) (𝓝 (L 0 c)) := fun L hL =>
    (isBoundedBilinearMap_apply.continuous.tendsto (L 0, c)).comp
      ((hL.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hc)
  have hΦ : Tendsto (fun y => fderiv ℝ G y) (𝓝[≠] 0) (𝓝 Φ) := by
    have hR : Tendsto (fun y => reSmulRight A (L₁ y (G y)) + imSmulRight A (L₂ y (G y))) (𝓝[≠] 0) (𝓝 Φ) :=
      (((reSmulRight A).continuous.tendsto _).comp (tap L₁ c₁)).add
        (((imSmulRight A).continuous.tendsto _).comp (tap L₂ c₂))
    refine hR.congr' ?_
    filter_upwards [puncturedDisc_mem_nhdsWithin_zero h2ρ] with y hy
    exact (hfd y hy).symm
  have hd0 := hasFDerivAt_update_zero_of_tendsto G hδ c Φ (fun y hy => (H y hy).1) hc hΦ
  set F := Function.update G 0 c
  refine ⟨F, ?_, fun z hz => Function.update_of_ne hz.2 _ _⟩
  refine contDiffOn_of_hasFDerivAt_eq_smooth_linear isOpen_ball F L₁ L₂ (reSmulRight A) (imSmulRight A) hL₁ hL₂ (fun y hy => ?_)
  by_cases h0 : y = 0
  · subst h0; simpa [F] using hd0
  · have hy2 : y ∈ puncturedDisc (2 * ρ) := ⟨hy, h0⟩
    have hFy : F y = G y := Function.update_of_ne h0 _ _
    rw [hFy, ← hfd y hy2]
    refine (differentiableAt_of_contDiffOn_puncturedDisc G hG hy2).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds h0] with z hz
    exact Function.update_of_ne hz _ _

end PuncturedDiscSmoothExtension
end MonopoleEquations
