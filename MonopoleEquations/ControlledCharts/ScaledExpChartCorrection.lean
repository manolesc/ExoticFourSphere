import MonopoleEquations.ControlledCharts.TubeRadii
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

def TubeCoordChangeRegularOnDivisor (k : Parameters) : Prop := ∀ D : TubeFace, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (tubeCoordChangeFactor k D) (0, w) ∧
  IsSmoothNear (tubeCoordChangeSnd k D) (0, w) ∧ tubeCoordChangeFactor k D (0, w) = 1 ∧ tubeCoordChangeSnd k D (0, w) = w ∧ IsSmoothLocalDiffeomorphAt (tubeCoordChange k D) (0, w) ∧
    ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → rawFaceChart D p ∈ genericLocus ∧ IsHolomorphicWithSignAt (faceChart D) 1 p ∧ p ∈ tubeDomain k D ∧
      tubeChart k D p = faceChart D (tubeCoordChange k D p)

lemma eventually_tubeCoordChangeRegularOnDivisor (h : TubeChartProperties) : ∀ᶠ k in smallRadiusThenLargeLength, TubeCoordChangeRegularOnDivisor k := by
  filter_upwards [h] with k hk D w h0 h1 using (hk D).1 w h0 h1

def TubeChartFactorsAt (k : Parameters) (q : ComplexTwoSpace) : Prop := q.1 ≠ 0 → ∀ D : TubeFace, IsHolomorphicWithSignAt (faceChart D) 1 q ∧ q ∈ tubeDomain k D ∧
  tubeChart k D q = faceChart D (tubeCoordChange k D q) ∧ tubeCoordChangeFactor k D q ≠ 0

lemma exists_uniform_tubeChartFactorsAt (k : Parameters) (hT : TubeCoordChangeRegularOnDivisor k) (K' : Set ℂ) (hK : IsCompact K') (hK0 : ∀ w ∈ K', w ≠ 0 ∧ w ≠ 1) :
    ∃ δ > 0, ∀ q : ComplexTwoSpace, ‖q.1‖ < δ → q.2 ∈ K' → TubeChartFactorsAt k q := by
  set U : Set ComplexTwoSpace := {q | ∀ᶠ q' in 𝓝 q, TubeChartFactorsAt k q'}
  have hU : IsOpen U := isOpen_setOf_eventually_nhds
  have hsub : ({(0 : ℂ)} ×ˢ K' : Set ComplexTwoSpace) ⊆ U := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    simp only [mem_singleton_iff] at hz
    subst hz
    show ∀ᶠ q' in 𝓝 ((0, w) : ComplexTwoSpace), TubeChartFactorsAt k q'
    have hall : ∀ᶠ q' in 𝓝 ((0, w) : ComplexTwoSpace), ∀ D : TubeFace, q'.1 ≠ 0 → IsHolomorphicWithSignAt (faceChart D) 1 q' ∧ q' ∈ tubeDomain k D ∧
        tubeChart k D q' = faceChart D (tubeCoordChange k D q') ∧ tubeCoordChangeFactor k D q' ≠ 0 := by
      rw [eventually_all]
      intro D
      obtain ⟨hsm, -, h1, -, -, hev⟩ := hT D w (hK0 w hw).1 (hK0 w hw).2
      have hne : ∀ᶠ q' in 𝓝 ((0, w) : ComplexTwoSpace), tubeCoordChangeFactor k D q' ≠ 0 :=
        hsm.self_of_nhds.continuousAt.eventually_ne (by rw [h1]; exact one_ne_zero)
      filter_upwards [hev, hne] with q' h1' h2' h3'
      obtain ⟨-, a, b, c⟩ := h1' h3'
      exact ⟨a, b, c, h2'⟩
    filter_upwards [hall] with q' hq' h0 D using hq' D h0
  obtain ⟨δ, hδ, hth⟩ := (isCompact_singleton.prod hK).exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun q hq1 hq2 => ?_⟩
  have hmem : q ∈ thickening δ ({(0 : ℂ)} ×ˢ K' : Set ComplexTwoSpace) := by
    rw [mem_thickening_iff]
    refine ⟨(0, q.2), ⟨rfl, hq2⟩, ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, dist_zero_right]
    rw [max_eq_left (norm_nonneg _)]
    exact hq1
  exact (hth hmem).self_of_nhds

lemma scaledExpChart_zero (p : ComplexTwoSpace) (α β : ℝ) : scaledExpChart p α β 0 = p := by
  simp [scaledExpChart]

lemma scaledExpChart_fst (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : (scaledExpChart p α β ξ).1 = p.1 * Complex.exp (α * ξ.1) := rfl
lemma scaledExpChart_snd (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : (scaledExpChart p α β ξ).2 = p.2 + β * ξ.2 := rfl

lemma hasFDerivAt_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) :
    HasFDerivAt (scaledExpChart p α β) (((p.1 * (Complex.exp (α * ξ.1) * α)) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      ((β : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) ξ := by
  have h1 : HasFDerivAt (fun ξ : ComplexTwoSpace => p.1 * Complex.exp (α * ξ.1))
      ((p.1 * (Complex.exp (α * ξ.1) * α)) • ContinuousLinearMap.fst ℂ ℂ ℂ) ξ := by
    have h0 : HasFDerivAt (fun ξ : ComplexTwoSpace => (α : ℂ) * ξ.1) ((α : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) ξ :=
      (hasFDerivAt_fst).const_mul (α : ℂ)
    have h2 := (h0.cexp).const_mul p.1
    refine h2.congr_fderiv ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have h2 : HasFDerivAt (fun ξ : ComplexTwoSpace => p.2 + β * ξ.2) ((β : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) ξ :=
    ((hasFDerivAt_snd).const_mul (β : ℂ)).const_add p.2
  exact h1.prodMk h2

lemma analyticAt_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : AnalyticAt ℂ (scaledExpChart p α β) ξ := by
  unfold scaledExpChart
  apply AnalyticAt.prod
  · exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_fst).cexp')
  · exact analyticAt_const.add (analyticAt_const.mul analyticAt_snd)

lemma complexDerivDet_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) :
    complexDerivDet (scaledExpChart p α β) ξ = p.1 * (Complex.exp (α * ξ.1) * α) * β := by
  unfold complexDerivDet
  rw [(hasFDerivAt_scaledExpChart p α β ξ).fderiv]
  simp

lemma isHolomorphicWithSignAt_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) (hp : p.1 ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsHolomorphicWithSignAt (scaledExpChart p α β) 1 ξ := by
  left
  refine ⟨rfl, analyticAt_scaledExpChart p α β ξ, ?_⟩
  rw [complexDerivDet_scaledExpChart]
  have : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have := Complex.exp_ne_zero (α * ξ.1)
  positivity

def scaledChartCorrection (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (η : ComplexTwoSpace) : ComplexTwoSpace :=
  (η.1 + (Complex.log (tubeCoordChangeFactor k D (scaledExpChart p α β η)) - Complex.log (tubeCoordChangeFactor k D p)) / α,
   η.2 + ((tubeCoordChangeSnd k D (scaledExpChart p α β η) - (scaledExpChart p α β η).2) - (tubeCoordChangeSnd k D p - p.2)) / β)

lemma scaledChartCorrection_zero (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) : scaledChartCorrection k D p α β 0 = 0 := by
  simp [scaledChartCorrection, scaledExpChart_zero]

lemma scaledExpChart_scaledChartCorrection (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (η : ComplexTwoSpace) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h1 : tubeCoordChangeFactor k D p ≠ 0) (h2 : tubeCoordChangeFactor k D (scaledExpChart p α β η) ≠ 0) :
    scaledExpChart (tubeCoordChange k D p) α β (scaledChartCorrection k D p α β η) = tubeCoordChange k D (scaledExpChart p α β η) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  refine Prod.ext ?_ ?_
  · show (tubeCoordChange k D p).1 * Complex.exp (α * (scaledChartCorrection k D p α β η).1) = (scaledExpChart p α β η).1 * tubeCoordChangeFactor k D (scaledExpChart p α β η)
    rw [scaledExpChart_fst]
    simp only [tubeCoordChange, scaledChartCorrection]
    rw [mul_add, mul_div_cancel₀ _ hα', Complex.exp_add, Complex.exp_sub, Complex.exp_log h2,
      Complex.exp_log h1]
    field_simp
  · show (tubeCoordChange k D p).2 + β * (scaledChartCorrection k D p α β η).2 = tubeCoordChangeSnd k D (scaledExpChart p α β η)
    simp only [tubeCoordChange, scaledChartCorrection]
    rw [mul_add, mul_div_cancel₀ _ hβ', scaledExpChart_snd]
    ring

def tubeCoordChangeDeviation (k : Parameters) (q : ComplexTwoSpace) : TubeFace → ℂ × ℂ := fun D => (Complex.log (tubeCoordChangeFactor k D q), tubeCoordChangeSnd k D q - q.2)

def faceRescaleCLM (D : TubeFace) (α β : ℝ) : (TubeFace → ℂ × ℂ) →L[ℝ] ℂ × ℂ :=
  ContinuousLinearMap.prod ((α⁻¹ : ℝ) • ((ContinuousLinearMap.fst ℝ ℂ ℂ) ∘L ContinuousLinearMap.proj D))
    ((β⁻¹ : ℝ) • ((ContinuousLinearMap.snd ℝ ℂ ℂ) ∘L ContinuousLinearMap.proj D))

lemma faceRescaleCLM_apply (D : TubeFace) (α β : ℝ) (v : TubeFace → ℂ × ℂ) :
    faceRescaleCLM D α β v = ((α⁻¹ : ℝ) • (v D).1, (β⁻¹ : ℝ) • (v D).2) := rfl

lemma scaledChartCorrection_sub_self (k : Parameters) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (η : ComplexTwoSpace) :
    scaledChartCorrection k D p α β η - η = faceRescaleCLM D α β (tubeCoordChangeDeviation k (scaledExpChart p α β η) - tubeCoordChangeDeviation k p) := by
  rw [faceRescaleCLM_apply]
  unfold scaledChartCorrection tubeCoordChangeDeviation
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Pi.sub_apply]
    rw [Complex.real_smul]; push_cast; ring
  · simp only [Prod.snd_sub, Pi.sub_apply]
    rw [Complex.real_smul]; push_cast; ring

lemma norm_faceRescaleCLM_le (D : TubeFace) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : TubeFace → ℂ × ℂ) :
    ‖faceRescaleCLM D α β v‖ ≤ (α⁻¹ + β⁻¹) * ‖v‖ := by
  rw [faceRescaleCLM_apply]
  have hv : ‖v D‖ ≤ ‖v‖ := norm_le_pi_norm v D
  have h1 : ‖(v D).1‖ ≤ ‖v‖ := (norm_fst_le _).trans hv
  have h2 : ‖(v D).2‖ ≤ ‖v‖ := (norm_snd_le _).trans hv
  rw [Prod.norm_def]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα, abs_of_pos hβ]
  have ha : 0 ≤ α⁻¹ := by positivity
  have hb : 0 ≤ β⁻¹ := by positivity
  apply max_le
  · calc α⁻¹ * ‖(v D).1‖ ≤ α⁻¹ * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg v]
  · calc β⁻¹ * ‖(v D).2‖ ≤ β⁻¹ * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg v]

end MonopoleEquations.TubeChartEstimates
