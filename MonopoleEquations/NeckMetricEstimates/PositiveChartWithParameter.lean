import MonopoleEquations.NeckMetricEstimates.ChartNormalization
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E} {w : ι → ℝ}

theorem hasUniformDerivBounds_const (c : ι → A) (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w (fun i _ => c i) := (uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) k S w w).1 c hc hw
theorem hasUniformDerivBounds_mono {g : ι → E → A} (h : HasUniformDerivBounds k S w g) {k' : ℕ} (hk : k' ≤ k) : HasUniformDerivBounds k' S w g :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) k S w w).2.2.1 g k' S h hk (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun i _ => by simp⟩
theorem hasUniformDerivBounds_congr {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (h' : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) :
    HasUniformDerivBounds k S w g' := (uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) k S w w).2.2.2.1 g g' h h'
theorem hasUniformDerivBounds_comp_index {g : ι → E → A} {κ : Type} (p : κ → ι) (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p) :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) k S w w).2.2.2.2.1 g p h
theorem hasUniformDerivBounds_add {g g' : ι → E → A} (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') :
    HasUniformDerivBounds k S w (fun i x => g i x + g' i x) :=
  ((uniformDerivBoundsClosedUnderAlgebra_holds (B := ℝ) (D := ℝ) k S w w).2.2.2.2.2.2.2.1 g g' h h').1
theorem hasUniformDerivBounds_continuousLinearMap_comp {g : ι → E → A} (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w (fun i x => L (g i x)) :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (B := B) (D := ℝ) k S w w).2.2.2.2.2.2.2.2.2.1 g L h
theorem hasUniformDerivBounds_comp (S' : ι → Set A) (F : ι → A → B) (h : ι → E → A) (hF : HasUniformDerivBounds (k + 1) S' w F)
    (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hd : HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i))) : HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i :=
  (uniformDerivBoundsClosedUnderComp_holds (B := B) k S w).1 S' F h hF hm hs hd
end

variable {κ A CB r c : ℝ}

def PositiveChartWithParameter (κ A CB r c B : ℝ) : Type := {q : {I : AdmissibleChart κ A CB r // I.1.IsUniformlyPositiveOnImage c} × (RealFourSpace → ℝ) //
  ∀ ξ ∈ ball (0 : RealFourSpace) 1, q.2 ξ ∈ q.1.1.1.parameterWindow ∧ IsSmoothNear q.2 ξ ∧
    ∀ j ≤ 11, ‖iteratedFDeriv ℝ j (fderiv ℝ q.2) ξ‖ ≤ B}

namespace PositiveChartWithParameter
variable {B : ℝ} (q : PositiveChartWithParameter κ A CB r c B)
def chart : ScaledChart := q.1.1.1.1
def parameter : RealFourSpace → ℝ := q.1.2
def parameterGraph : RealFourSpace → ℝ × RealFourSpace := fun ξ => (q.parameter ξ, ξ)
def coframe : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun ξ => q.chart.scaledWidthShiftedCoframe (q.parameter ξ, ξ)
def horizontalMap : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun ξ => q.chart.scaledBlendedMetricMatrix (q.parameter ξ, ξ)
def logVolumeRatio : RealFourSpace → ℝ := fun ξ => q.chart.chartLogVolumeRatio (q.parameter ξ, ξ)
def frame : Frame := frameOfMetric q.coframe q.horizontalMap
theorem parameterGraph_mem_domain {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : q.parameterGraph ξ ∈ q.chart.domain := ⟨(q.2 ξ hξ).1, hξ⟩
theorem isSmoothNear_parameterGraph {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : IsSmoothNear q.parameterGraph ξ := by
  filter_upwards [(q.2 ξ hξ).2.1] with y hy
  exact hy.prodMk contDiffAt_id
end PositiveChartWithParameter

def firstComponentEmbedding : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] ℝ × RealFourSpace) :=
  (ContinuousLinearMap.prodₗᵢ ℝ : ((RealFourSpace →L[ℝ] ℝ) × (RealFourSpace →L[ℝ] RealFourSpace)) ≃ₗᵢ[ℝ] (RealFourSpace →L[ℝ] ℝ × RealFourSpace)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (RealFourSpace →L[ℝ] ℝ) (RealFourSpace →L[ℝ] RealFourSpace)
def zeroProdId : RealFourSpace →L[ℝ] ℝ × RealFourSpace := (0 : RealFourSpace →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ RealFourSpace)
theorem firstComponentEmbedding_add_zeroProdId (l : RealFourSpace →L[ℝ] ℝ) : firstComponentEmbedding l + zeroProdId = l.prod (ContinuousLinearMap.id ℝ RealFourSpace) := by
  ext v <;> simp [firstComponentEmbedding, zeroProdId, ContinuousLinearMap.prodₗᵢ, ContinuousLinearMap.prodₗ]

theorem hasUniformDerivBounds_fderiv_parameterGraph {B : ℝ} (hB : 0 ≤ B) :
    HasUniformDerivBounds 11 (fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1) 1 (fun q => fderiv ℝ q.parameterGraph) := by
  have hs : HasUniformDerivBounds 11 (fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1) 1 (fun q => fderiv ℝ q.parameter) := by
    refine ⟨fun q ξ hξ => ?_, B, hB, fun q ξ hξ j hj => by simpa [PositiveChartWithParameter.parameter] using (q.2 ξ hξ).2.2 j hj⟩
    filter_upwards [(q.2 ξ hξ).2.1] with y hy
    exact hy.fderiv_right (m := ∞) (by simp)
  have h1 := hasUniformDerivBounds_add (hasUniformDerivBounds_continuousLinearMap_comp firstComponentEmbedding hs) (hasUniformDerivBounds_const (k := 11) (S := fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1)
    (w := fun _ => 1) (fun _ => zeroProdId) ⟨‖zeroProdId‖, fun _ => by simp⟩ (fun _ => zero_le_one))
  refine hasUniformDerivBounds_congr h1 fun q ξ hξ => ?_
  filter_upwards [(q.2 ξ hξ).2.1] with y hy
  rw [firstComponentEmbedding_add_zeroProdId]
  have := (hy.differentiableAt (by simp)).fderiv_prodMk differentiableAt_id
  rw [fderiv_id] at this
  exact this

theorem exists_frameBoundedOn_and_iteratedFDerivBoundedOn {B : ℝ} (hB : 0 ≤ B)
    (hη : HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledWidthShiftedCoframe))
    (hηl : ∃ c > 0, ∀ I : AdmissibleChart κ A CB r, ∀ z ∈ I.1.domain, ∀ v, c * ‖v‖ ≤ ‖I.1.scaledWidthShiftedCoframe z v‖)
    (hHm : HasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledBlendedMetricMatrix))
    (hf : HasUniformDerivBounds 12 (fun I : {I : AdmissibleChart κ A CB r // I.1.IsUniformlyPositiveOnImage c} => I.1.1.domain) 1 (fun I => I.1.1.chartLogVolumeRatio))
    (hlow : ∃ c' > 0, ∀ I : AdmissibleChart κ A CB r, I.1.IsUniformlyPositiveOnImage c → ∀ z ∈ I.1.domain, I.1.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators ∧
      ∀ v, c' * ‖v‖ ^ 2 ≤ ⟪I.1.scaledBlendedMetricMatrix z v, v⟫) :
    ∃ C, 1 ≤ C ∧ ∀ q : PositiveChartWithParameter κ A CB r c B, q.frame.IsSmoothOn (ball 0 1) ∧ FrameBoundedOn q.frame (ball 0 1) 12 C ∧
      IteratedFDerivBoundedOn q.logVolumeRatio (ball 0 1) 12 C := by
  have hd := hasUniformDerivBounds_fderiv_parameterGraph (κ := κ) (A := A) (CB := CB) (r := r) (c := c) hB
  have hη' : HasUniformDerivBounds 12 (fun q : PositiveChartWithParameter κ A CB r c B => q.chart.domain) 1 (fun q => q.chart.scaledWidthShiftedCoframe) :=
    hasUniformDerivBounds_mono (hasUniformDerivBounds_comp_index (fun q : PositiveChartWithParameter κ A CB r c B => q.1.1.1) hη) (by norm_num)
  have hH' : HasUniformDerivBounds 12 (fun q : PositiveChartWithParameter κ A CB r c B => q.chart.domain) 1 (fun q => q.chart.scaledBlendedMetricMatrix) :=
    hasUniformDerivBounds_comp_index (fun q : PositiveChartWithParameter κ A CB r c B => q.1.1.1) hHm
  have hf' : HasUniformDerivBounds 12 (fun q : PositiveChartWithParameter κ A CB r c B => q.chart.domain) 1 (fun q => q.chart.chartLogVolumeRatio) :=
    hasUniformDerivBounds_comp_index (fun q : PositiveChartWithParameter κ A CB r c B => q.1.1) hf
  have hθ : HasUniformDerivBounds 12 (fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1) 1 (fun q => q.coframe) :=
    hasUniformDerivBounds_comp (ι := PositiveChartWithParameter κ A CB r c B) (k := 11) (fun q => q.chart.domain) (fun q => q.chart.scaledWidthShiftedCoframe) (fun q => q.parameterGraph) hη' (fun q ξ hξ => q.parameterGraph_mem_domain hξ)
      (fun q ξ hξ => q.isSmoothNear_parameterGraph hξ) hd
  have hH : HasUniformDerivBounds 12 (fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1) 1 (fun q => q.horizontalMap) :=
    hasUniformDerivBounds_comp (ι := PositiveChartWithParameter κ A CB r c B) (k := 11) (fun q => q.chart.domain) (fun q => q.chart.scaledBlendedMetricMatrix) (fun q => q.parameterGraph) hH' (fun q ξ hξ => q.parameterGraph_mem_domain hξ)
      (fun q ξ hξ => q.isSmoothNear_parameterGraph hξ) hd
  have hF : HasUniformDerivBounds 12 (fun _ : PositiveChartWithParameter κ A CB r c B => ball (0 : RealFourSpace) 1) 1 (fun q => q.logVolumeRatio) :=
    hasUniformDerivBounds_comp (ι := PositiveChartWithParameter κ A CB r c B) (k := 11) (fun q => q.chart.domain) (fun q => q.chart.chartLogVolumeRatio) (fun q => q.parameterGraph) hf' (fun q ξ hξ => q.parameterGraph_mem_domain hξ)
      (fun q ξ hξ => q.isSmoothNear_parameterGraph hξ) hd
  obtain ⟨c1, hc1, hc1'⟩ := hηl
  obtain ⟨c2, hc2, hc2'⟩ := hlow
  obtain ⟨hUfr, ⟨c4, hc4, hl4⟩, ⟨C1, hC1, hFB⟩, -⟩ := nearPotentialFrameBounds (ι := PositiveChartWithParameter κ A CB r c B) 12
    (fun _ => ball (0 : RealFourSpace) 1) (fun _ => 1) (fun q => q.coframe) (fun q => q.horizontalMap) (min c1 c2) (lt_min hc1 hc2) hθ hH
    (fun q ξ hξ v => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v))
      (hc1' q.1.1.1 _ (q.parameterGraph_mem_domain hξ) v))
    (fun q ξ hξ => ⟨(hc2' q.1.1.1 q.1.1.2 _ (q.parameterGraph_mem_domain hξ)).1.1, fun v =>
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        ((hc2' q.1.1.1 q.1.1.2 _ (q.parameterGraph_mem_domain hξ)).2 v)⟩)
  have hUF := frameBoundsOfUniformBounds_holds (ι := PositiveChartWithParameter κ A CB r c B) 12 (fun _ => ball (0 : RealFourSpace) 1)
  obtain ⟨C2, hC2, hFun⟩ := hUF.2.1 (fun q => q.logVolumeRatio) hF
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), fun q => ⟨?_, ?_, ?_⟩⟩
  · exact (hUF.1 (fun q => q.frame) c4 hc4 hUfr hl4).2.1 q isOpen_ball
  · exact hUF.2.2.1 _ _ _ _ (le_max_left _ _) (hFB q)
  · exact hUF.2.2.2.1 _ _ _ _ (le_max_right _ _) (hFun q)

end MonopoleEquations.SeamChartEstimates
