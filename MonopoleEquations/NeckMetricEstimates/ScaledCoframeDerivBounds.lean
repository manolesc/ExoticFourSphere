import MonopoleEquations.NeckMetricEstimates.ChartHypotheses
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

theorem hasUniformDerivBounds_of_jetBoundedOn {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (k : ℕ) (S : ι → Set E) (f : ι → E → A) (C : ℝ) (h0 : 0 ≤ C)
    (h : ∀ i, JetBoundedOn k C (S i) (f i)) : HasUniformDerivBounds k S 1 f :=
  ⟨fun i x hx => (h i x hx).1, C, h0, fun i x hx j hj => by simpa using (h i x hx).2 j hj⟩

theorem isSmoothNear_continuousLinearMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) : IsSmoothNear L x :=
  Filter.Eventually.of_forall fun _ => L.contDiff.contDiffAt

theorem isSmoothNear_const_add_continuousLinearMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : F) (L : E →L[ℝ] F) (x : E) : IsSmoothNear (fun y => c + L y) x :=
  Filter.Eventually.of_forall fun _ => (contDiff_const.add L.contDiff).contDiffAt

theorem hasUniformDerivBounds_const {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (k : ℕ) (S : ι → Set E) (c : A) : HasUniformDerivBounds k S 1 (fun _ _ => c) :=
  HasUniformDerivBounds.const k S 1 (fun _ => c) ⟨‖c‖, fun _ => by simp⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_fderiv_of_fderiv_eq_const {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (k : ℕ) (S : ι → Set E) (h : ι → E → A) (L : E →L[ℝ] A)
    (hh : ∀ i, fderiv ℝ (h i) = fun _ => L) : HasUniformDerivBounds k S 1 fun i => fderiv ℝ (h i) :=
  (hasUniformDerivBounds_const k S L).congr_eventuallyEq fun i x _ => Filter.Eventually.of_forall fun y => by rw [hh i]

theorem hasUniformDerivBounds_comp {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ) (S : ι → Set E)
    (S' : ι → Set A) (F : ι → A → B) (h : ι → E → A) (L : E →L[ℝ] A) (hF : HasUniformDerivBounds (k + 1) S' 1 F)
    (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hh : ∀ i, fderiv ℝ (h i) = fun _ => L) : HasUniformDerivBounds (k + 1) S 1 fun i => F i ∘ h i :=
  (uniformDerivBoundsClosedUnderComp_holds k S 1).1 S' F h hF hm hs (hasUniformDerivBounds_fderiv_of_fderiv_eq_const k S h L hh)

def prodScaledSecondCoordCLM (r : ℝ) : ℝ × RealFourSpace →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ RealFourSpace).prod (realScalarMul r ∘L secondComplexCoord ∘L ContinuousLinearMap.snd ℝ ℝ RealFourSpace)
def zeroProdScaledSecondCoordCLM (r : ℝ) : ℝ × RealFourSpace →L[ℝ] ℝ × ℂ :=
  (0 : ℝ × RealFourSpace →L[ℝ] ℝ).prod (realScalarMul r ∘L secondComplexCoord ∘L ContinuousLinearMap.snd ℝ ℝ RealFourSpace)

variable {I : ScaledChart} {CB r : ℝ}

theorem chartParameterPoint_eq (h : ChartHypotheses I CB r) : chartParameterPoint I = prodScaledSecondCoordCLM r := by
  funext w; simp [chartParameterPoint, prodScaledSecondCoordCLM, scaledSecondCoord_eq, h.scale_eq]
theorem initialParameterPoint_eq (h : ChartHypotheses I CB r) : initialParameterPoint I = fun w => (I.initialParameter, (0 : ℂ)) + zeroProdScaledSecondCoordCLM r w := by
  funext w; simp [initialParameterPoint, zeroProdScaledSecondCoordCLM, scaledSecondCoord_eq, h.scale_eq]

theorem fderiv_chartParameterPoint (h : ChartHypotheses I CB r) : fderiv ℝ (chartParameterPoint I) = fun _ => prodScaledSecondCoordCLM r := by
  rw [chartParameterPoint_eq h]; funext w; exact (prodScaledSecondCoordCLM r).fderiv
theorem fderiv_initialParameterPoint (h : ChartHypotheses I CB r) : fderiv ℝ (initialParameterPoint I) = fun _ => zeroProdScaledSecondCoordCLM r := by
  rw [initialParameterPoint_eq h]; funext w
  exact ((zeroProdScaledSecondCoordCLM r).hasFDerivAt.const_add _).fderiv
theorem isSmoothNear_chartParameterPoint (h : ChartHypotheses I CB r) (x : ℝ × RealFourSpace) : IsSmoothNear (chartParameterPoint I) x := by rw [chartParameterPoint_eq h]; exact isSmoothNear_continuousLinearMap _ x
theorem isSmoothNear_initialParameterPoint (h : ChartHypotheses I CB r) (x : ℝ × RealFourSpace) : IsSmoothNear (initialParameterPoint I) x := by rw [initialParameterPoint_eq h]; exact isSmoothNear_const_add_continuousLinearMap _ _ x

def inlCompCompSecondCoordCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  ContinuousLinearMap.compL ℝ RealFourSpace ℂ RealFourSpace complexInlCLM ∘L (ContinuousLinearMap.compL ℝ RealFourSpace ℂ ℂ).flip secondComplexCoord
def inrCompCompSecondCoordCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  ContinuousLinearMap.compL ℝ RealFourSpace ℂ RealFourSpace complexInrCLM ∘L (ContinuousLinearMap.compL ℝ RealFourSpace ℂ ℂ).flip secondComplexCoord
theorem inlCompCompSecondCoordCLM_apply (X : ℂ →L[ℝ] ℂ) (v : RealFourSpace) : inlCompCompSecondCoordCLM X v = complexInlCLM (X (secondComplexCoord v)) := rfl
theorem inrCompCompSecondCoordCLM_apply (X : ℂ →L[ℝ] ℂ) (v : RealFourSpace) : inrCompCompSecondCoordCLM X v = complexInrCLM (X (secondComplexCoord v)) := rfl

theorem ofComplexCoords_eq_add_inl_add_inr (X Y : ℂ →L[ℝ] ℂ) : ofComplexCoords (firstComplexCoord + X ∘L secondComplexCoord) (Y ∘L secondComplexCoord) = ofComplexCoords firstComplexCoord 0 + inlCompCompSecondCoordCLM X + inrCompCompSecondCoordCLM Y := by
  refine clm_ext_complexCoords (fun v => ?_) (fun v => ?_)
  · simp [firstComplexCoord_ofComplexCoords, inlCompCompSecondCoordCLM_apply, inrCompCompSecondCoordCLM_apply, firstComplexCoord_complexInlCLM, firstComplexCoord_complexInrCLM]
  · simp [secondComplexCoord_ofComplexCoords, inlCompCompSecondCoordCLM_apply, inrCompCompSecondCoordCLM_apply, secondComplexCoord_complexInlCLM, secondComplexCoord_complexInrCLM]

variable {ι : Type} {J : ι → ScaledChart}

theorem hasUniformDerivBounds_scaledCoframe (hC : 1 ≤ CB) (hJ : ∀ i, ChartHypotheses (J i) CB r) :
    HasUniformDerivBounds 14 (fun i => (J i).domain) 1 (fun i => (J i).scaledCoframe) := by
  have C0 : (0 : ℝ) ≤ CB := le_trans zero_le_one hC
  have hph := hasUniformDerivBounds_of_jetBoundedOn 15 (fun i => (J i).parameterWindow ×ˢ ball (0 : ℂ) 1) _ CB C0 (fun i => (hJ i).adaptedChart.jetBound.2.1)
  have hZh := hasUniformDerivBounds_of_jetBoundedOn 15 (fun i => (J i).parameterWindow ×ˢ ball (0 : ℂ) 1) _ CB C0 (fun i => (hJ i).adaptedChart.jetBound.1)
  have hFph := ((HasUniformDerivBounds.succ_iff _).1 hph).2
  have hFZ := ((HasUniformDerivBounds.succ_iff _).1 hZh).2
  have hA := hasUniformDerivBounds_comp 13 (fun i => (J i).domain) _ _ (fun i => chartParameterPoint (J i)) (prodScaledSecondCoordCLM r) hFph
    (fun i w hw => chartParameterPoint_mem (hJ i) hw) (fun i x _ => isSmoothNear_chartParameterPoint (hJ i) x) (fun i => fderiv_chartParameterPoint (hJ i))
  have hB := hasUniformDerivBounds_comp 13 (fun i => (J i).domain) _ _ (fun i => initialParameterPoint (J i)) (zeroProdScaledSecondCoordCLM r) hFph
    (fun i w hw => initialParameterPoint_mem (hJ i) hw.2) (fun i x _ => isSmoothNear_initialParameterPoint (hJ i) x) (fun i => fderiv_initialParameterPoint (hJ i))
  have hC' := hasUniformDerivBounds_comp 13 (fun i => (J i).domain) _ _ (fun i => chartParameterPoint (J i)) (prodScaledSecondCoordCLM r) hFZ
    (fun i w hw => chartParameterPoint_mem (hJ i) hw) (fun i x _ => isSmoothNear_chartParameterPoint (hJ i) x) (fun i => fderiv_chartParameterPoint (hJ i))
  have h1 := (HasUniformDerivBounds.continuousLinearMap_comp compInrCLM hA).sub (HasUniformDerivBounds.continuousLinearMap_comp compInrCLM hB)
  have h2 := HasUniformDerivBounds.smul (fun i => (J i).centerHeight⁻¹) h1
  have h3 := HasUniformDerivBounds.mono 1 14 (fun i => (J i).domain) h2 le_rfl (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by
    simp only [Pi.one_apply, mul_one]
    rw [abs_of_pos (inv_pos.2 (centerHeight_pos (hJ i)))]
    exact inv_le_one_of_one_le₀ (hJ i).one_le_centerHeight⟩
  have hT := ((hasUniformDerivBounds_const 14 (fun i => (J i).domain) (ofComplexCoords firstComplexCoord 0)).add (HasUniformDerivBounds.continuousLinearMap_comp inlCompCompSecondCoordCLM h3)).add
    (HasUniformDerivBounds.continuousLinearMap_comp inrCompCompSecondCoordCLM (HasUniformDerivBounds.continuousLinearMap_comp compInrCLM hC'))
  refine hT.congr_eventuallyEq fun i z hz => (scaledCoframe_eventuallyEq_fderivViaPhase (hJ i) hz).trans (Filter.Eventually.of_forall fun w => ?_)
  rw [fderivViaPhase, ← ContinuousLinearMap.smul_comp, ofComplexCoords_eq_add_inl_add_inr]; rfl

end ScaledCoframeBounds
end MonopoleEquations
