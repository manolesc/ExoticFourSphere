import MonopoleEquations.QuasiCharts.QuasiChartFrameChange
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

section
variable (hAlg : UniformDerivBoundsClosedUnderAlgebra) {ι : Type} {k : ℕ} {S : ι → Set RealFourSpace}
include hAlg

theorem hasUniformDerivBounds_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ι → A) (C : ℝ)
    (h : ∀ i, ‖c i‖ ≤ C) : HasUniformDerivBounds k S 1 fun i _ => c i :=
  (hAlg (ι := ι) (A := A) (B := A) (D := A) k S 1 1).1 c ⟨C, fun i => by simpa using h i⟩ fun _ => zero_le_one

theorem hasUniformDerivBounds_affine {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : ι → A) (L : ι → (RealFourSpace →L[ℝ] A))
    (C : ℝ) (h : ∀ i, ‖L i‖ ≤ C ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C) : HasUniformDerivBounds k S 1 fun i x => c i + L i x :=
  (hAlg (ι := ι) (A := A) (B := A) (D := A) k S 1 1).2.1 c L ⟨C, fun i => by simpa using h i⟩
    fun _ => zero_le_one

theorem hasUniformDerivBounds_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g g' : ι → RealFourSpace → A} {w : ι → ℝ}
    (h : HasUniformDerivBounds k S w g) (he : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' :=
  (hAlg (ι := ι) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h he

theorem hasUniformDerivBounds_add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g g' : ι → RealFourSpace → A} {w : ι → ℝ}
    (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w fun i x => g i x + g' i x :=
  ((hAlg (ι := ι) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_sub {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g g' : ι → RealFourSpace → A} {w : ι → ℝ}
    (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w fun i x => g i x - g' i x :=
  ((hAlg (ι := ι) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' h h').2

theorem hasUniformDerivBounds_map {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {g : ι → RealFourSpace → A} {w : ι → ℝ} (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S w g) :
    HasUniformDerivBounds k S w fun i x => L (g i x) :=
  (hAlg (ι := ι) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.1 g L h

theorem hasUniformDerivBounds_mul {g g' : ι → RealFourSpace → ℝ} (h : HasUniformDerivBounds k S 1 g) (h' : HasUniformDerivBounds k S 1 g') :
    HasUniformDerivBounds k S 1 fun i x => g i x * g' i x := by
  have := (hAlg (ι := ι) (A := ℝ) (B := ℝ) (D := ℝ) k S 1 1).2.2.2.2.2.2.2.2.2.2.2.2.1 g g'
    (ContinuousLinearMap.mul ℝ ℝ) h h'
  simpa [Pi.one_def] using this

end

def evenPlaneExtendCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  (ContinuousLinearMap.compL ℝ RealFourSpace ℂ RealFourSpace complexToEvenCoordsCLM) ∘L ((ContinuousLinearMap.compL ℝ RealFourSpace ℂ ℂ).flip evenCoordsToComplexCLM)

theorem evenPlaneExtendCLM_apply (M : ℂ →L[ℝ] ℂ) : evenPlaneExtendCLM M = complexToEvenCoordsCLM ∘L M ∘L evenCoordsToComplexCLM := rfl

def smulCoordOneProjCLM : ℝ →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := (1 : ℝ →L[ℝ] ℝ).smulRight (diagonalCLM ![0, 1, 0, 0])
def smulCoordThreeProjCLM : ℝ →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := (1 : ℝ →L[ℝ] ℝ).smulRight (diagonalCLM ![0, 0, 0, 1])

theorem smulCoordOneProjCLM_add_smulCoordThreeProjCLM (a b : ℝ) : smulCoordOneProjCLM a + smulCoordThreeProjCLM b = diagonalCLM ![0, a, 0, b] := by
  ext v i; fin_cases i <;> simp [smulCoordOneProjCLM, smulCoordThreeProjCLM]

def scaledInvModelCoordinateDeriv (K : ℝ) (w : ℂ) : ℂ →L[ℝ] ℂ := ((quasiChartRadius K)⁻¹ * Real.exp (-logConformalFactor (modelCoordinate w))) • (fderiv ℝ modelCoordinate w).inverse
def invScaledCoshReWeight (K : ℝ) (w : ℂ) : ℝ := (quasiChartRadius K * coshReWeight (modelCoordinate w))⁻¹
def invScaledCoshImWeight (K : ℝ) (w : ℂ) : ℝ := (quasiChartRadius K * coshImWeight (modelCoordinate w))⁻¹

theorem quasiChartFrame_eq_evenPlaneExtend_add (K : ℝ) (z : ℂ) (ξ : RealFourSpace) : quasiChartFrame K z ξ = evenPlaneExtendCLM (scaledInvModelCoordinateDeriv K (quasiChartPlaneCoord K z ξ)) +
    (smulCoordOneProjCLM (Real.cosh z.re * invScaledCoshReWeight K (quasiChartPlaneCoord K z ξ)) + smulCoordThreeProjCLM (Real.cosh z.im * invScaledCoshImWeight K (quasiChartPlaneCoord K z ξ))) := by
  rw [smulCoordOneProjCLM_add_smulCoordThreeProjCLM]; simp only [quasiChartFrame, evenPlaneExtendCLM_apply, scaledInvModelCoordinateDeriv, invScaledCoshReWeight, invScaledCoshImWeight, div_eq_mul_inv]

theorem contDiffAt_modelCoordinate (hZ : IsRadialChange) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ modelCoordinate w := (hZ.smooth_of_ne_zero w hw).2.1.self_of_nhds

theorem contDiffAt_scaledInvModelCoordinateDeriv (hZ : IsRadialChange) (hM : IsModelMetric) (K : ℝ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (scaledInvModelCoordinateDeriv K) w := by
  have h1 := contDiffAt_modelCoordinate hZ hw
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ modelCoordinate) w := h1.fderiv_right (by simp)
  have hWi : (fderiv ℝ modelCoordinate w).IsInvertible := isInvertible_of_det_ne_zero (hZ.smooth_of_ne_zero _ hw).2.2.2.2.2.ne'
  have hI : ContDiffAt ℝ ∞ (fun w => (fderiv ℝ modelCoordinate w).inverse) w :=
    (hWi.contDiffAt_map_inverse).comp w hD
  have hs : ContDiffAt ℝ ∞ logConformalFactor (modelCoordinate w) :=
    hM.contDiff.2.2.2.contDiffAt (isOpen_compl_singleton.mem_nhds (hZ.smooth_of_ne_zero w hw).2.2.2.2.1)
  have hs2 : ContDiffAt ℝ ∞ (fun w => logConformalFactor (modelCoordinate w)) w := hs.comp w h1
  exact (contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp w hs2.neg)).smul hI

theorem contDiffAt_invScaledCoshReWeight (hZ : IsRadialChange) (hM : IsModelMetric) (K : ℝ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (invScaledCoshReWeight K) w := by
  have h1 := contDiffAt_modelCoordinate hZ hw
  have hP : ContDiffAt ℝ ∞ (fun w => coshReWeight (modelCoordinate w)) w := hM.contDiff.2.1.contDiffAt.comp w h1
  refine (contDiffAt_const.mul hP).inv ?_
  have := (hM.cosh_bounds (modelCoordinate w)).1
  exact mul_ne_zero (quasiChartRadius_pos K).ne' (by linarith)

theorem contDiffAt_invScaledCoshImWeight (hZ : IsRadialChange) (hM : IsModelMetric) (K : ℝ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (invScaledCoshImWeight K) w := by
  have h1 := contDiffAt_modelCoordinate hZ hw
  have hP : ContDiffAt ℝ ∞ (fun w => coshImWeight (modelCoordinate w)) w := hM.contDiff.2.2.1.contDiffAt.comp w h1
  refine (contDiffAt_const.mul hP).inv ?_
  have := (hM.cosh_bounds (modelCoordinate w)).2.2.2.1
  exact mul_ne_zero (quasiChartRadius_pos K).ne' (by linarith)

theorem isSmoothNear_of_contDiffAt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : ℂ → B}
    (h : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ F w) {w : ℂ} (hw : w ≠ 0) : IsSmoothNear F w := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw' using h w' hw'

theorem norm_evenCoordsToComplexCLM_le_one : ‖evenCoordsToComplexCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using norm_evenCoordsToComplexCLM_le v)

theorem norm_quasiChartRadius_smul_evenCoordsToComplexCLM_le (K : ℝ) : ‖quasiChartRadius K • evenCoordsToComplexCLM‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (quasiChartRadius_pos K)]
  nlinarith [quasiChartRadius_le_one K, norm_nonneg evenCoordsToComplexCLM, quasiChartRadius_pos K, norm_evenCoordsToComplexCLM_le_one]

theorem sub_quasiChartRadius_le_norm_quasiChartPlaneCoord (K : ℝ) (z : ℂ) {ξ : RealFourSpace} (hξ : ‖ξ‖ < 1) : ‖z‖ - quasiChartRadius K ≤ ‖quasiChartPlaneCoord K z ξ‖ := by
  have h1 := norm_quasiChartPlaneCoord_sub_le K z ξ
  have h2 : quasiChartRadius K * ‖ξ‖ ≤ quasiChartRadius K := by nlinarith [quasiChartRadius_pos K, norm_nonneg ξ]
  have h3 := norm_sub_norm_le z (quasiChartPlaneCoord K z ξ)
  rw [norm_sub_rev] at h3
  linarith

theorem norm_quasiChartPlaneCoord_le_add (K : ℝ) (z : ℂ) {ξ : RealFourSpace} (hξ : ‖ξ‖ < 1) : ‖quasiChartPlaneCoord K z ξ‖ ≤ ‖z‖ + quasiChartRadius K := by
  have h1 := norm_quasiChartPlaneCoord_sub_le K z ξ
  have h2 : quasiChartRadius K * ‖ξ‖ ≤ quasiChartRadius K := by nlinarith [quasiChartRadius_pos K, norm_nonneg ξ]
  have h3 := norm_le_norm_add_norm_sub' (quasiChartPlaneCoord K z ξ) z
  linarith

theorem hasUniformDerivBounds_quasiChartFrame_of_norm_le_two (hZ : IsRadialChange) (hM : IsModelMetric) (hAlg : UniformDerivBoundsClosedUnderAlgebra) (hComp : UniformDerivBoundsClosedUnderComp) (K : ℝ) {κ : Type}
    (z : κ → ℂ) (hz : ∀ i, invTubeRadius / 4 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 2) :
    HasUniformDerivBounds 12 (fun _ : κ => ball (0 : RealFourSpace) 1) 1 (fun i => quasiChartFrame K (z i)) := by
  set S : κ → Set RealFourSpace := fun _ => ball (0 : RealFourSpace) 1
  have hr := quasiChartRadius_le_invTubeRadius_div K
  have hr1 := quasiChartRadius_le_one K
  have hg : HasUniformDerivBounds 12 S 1 (fun i x => z i + (quasiChartRadius K • evenCoordsToComplexCLM) x) := by
    refine hasUniformDerivBounds_affine hAlg z (fun _ => quasiChartRadius K • evenCoordsToComplexCLM) 3 (fun i => ⟨by linarith [norm_quasiChartRadius_smul_evenCoordsToComplexCLM_le K], fun x hx => ?_⟩)
    have := norm_quasiChartPlaneCoord_le_add K (z i) (mem_ball_zero_iff.1 hx)
    unfold quasiChartPlaneCoord at this
    simp only [ContinuousLinearMap.smul_apply]
    linarith [(hz i).2]
  set Kc : Set ℂ := {w | invTubeRadius / 5 ≤ ‖w‖ ∧ ‖w‖ ≤ 3}
  have hKc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun w hw => by
        simpa using hw.2
  have hmaps : ∀ i, MapsTo (fun x => z i + (quasiChartRadius K • evenCoordsToComplexCLM) x) (S i) Kc := by
    intro i x hx
    have h1 := sub_quasiChartRadius_le_norm_quasiChartPlaneCoord K (z i) (mem_ball_zero_iff.1 hx)
    have h2 := norm_quasiChartPlaneCoord_le_add K (z i) (mem_ball_zero_iff.1 hx)
    unfold quasiChartPlaneCoord at h1 h2
    show invTubeRadius / 5 ≤ ‖z i + quasiChartRadius K • evenCoordsToComplexCLM x‖ ∧ ‖z i + quasiChartRadius K • evenCoordsToComplexCLM x‖ ≤ 3
    have := (hz i).1; have := (hz i).2
    unfold invTubeRadius at *
    constructor <;> linarith
  have hK0 : ∀ w ∈ Kc, w ≠ 0 := by
    intro w hw h; rw [h] at hw; have := hw.1; simp at this; unfold invTubeRadius at this; linarith
  have h1 := ((hComp (ι := κ) (E := RealFourSpace) (A := ℂ) (B := ℂ →L[ℝ] ℂ) 12 S 1).2.1 Kc (scaledInvModelCoordinateDeriv K) _ (fun i x => z i + (quasiChartRadius K • evenCoordsToComplexCLM) x) hKc
    (fun w hw => isSmoothNear_of_contDiffAt (fun w hw => contDiffAt_scaledInvModelCoordinateDeriv hZ hM K hw) (hK0 w hw)) hg hmaps).1
  have h2 := ((hComp (ι := κ) (E := RealFourSpace) (A := ℂ) (B := ℝ) 12 S 1).2.1 Kc (invScaledCoshReWeight K) _ (fun i x => z i + (quasiChartRadius K • evenCoordsToComplexCLM) x) hKc
    (fun w hw => isSmoothNear_of_contDiffAt (fun w hw => contDiffAt_invScaledCoshReWeight hZ hM K hw) (hK0 w hw)) hg hmaps).1
  have h3 := ((hComp (ι := κ) (E := RealFourSpace) (A := ℂ) (B := ℝ) 12 S 1).2.1 Kc (invScaledCoshImWeight K) _ (fun i x => z i + (quasiChartRadius K • evenCoordsToComplexCLM) x) hKc
    (fun w hw => isSmoothNear_of_contDiffAt (fun w hw => contDiffAt_invScaledCoshImWeight hZ hM K hw) (hK0 w hw)) hg hmaps).1
  have hc2 : ∀ t : ℝ, |t| ≤ 2 → ‖Real.cosh t‖ ≤ Real.cosh 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
    exact Real.cosh_le_cosh.2 (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; exact ht)
  have hre : ∀ i, |(z i).re| ≤ 2 := fun i => (Complex.abs_re_le_norm _).trans (hz i).2
  have him : ∀ i, |(z i).im| ≤ 2 := fun i => (Complex.abs_im_le_norm _).trans (hz i).2
  have c1 := hasUniformDerivBounds_const hAlg (k := 12) (S := S) (fun i => Real.cosh (z i).re) _ (fun i => hc2 _ (hre i))
  have c3 := hasUniformDerivBounds_const hAlg (k := 12) (S := S) (fun i => Real.cosh (z i).im) _ (fun i => hc2 _ (him i))
  have hsum := hasUniformDerivBounds_add hAlg (hasUniformDerivBounds_map hAlg evenPlaneExtendCLM h1)
    (hasUniformDerivBounds_add hAlg (hasUniformDerivBounds_map hAlg smulCoordOneProjCLM (hasUniformDerivBounds_mul hAlg c1 h2)) (hasUniformDerivBounds_map hAlg smulCoordThreeProjCLM (hasUniformDerivBounds_mul hAlg c3 h3)))
  refine hasUniformDerivBounds_congr hAlg hsum (fun i x _ => Filter.Eventually.of_forall fun ξ => ?_)
  rw [quasiChartFrame_eq_evenPlaneExtend_add]; rfl

end QuasiChartConstruction
end MonopoleEquations
