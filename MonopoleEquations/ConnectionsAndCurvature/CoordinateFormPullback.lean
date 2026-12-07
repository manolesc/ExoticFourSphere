import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

abbrev OneFormSpace := RealFourSpace →L[ℝ] ℝ
abbrev BilinearFormSpace := RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ
abbrev TrilinearFormSpace := RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ

def coordOneForm : CotangentTensor ℝ →L[ℝ] OneFormSpace := ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (piLpProj ℝ j)) ∘L piLpProj ℝ j
def coordTwoForm : CotangentTensor (CotangentTensor ℝ) →L[ℝ] BilinearFormSpace :=
  ∑ i, ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ ((piLpProj ℝ i).smulRight (piLpProj ℝ j))) ∘L cotangentTensorEntry ℝ i j

theorem coordOneForm_apply (w : CotangentTensor ℝ) (v : RealFourSpace) : coordOneForm w v = ∑ j, w j * v j := by
  simp [coordOneForm]

theorem coordTwoForm_apply (w : CotangentTensor (CotangentTensor ℝ)) (v u : RealFourSpace) : coordTwoForm w v u = ∑ i, ∑ j, w i j * (v i * u j) := by
  simp [coordTwoForm, cotangentTensorEntry, mul_comm]

def pullbackOneForm (L : RealFourSpace →L[ℝ] RealFourSpace) (m : OneFormSpace) : OneFormSpace := m ∘L L
def pullbackTwoForm (L : RealFourSpace →L[ℝ] RealFourSpace) (m : BilinearFormSpace) : BilinearFormSpace := (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ).flip L ∘L (m ∘L L)

@[simp] theorem pullbackOneForm_apply (L : RealFourSpace →L[ℝ] RealFourSpace) (m : OneFormSpace) (v : RealFourSpace) : pullbackOneForm L m v = m (L v) := rfl
@[simp] theorem pullbackTwoForm_apply (L : RealFourSpace →L[ℝ] RealFourSpace) (m : BilinearFormSpace) (v u : RealFourSpace) : pullbackTwoForm L m v u = m (L v) (L u) := rfl

theorem pullbackOneForm_comp (L K : RealFourSpace →L[ℝ] RealFourSpace) (m : OneFormSpace) : pullbackOneForm (L ∘L K) m = pullbackOneForm K (pullbackOneForm L m) := rfl
theorem pullbackTwoForm_comp (L K : RealFourSpace →L[ℝ] RealFourSpace) (m : BilinearFormSpace) : pullbackTwoForm (L ∘L K) m = pullbackTwoForm K (pullbackTwoForm L m) := rfl

theorem contDiffOn_pullbackOneForm {U : Set RealFourSpace} {L : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {m : RealFourSpace → OneFormSpace} (hL : ContDiffOn ℝ ∞ L U)
    (hm : ContDiffOn ℝ ∞ m U) : ContDiffOn ℝ ∞ (fun y => pullbackOneForm (L y) (m y)) U := hm.clm_comp hL
theorem contDiffOn_pullbackTwoForm {U : Set RealFourSpace} {L : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {m : RealFourSpace → BilinearFormSpace} (hL : ContDiffOn ℝ ∞ L U)
    (hm : ContDiffOn ℝ ∞ m U) : ContDiffOn ℝ ∞ (fun y => pullbackTwoForm (L y) (m y)) U :=
  (contDiffOn_const.clm_apply hL).clm_comp (hm.clm_comp hL)

def oneFormInCoords (e : Frame) (α : RealFourSpace → CotangentTensor ℝ) (y : RealFourSpace) : OneFormSpace := pullbackOneForm (e.coframe y) (coordOneForm (α y))
def twoFormInCoords (e : Frame) (f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)) (y : RealFourSpace) : BilinearFormSpace := pullbackTwoForm (e.coframe y) (coordTwoForm (f y))
def twoFormFrameComponents (e : Frame) (B : RealFourSpace → BilinearFormSpace) (y : RealFourSpace) : CotangentTensor (CotangentTensor ℝ) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => B y (e.basisVector i y) (e.basisVector j y)

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem coframe_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (j : Fin 4) :
    e.coframe x (e.basisVector j x) = EuclideanSpace.single j 1 := he.coframe_apply_frame hx _

theorem oneFormInCoords_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (α : RealFourSpace → CotangentTensor ℝ) (j : Fin 4) :
    oneFormInCoords e α x (e.basisVector j x) = α x j := by
  simp [oneFormInCoords, coframe_basisVector he hx, coordOneForm_apply]

theorem twoFormInCoords_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) :
    twoFormInCoords e f x (e.basisVector i x) (e.basisVector j x) = f x i j := by
  simp [twoFormInCoords, coframe_basisVector he hx, coordTwoForm_apply]

theorem eq_sum_coframe_smul_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) : v = ∑ i, (e.coframe x v) i • e.basisVector i x := by
  conv_lhs => rw [← he.frame_apply_coframe hx v]
  exact apply_eq_sum_basisVector e x _

theorem oneForm_ext_of_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) {m m' : OneFormSpace}
    (h : ∀ i, m (e.basisVector i x) = m' (e.basisVector i x)) : m = m' := by
  ext v; rw [eq_sum_coframe_smul_basisVector he hx v]; simp only [map_sum, map_smul, h]

theorem bilinearForm_ext_of_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) {m m' : BilinearFormSpace}
    (h : ∀ i j, m (e.basisVector i x) (e.basisVector j x) = m' (e.basisVector i x) (e.basisVector j x)) : m = m' := by
  ext v u; rw [eq_sum_coframe_smul_basisVector he hx v, eq_sum_coframe_smul_basisVector he hx u]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, h]

theorem trilinearForm_ext_of_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) {m m' : TrilinearFormSpace}
    (h : ∀ i j k, m (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) = m' (e.basisVector i x) (e.basisVector j x) (e.basisVector k x)) :
    m = m' := by
  ext v u w; rw [eq_sum_coframe_smul_basisVector he hx v, eq_sum_coframe_smul_basisVector he hx u, eq_sum_coframe_smul_basisVector he hx w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, h]

theorem frameComponents_oneFormInCoords (he : e.IsSmoothOn U) (hx : x ∈ U) (α : RealFourSpace → CotangentTensor ℝ) :
    frameComponents e (oneFormInCoords e α) x = α x := by
  ext j; simp [frameComponents, oneFormInCoords_basisVector he hx]

theorem twoFormFrameComponents_twoFormInCoords (he : e.IsSmoothOn U) (hx : x ∈ U) (f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)) : twoFormFrameComponents e (twoFormInCoords e f) x = f x := by
  ext i j; simp [twoFormFrameComponents, twoFormInCoords_basisVector he hx]

theorem contDiffOn_oneFormInCoords (he : e.IsSmoothOn U) {α : RealFourSpace → CotangentTensor ℝ} (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (oneFormInCoords e α) U := contDiffOn_pullbackOneForm he.contDiffOn_coframe (contDiffOn_const.clm_apply hα)
theorem contDiffOn_twoFormInCoords (he : e.IsSmoothOn U) {f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (twoFormInCoords e f) U := contDiffOn_pullbackTwoForm he.contDiffOn_coframe (contDiffOn_const.clm_apply hf)
theorem contDiffOn_frameComponents (he : e.IsSmoothOn U) {A : RealFourSpace → OneFormSpace} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (frameComponents e A) U := contDiffOn_toLp fun i => hA.clm_apply (he.contDiffOn_basisVector i)
theorem contDiffOn_twoFormFrameComponents (he : e.IsSmoothOn U) {B : RealFourSpace → BilinearFormSpace} (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (twoFormFrameComponents e B) U :=
  contDiffOn_toLp fun i => contDiffOn_toLp fun j => (hB.clm_apply (he.contDiffOn_basisVector i)).clm_apply (he.contDiffOn_basisVector j)

end CoordinateFormTransfer
end MonopoleEquations
