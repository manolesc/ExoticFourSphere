import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace LogCosPotential

def diagonalCLM (d : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => d i • piLpProj ℝ i

@[simp] theorem diagonalCLM_apply (d : Fin 4 → ℝ) (v : RealFourSpace) (i : Fin 4) : diagonalCLM d v i = d i * v i := by
  simp [diagonalCLM]

theorem det_diagonalCLM (d : Fin 4 → ℝ) : (diagonalCLM d).det = d 0 * d 1 * d 2 * d 3 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (diagonalCLM d : RealFourSpace →ₗ[ℝ] RealFourSpace) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.diagonal_apply]
  rw [this, Matrix.det_diagonal, Fin.prod_univ_four]

theorem complexStructure_eq_toLp (hL : OrthogonalComplexStructureFacts) (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  have hv : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
    ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
  conv_lhs => rw [← hv]
  rw [hL.complexStructure_complexPairToRealFourSpace]
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

def twiceLogSec (l t : ℝ) : ℝ := 2 * Real.log (l / Real.cos (l * t))
def twiceLogSecDeriv (l t : ℝ) : ℝ := 2 * l * Real.tan (l * t)
def twiceLogSecSecondDeriv (l t : ℝ) : ℝ := 2 * l ^ 2 / Real.cos (l * t) ^ 2

theorem cos_mul_pos_of_abs_lt {l t : ℝ} (h : |l * t| < π / 2) : 0 < Real.cos (l * t) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le (l * t)], by linarith [le_abs_self (l * t)]⟩

theorem hasDerivAt_twiceLogSec {l t : ℝ} (hl : 0 < l) (h : |l * t| < π / 2) :
    HasDerivAt (twiceLogSec l) (twiceLogSecDeriv l t) t := by
  have hc := cos_mul_pos_of_abs_lt h
  have h1 : HasDerivAt (fun t => Real.cos (l * t)) (-Real.sin (l * t) * l) t := by
    have := (Real.hasDerivAt_cos (l * t)).comp t ((hasDerivAt_id' t).const_mul l)
    refine this.congr_deriv ?_
    ring
  have h2 := (hasDerivAt_const t l).div h1 hc.ne'
  have h3 := (h2.log (div_pos hl hc).ne').const_mul 2
  refine h3.congr_deriv ?_
  simp only [twiceLogSecDeriv, Real.tan_eq_sin_div_cos, Pi.div_apply]
  field_simp
  ring

theorem hasDerivAt_twiceLogSecDeriv {l t : ℝ} (h : |l * t| < π / 2) : HasDerivAt (twiceLogSecDeriv l) (twiceLogSecSecondDeriv l t) t := by
  have hc := cos_mul_pos_of_abs_lt h
  have h1 := ((Real.hasDerivAt_tan hc.ne').comp t ((hasDerivAt_id' t).const_mul l)).const_mul (2 * l)
  refine h1.congr_deriv ?_
  simp only [twiceLogSecSecondDeriv]
  field_simp

theorem contDiffAt_twiceLogSec {l t : ℝ} (hl : 0 < l) (h : |l * t| < π / 2) : ContDiffAt ℝ ∞ (twiceLogSec l) t := by
  have hc := cos_mul_pos_of_abs_lt h
  have h1 : ContDiffAt ℝ ∞ (fun t => Real.cos (l * t)) t :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
  exact contDiffAt_const.mul ((contDiffAt_const.div h1 hc.ne').log (div_pos hl hc).ne')

theorem continuous_apply_coord (j : Fin 4) : Continuous (fun x : RealFourSpace => x j) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (n := 0) (p := 2) (i := j)).continuous

theorem logCosPotential_apply (l ε : ℝ) (w : RealFourSpace) : logCosPotential l ε w = twiceLogSec l (w 0) + twiceLogSec ε (w 2) := rfl

theorem isOpen_potentialDomain (l ε : ℝ) : IsOpen (potentialDomain l ε) :=
  (isOpen_lt ((continuous_const.mul (continuous_apply_coord 0)).abs) continuous_const).inter
    (isOpen_lt ((continuous_const.mul (continuous_apply_coord 2)).abs) continuous_const)

theorem contDiffOn_logCosPotential {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) : ContDiffOn ℝ ∞ (logCosPotential l ε) (potentialDomain l ε) := by
  intro w hw
  have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : RealFourSpace => x j) := fun j => contDiff_piLp_apply (p := 2) (i := j)
  have h : ContDiffAt ℝ ∞ (fun w : RealFourSpace => twiceLogSec l (w 0) + twiceLogSec ε (w 2)) w :=
    ((contDiffAt_twiceLogSec hl hw.1).comp w (hp 0).contDiffAt).add ((contDiffAt_twiceLogSec hε hw.2).comp w (hp 2).contDiffAt)
  exact h.contDiffWithinAt

theorem isSmoothNear_logCosPotential {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {w : RealFourSpace} (hw : w ∈ potentialDomain l ε) : IsSmoothNear (logCosPotential l ε) w := by
  filter_upwards [(isOpen_potentialDomain l ε).mem_nhds hw] with y hy
  exact (contDiffOn_logCosPotential hl hε).contDiffAt ((isOpen_potentialDomain l ε).mem_nhds hy)

def potentialFDeriv (l ε : ℝ) (y : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := twiceLogSecDeriv l (y 0) • piLpProj ℝ 0 + twiceLogSecDeriv ε (y 2) • piLpProj ℝ 2

theorem hasFDerivAt_logCosPotential {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {y : RealFourSpace} (hy : y ∈ potentialDomain l ε) :
    HasFDerivAt (logCosPotential l ε) (potentialFDeriv l ε y) y := by
  have a :=
    (hasDerivAt_twiceLogSec hl hy.1).comp_hasFDerivAt y (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0)
  have b :=
    (hasDerivAt_twiceLogSec hε hy.2).comp_hasFDerivAt y (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 2)
  exact a.add b

theorem fderiv_fderiv_logCosPotential_apply {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : x ∈ potentialDomain l ε) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ (logCosPotential l ε)) x v w = twiceLogSecSecondDeriv l (x 0) * v 0 * w 0 + twiceLogSecSecondDeriv ε (x 2) * v 2 * w 2 := by
  have hev : fderiv ℝ (logCosPotential l ε) =ᶠ[𝓝 x] potentialFDeriv l ε := by
    filter_upwards [(isOpen_potentialDomain l ε).mem_nhds hx] with y hy
    exact (hasFDerivAt_logCosPotential hl hε hy).fderiv
  have a0 : HasFDerivAt (twiceLogSecDeriv l ∘ fun f : RealFourSpace => f 0) (twiceLogSecSecondDeriv l (x 0) • piLpProj ℝ 0) x :=
    (hasDerivAt_twiceLogSecDeriv hx.1).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0)
  have b0 : HasFDerivAt (twiceLogSecDeriv ε ∘ fun f : RealFourSpace => f 2) (twiceLogSecSecondDeriv ε (x 2) • piLpProj ℝ 2) x :=
    (hasDerivAt_twiceLogSecDeriv hx.2).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 2)
  have hd : HasFDerivAt (potentialFDeriv l ε) ((twiceLogSecSecondDeriv l (x 0) • piLpProj ℝ 0).smulRight (piLpProj ℝ 0) +
      (twiceLogSecSecondDeriv ε (x 2) • piLpProj ℝ 2).smulRight (piLpProj ℝ 2)) x :=
    (a0.smul_const (piLpProj ℝ (0 : Fin 4))).add (b0.smul_const (piLpProj ℝ (2 : Fin 4)))
  rw [hev.fderiv_eq, hd.fderiv]
  simp

def complexSecondDerivDiagonal (l ε : ℝ) (x : RealFourSpace) : Fin 4 → ℝ :=
  ![l ^ 2 / Real.cos (l * x 0) ^ 2, l ^ 2 / Real.cos (l * x 0) ^ 2,
    ε ^ 2 / Real.cos (ε * x 2) ^ 2, ε ^ 2 / Real.cos (ε * x 2) ^ 2]

theorem complexSecondDeriv_logCosPotential_apply (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace}
    (hx : x ∈ potentialDomain l ε) (v : RealFourSpace) (i : Fin 4) : complexSecondDeriv (logCosPotential l ε) x v i = complexSecondDerivDiagonal l ε x i * v i := by
  have e : complexSecondDeriv (logCosPotential l ε) x v i = ⟪complexSecondDeriv (logCosPotential l ε) x v, EuclideanSpace.single i 1⟫ := by
    simp [EuclideanSpace.inner_single_right]
  rw [e, hLev.inner_complexSecondDeriv_eq (isSmoothNear_logCosPotential hl hε hx), fderiv_fderiv_logCosPotential_apply hl hε hx, fderiv_fderiv_logCosPotential_apply hl hε hx, complexStructure_eq_toLp hL, complexStructure_eq_toLp hL]
  fin_cases i <;> simp [complexSecondDerivDiagonal, twiceLogSecSecondDeriv] <;> ring

theorem complexSecondDerivDiagonal_pos {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x : RealFourSpace} (hx : x ∈ potentialDomain l ε) (i : Fin 4) :
    0 < complexSecondDerivDiagonal l ε x i := by
  have h0 := pow_pos (cos_mul_pos_of_abs_lt hx.1) 2
  have h2 := pow_pos (cos_mul_pos_of_abs_lt hx.2) 2
  fin_cases i
  · exact div_pos (pow_pos hl 2) h0
  · exact div_pos (pow_pos hl 2) h0
  · exact div_pos (pow_pos hε 2) h2
  · exact div_pos (pow_pos hε 2) h2

theorem complexSecondDeriv_logCosPotential_mem_posDef (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    {x : RealFourSpace} (hx : x ∈ potentialDomain l ε) : complexSecondDeriv (logCosPotential l ε) x ∈ posDefComplexLinearOperators := by
  refine ⟨(hI.invSqrt_diagonal (complexSecondDerivDiagonal l ε x) (complexSecondDerivDiagonal_pos hl hε hx) _ (complexSecondDeriv_logCosPotential_apply hL hLev hl hε hx)).1, fun v => ?_⟩
  ext i
  rw [complexSecondDeriv_logCosPotential_apply hL hLev hl hε hx, complexStructure_eq_toLp hL, complexStructure_eq_toLp hL]
  fin_cases i <;> simp [complexSecondDeriv_logCosPotential_apply hL hLev hl hε hx, complexSecondDerivDiagonal]

theorem potentialFrame_logCosPotential_apply (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    {x : RealFourSpace} (hx : x ∈ potentialDomain l ε) (v : RealFourSpace) (i : Fin 4) :
    potentialFrame (logCosPotential l ε) x v i = ![Real.cos (l * x 0) / l, Real.cos (l * x 0) / l,
      Real.cos (ε * x 2) / ε, Real.cos (ε * x 2) / ε] i * v i := by
  have hs : ∀ a b : ℝ, 0 < a → 0 < b → (√(a ^ 2 / b ^ 2))⁻¹ = b / a := fun a b ha hb => by
    rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, inv_div]
  have h0 := hs l _ hl (cos_mul_pos_of_abs_lt hx.1)
  have h2 := hs ε _ hε (cos_mul_pos_of_abs_lt hx.2)
  show inverseSqrt (complexSecondDeriv (logCosPotential l ε) x) v i = _
  rw [(hI.invSqrt_diagonal (complexSecondDerivDiagonal l ε x) (complexSecondDerivDiagonal_pos hl hε hx) _ (complexSecondDeriv_logCosPotential_apply hL hLev hl hε hx)).2]
  fin_cases i
  · show (√(l ^ 2 / Real.cos (l * x 0) ^ 2))⁻¹ * v 0 = Real.cos (l * x 0) / l * v 0
    rw [h0]
  · show (√(l ^ 2 / Real.cos (l * x 0) ^ 2))⁻¹ * v 1 = Real.cos (l * x 0) / l * v 1
    rw [h0]
  · show (√(ε ^ 2 / Real.cos (ε * x 2) ^ 2))⁻¹ * v 2 = Real.cos (ε * x 2) / ε * v 2
    rw [h2]
  · show (√(ε ^ 2 / Real.cos (ε * x 2) ^ 2))⁻¹ * v 3 = Real.cos (ε * x 2) / ε * v 3
    rw [h2]

theorem potentialLogVolume_logCosPotential (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    {x : RealFourSpace} (hx : x ∈ potentialDomain l ε) : potentialLogVolume (logCosPotential l ε) x = 0 := by
  have c0 := cos_mul_pos_of_abs_lt hx.1
  have c2 := cos_mul_pos_of_abs_lt hx.2
  have hfr : potentialFrame (logCosPotential l ε) x = diagonalCLM ![Real.cos (l * x 0) / l, Real.cos (l * x 0) / l,
      Real.cos (ε * x 2) / ε, Real.cos (ε * x 2) / ε] := by
    ext v i
    rw [potentialFrame_logCosPotential_apply hL hLev hI hl hε hx, diagonalCLM_apply]
  have hv : (potentialFrame (logCosPotential l ε)).volumeDensity x = (l / Real.cos (l * x 0)) ^ 2 * (ε / Real.cos (ε * x 2)) ^ 2 := by
    simp only [Frame.volumeDensity, hfr, det_diagonalCLM]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [abs_of_pos (by positivity)]
    field_simp
  simp only [potentialLogVolume, hv, logCosPotential]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

end LogCosPotential
end TubeModelGeometry
end MonopoleEquations
