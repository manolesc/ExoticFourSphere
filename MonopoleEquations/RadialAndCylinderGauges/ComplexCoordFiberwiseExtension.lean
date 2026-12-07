import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldPullbackCovariance
open PlanarFieldEquations

@[simp] theorem quaternionMk_re (a b c d : ℝ) : (quaternionMk a b c d).re = a := rfl
@[simp] theorem quaternionMk_imI (a b c d : ℝ) : (quaternionMk a b c d).imI = b := rfl
@[simp] theorem quaternionMk_imJ (a b c d : ℝ) : (quaternionMk a b c d).imJ = c := rfl
@[simp] theorem quaternionMk_imK (a b c d : ℝ) : (quaternionMk a b c d).imK = d := rfl

theorem leftRightMulCLM_quaternionExpJ_half_apply (a : ℝ) (v : RealFourSpace) : leftRightMulCLM (star (quaternionExpJ (-a / 2))) (star (quaternionExpJ (a / 2))) v =
    WithLp.toLp 2 ![Real.cos a * v 0 - Real.sin a * v 2, v 1, Real.sin a * v 0 + Real.cos a * v 2, v 3] := by
  have h2 := Real.sin_sq_add_cos_sq (a / 2)
  have hc : Real.cos a = Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 := by
    have h1 : Real.cos a = 2 * Real.cos (a / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    linear_combination h1 + h2
  have hs : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  ext m
  fin_cases m <;>
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionExpJ, Fin.sum_univ_four, Real.cos_neg, Real.sin_neg, neg_div,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
  (try rw [hc, hs]) <;>
  first | ring1 | linear_combination (v 1) * h2 | linear_combination (v 3) * h2

theorem norm_leftRightMulCLM_quaternionExpJ_half (a : ℝ) (v : RealFourSpace) : ‖leftRightMulCLM (star (quaternionExpJ (-a / 2))) (star (quaternionExpJ (a / 2))) v‖ = ‖v‖ := by
  rw [leftRightMulCLM_quaternionExpJ_half_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp
  have := Real.sin_sq_add_cos_sq a
  linear_combination (v 0 ^ 2 + v 2 ^ 2) * this

def complexCoordCLM : RealFourSpace →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 4)))
theorem complexCoordCLM_apply (x : RealFourSpace) : complexCoordCLM x = planeComplexCoord x := by
  apply Complex.ext <;> simp [complexCoordCLM, planeComplexCoord]
theorem complexCoord_eq_coe_complexCoordCLM : planeComplexCoord = ⇑complexCoordCLM := funext fun x => (complexCoordCLM_apply x).symm
theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by rw [complexCoord_eq_coe_complexCoordCLM]; exact complexCoordCLM.contDiff
theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]
@[simp] theorem complexCoord_re (x : RealFourSpace) : (planeComplexCoord x).re = x 0 := rfl
@[simp] theorem complexCoord_im (x : RealFourSpace) : (planeComplexCoord x).im = x 2 := rfl

def complexCoordLiftCLM : ℂ →L[ℝ] RealFourSpace :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) + Complex.imCLM.smulRight (EuclideanSpace.single 2 1)
theorem complexCoordLiftCLM_apply (z : ℂ) : complexCoordLiftCLM z = complexEmbedding z := by
  ext i; fin_cases i <;> simp [complexCoordLiftCLM, complexEmbedding]
def fiberProjection : RealFourSpace →L[ℝ] RealFourSpace :=
  (EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1)
theorem fiberProjection_apply (x : RealFourSpace) : fiberProjection x = WithLp.toLp 2 ![0, x 1, 0, x 3] := by
  ext i; fin_cases i <;> simp [fiberProjection]

def fiberwiseExtension (ψ : ℂ → ℂ) (x : RealFourSpace) : RealFourSpace := complexEmbedding (ψ (planeComplexCoord x)) + fiberProjection x

theorem fiberwiseExtension_apply (ψ : ℂ → ℂ) (x : RealFourSpace) :
    fiberwiseExtension ψ x = WithLp.toLp 2 ![(ψ (planeComplexCoord x)).re, x 1, (ψ (planeComplexCoord x)).im, x 3] := by
  ext i; fin_cases i <;> simp [fiberwiseExtension, complexEmbedding, fiberProjection_apply]

theorem complexCoord_fiberwiseExtension (ψ : ℂ → ℂ) (x : RealFourSpace) : planeComplexCoord (fiberwiseExtension ψ x) = ψ (planeComplexCoord x) := by
  apply Complex.ext <;> simp [fiberwiseExtension_apply]

theorem fiberwiseExtension_complexEmbedding (ψ : ℂ → ℂ) (z : ℂ) : fiberwiseExtension ψ (complexEmbedding z) = complexEmbedding (ψ z) := by
  rw [fiberwiseExtension_apply, complexCoord_complexEmbedding]; ext i; fin_cases i <;> simp [complexEmbedding]

def frameChange (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : SpinGaugeMonoid 2 2 := rotationLift (α (planeComplexCoord x)) h

theorem frameChange_frameChange_apply (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (x : RealFourSpace) (v : RealFourSpace) : SpinGaugeMonoid.frameChange (frameChange α h) x v =
    WithLp.toLp 2 ![Real.cos (α (planeComplexCoord x)) * v 0 - Real.sin (α (planeComplexCoord x)) * v 2, v 1,
      Real.sin (α (planeComplexCoord x)) * v 0 + Real.cos (α (planeComplexCoord x)) * v 2, v 3] := leftRightMulCLM_quaternionExpJ_half_apply _ v

theorem gaugePart_frameChange (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) : SpinGaugeMonoid.gaugePart (frameChange α h) = fun _ => h := rfl

theorem quaternionExpJ_eq : quaternionExpJ = fun b => Real.cos b • (1 : ℍ) + Real.sin b • quaternionMk 0 0 1 0 := by
  funext b; ext <;> simp [quaternionExpJ]

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  rw [quaternionExpJ_eq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

section
variable {U U' : Set ℂ} {m m' : WarpedMetric} {ψ : ℂ → ℂ} {α : ℂ → ℝ}

theorem contDiffOn_of_conformalCoordChange (hC : ConformalCoordChange U m U' m' ψ α) : ContDiffOn ℝ ∞ ψ U :=
  (hC.differentiableOn.contDiffOn hC.isSmoothPositiveOn_source.isOpen).restrict_scalars ℝ

theorem hasFDerivAt_of_conformalCoordChange (hC : ConformalCoordChange U m U' m' ψ α) {z : ℂ} (hz : z ∈ U) :
    HasFDerivAt ψ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv ψ z)).restrictScalars ℝ) z := by
  have hd : DifferentiableAt ℂ ψ z := hC.differentiableOn.differentiableAt (hC.isSmoothPositiveOn_source.isOpen.mem_nhds hz)
  exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ

theorem contDiffOn_fiberwiseExtension (hC : ConformalCoordChange U m U' m' ψ α) : ContDiffOn ℝ ∞ (fiberwiseExtension ψ) (planeComplexCoord ⁻¹' U) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => ψ (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) :=
    (contDiffOn_of_conformalCoordChange hC).comp contDiff_complexCoord.contDiffOn fun x hx => hx
  have h2 : ContDiffOn ℝ ∞ (fun x => complexCoordLiftCLM (ψ (planeComplexCoord x))) (planeComplexCoord ⁻¹' U) :=
    complexCoordLiftCLM.contDiff.comp_contDiffOn h1
  have : fiberwiseExtension ψ = fun x => complexCoordLiftCLM (ψ (planeComplexCoord x)) + fiberProjection x := by funext x; simp [fiberwiseExtension, complexCoordLiftCLM_apply]
  rw [this]; exact h2.add fiberProjection.contDiff.contDiffOn

theorem fderiv_fiberwiseExtension_apply (hC : ConformalCoordChange U m U' m' ψ α) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (v : RealFourSpace) :
    fderiv ℝ (fiberwiseExtension ψ) x v = complexEmbedding (planeComplexCoord v * deriv ψ (planeComplexCoord x)) + fiberProjection v := by
  have hψ := hasFDerivAt_of_conformalCoordChange hC hx
  have hp : HasFDerivAt planeComplexCoord complexCoordCLM x := by rw [complexCoord_eq_coe_complexCoordCLM]; exact complexCoordCLM.hasFDerivAt
  have h : HasFDerivAt (fiberwiseExtension ψ) (complexCoordLiftCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (deriv ψ (planeComplexCoord x))).restrictScalars ℝ).comp complexCoordCLM) + fiberProjection) x := by
    have := (complexCoordLiftCLM.hasFDerivAt.comp x (hψ.comp x hp)).add fiberProjection.hasFDerivAt
    have e : fiberwiseExtension ψ = fun y => complexCoordLiftCLM (ψ (planeComplexCoord y)) + fiberProjection y := by funext y; simp [fiberwiseExtension, complexCoordLiftCLM_apply]
    rw [e]; exact this
  rw [h.fderiv]
  simp [complexCoordLiftCLM_apply, complexCoordCLM_apply]

theorem isLocalIsometry_fiberwiseExtension (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (h : GaugeAmbientAlgebra 2 2) :
    m.orthonormalFrame.IsLocalIsometry (planeComplexCoord ⁻¹' U) m'.orthonormalFrame (planeComplexCoord ⁻¹' U') (fiberwiseExtension ψ) (SpinGaugeMonoid.frameChange (frameChange α h)) where
  source_smoothOn := (hW m U hC.isSmoothPositiveOn_source).1
  target_smoothOn := (hW m' U' hC.isSmoothPositiveOn_target).1
  contDiffOn := contDiffOn_fiberwiseExtension hC
  mapsTo := fun x hx => by simp only [Set.mem_preimage, complexCoord_fiberwiseExtension]; exact hC.mapsTo hx
  norm_frameChange_apply := fun x _ v => norm_leftRightMulCLM_quaternionExpJ_half _ v
  fderiv_comp_frame_eq := fun x hx => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hd := hC.deriv_eq (planeComplexCoord x) hx
    have hP := hC.firstFiberWarp_eq (planeComplexCoord x) hx
    have hQ := hC.secondFiberWarp_eq (planeComplexCoord x) hx
    have hE : Real.exp (m.logConformalFactor (planeComplexCoord x) - m'.logConformalFactor (ψ (planeComplexCoord x))) * Real.exp (-m.logConformalFactor (planeComplexCoord x)) =
        Real.exp (-m'.logConformalFactor (ψ (planeComplexCoord x))) := by rw [← Real.exp_add]; ring_nf
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_fiberwiseExtension_apply hC hx, frameChange_frameChange_apply, hd]
    generalize Real.exp (m.logConformalFactor (planeComplexCoord x) - m'.logConformalFactor (ψ (planeComplexCoord x))) = E at hE
    ext i; fin_cases i <;>
      simp [WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, complexEmbedding, fiberProjection_apply, Complex.mul_re, Complex.mul_im, hP, hQ, complexCoord_fiberwiseExtension]
    · linear_combination (Real.cos (α (planeComplexCoord x)) * v 0 - Real.sin (α (planeComplexCoord x)) * v 2) * hE
    · linear_combination (Real.sin (α (planeComplexCoord x)) * v 0 + Real.cos (α (planeComplexCoord x)) * v 2) * hE

end
end FieldPullbackCovariance
end MonopoleEquations
