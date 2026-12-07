import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import MonopoleEquations.NeckMetricEstimates.OrthogonalComplexStructureInstance
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace HolomorphicMapRealForm
open ComplexStructureNormalizer

def complexPairCLE : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := complexPairLinearEquiv.toContinuousLinearEquiv

theorem complexPairCLE_apply (z : ℂ × ℂ) : complexPairCLE z = complexPairToRealFourSpace z := rfl
theorem complexPairCLE_symm_apply (v : RealFourSpace) : complexPairCLE.symm v = realFourSpaceToComplexPair v := rfl
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := complexPairLinearEquiv.left_inv z
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := complexPairLinearEquiv.right_inv v
theorem realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : realFourSpaceToComplexPair (complexStructure v) = Complex.I • realFourSpaceToComplexPair v := by
  conv_lhs => rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v, complexStructure_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace]

def realForm (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : RealFourSpace →L[ℝ] RealFourSpace :=
  (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L A.restrictScalars ℝ ∘L (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ))

theorem realForm_apply (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : RealFourSpace) : realForm A v = complexPairToRealFourSpace (A (realFourSpaceToComplexPair v)) := rfl

theorem realForm_complexStructure (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : RealFourSpace) : realForm A (complexStructure v) = complexStructure (realForm A v) := by
  rw [realForm_apply, realForm_apply, realFourSpaceToComplexPair_complexStructure, map_smul, complexStructure_complexPairToRealFourSpace]

theorem hasFDerivAt_realMapOfComplexPairMap {Φ : ℂ × ℂ → ℂ × ℂ} {y : RealFourSpace} (h : DifferentiableAt ℂ Φ (realFourSpaceToComplexPair y)) :
    HasFDerivAt (realMapOfComplexPairMap Φ) (realForm (fderiv ℂ Φ (realFourSpaceToComplexPair y))) y := by
  have h1 : HasFDerivAt Φ ((fderiv ℂ Φ (realFourSpaceToComplexPair y)).restrictScalars ℝ) (complexPairCLE.symm y) :=
    h.hasFDerivAt.restrictScalars ℝ
  exact (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace).hasFDerivAt.comp y
    (h1.comp y (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)).hasFDerivAt)

theorem eventually_analyticAt_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {Φ : ℂ × ℂ → F} {x : RealFourSpace}
    (h : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (realFourSpaceToComplexPair y) :=
  (complexPairCLE.symm.continuous.tendsto x).eventually h.eventually_analyticAt

theorem isSmoothNear_analytic_comp_toComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] {Φ : ℂ × ℂ → F} {x : RealFourSpace} (h : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) :
    IsSmoothNear (fun y => Φ (realFourSpaceToComplexPair y)) x := by
  filter_upwards [eventually_analyticAt_realFourSpaceToComplexPair h] with y hy
  exact ((hy.contDiffAt (n := ∞)).restrict_scalars ℝ).comp y
    (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)).contDiff.contDiffAt

theorem isSmoothNear_realMapOfComplexPairMap {Φ : ℂ × ℂ → ℂ × ℂ} {x : RealFourSpace} (h : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) :
    IsSmoothNear (realMapOfComplexPairMap Φ) x := by
  filter_upwards [isSmoothNear_analytic_comp_toComplexPair h] with y hy
  exact (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace).contDiff.contDiffAt.comp y hy

def complexDet (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : ℂ :=
  (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2

theorem apply_realFourSpaceToComplexPair_eq_add (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : RealFourSpace) : A (realFourSpaceToComplexPair v) =
    ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) • A (1, 0) + ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) • A (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair]

theorem det_realForm (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : (realForm A).det = ‖complexDet A‖ ^ 2 := by
  rw [LeftRightQuaternionMul.det_eq_det_matrix_single]
  set a := (A (1, 0)).1
  set c := (A (1, 0)).2
  set b := (A (0, 1)).1
  set d := (A (0, 1)).2
  have hM : (Matrix.of fun m n : Fin 4 => realForm A (EuclideanSpace.single n 1) m) =
      !![a.re, -a.im, b.re, -b.im; a.im, a.re, b.im, b.re;
        c.re, -c.im, d.re, -d.im; c.im, c.re, d.im, d.re] := by
    ext m n; rw [Matrix.of_apply, realForm_apply, apply_realFourSpaceToComplexPair_eq_add]
    fin_cases m <;> fin_cases n <;> simp [complexPairToRealFourSpace, a, b, c, d]
  rw [hM, Complex.sq_norm, Complex.normSq_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, complexDet, Complex.mul_re, Complex.mul_im,
    show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl,
    show (Fin.succAbove (3 : Fin 4) 2) = 2 from rfl]
  ring

theorem analyticAt_complexDerivDet {Φ : ℂ × ℂ → ℂ × ℂ} {z : ℂ × ℂ} (h : AnalyticAt ℂ Φ z) :
    AnalyticAt ℂ (complexDerivDet Φ) z := by
  have hd := h.fderiv
  have e : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => fderiv ℂ Φ z w) z := fun w =>
    ((ContinuousLinearMap.apply ℂ (ℂ × ℂ) w).analyticAt _).comp hd
  have e1 : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => (fderiv ℂ Φ z w).1) z := fun w =>
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (e w)
  have e2 : ∀ w : ℂ × ℂ, AnalyticAt ℂ (fun z => (fderiv ℂ Φ z w).2) z := fun w =>
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (e w)
  exact ((e1 _).mul (e2 _)).sub ((e1 _).mul (e2 _))

theorem det_comp (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A ∘L B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det]; exact LinearMap.det_comp _ _

def conjCLM : RealFourSpace →L[ℝ] RealFourSpace := (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L
  ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.prodMap
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap) ∘L (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ))

theorem coe_conjCLM : (conjCLM : RealFourSpace → RealFourSpace) = realMapOfComplexPairMap conjComplexPair := by
  funext v; simp [conjCLM, realMapOfComplexPairMap, conjComplexPair, complexPairCLE_apply, complexPairCLE_symm_apply]; rfl

theorem conjCLM_apply (v : RealFourSpace) : conjCLM v = WithLp.toLp 2 ![v 0, -v 1, v 2, -v 3] := by
  ext m; fin_cases m <;> simp [conjCLM, complexPairCLE_apply, complexPairCLE_symm_apply, complexPairToRealFourSpace, realFourSpaceToComplexPair]

theorem conjCLM_complexPairToRealFourSpace (z : ℂ × ℂ) : conjCLM (complexPairToRealFourSpace z) = complexPairToRealFourSpace (conjComplexPair z) := by
  rw [coe_conjCLM]; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem conjCLM_complexStructure (v : RealFourSpace) : conjCLM (complexStructure v) = -complexStructure (conjCLM v) := by
  ext m; fin_cases m <;> simp [conjCLM_apply, complexStructure_apply]

theorem norm_conjCLM (v : RealFourSpace) : ‖conjCLM v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, conjCLM_apply]; simp [Fin.sum_univ_four]

theorem det_conjCLM : conjCLM.det = 1 := by
  rw [LeftRightQuaternionMul.det_eq_det_matrix_single]
  have hM : (Matrix.of fun m n : Fin 4 => conjCLM (EuclideanSpace.single n 1) m) =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    ext m n; rw [Matrix.of_apply, conjCLM_apply]; fin_cases m <;> fin_cases n <;> simp
  rw [hM]; simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

end HolomorphicMapRealForm
end MonopoleEquations
