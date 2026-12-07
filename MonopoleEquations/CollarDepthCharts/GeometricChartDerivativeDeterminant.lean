import MonopoleEquations.CollarDepthCharts.DepthSmoothnessConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

theorem det_eq_apply_single_zero_of_apply_eq (T : RealFourSpace →L[ℝ] RealFourSpace) (hT : ∀ i : Fin 4, i ≠ 0 → ∀ v, T v i = v i) :
    T.det = T (EuclideanSpace.single 0 1) 0 := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hM : ∀ i j, LinearMap.toMatrix b b (T : RealFourSpace →ₗ[ℝ] RealFourSpace) i j = T (EuclideanSpace.single j 1) i := by
    intro i j; rw [LinearMap.toMatrix_apply]; simp [b]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_of_upperTriangular]
  · rw [Fin.prod_univ_four]; simp only [hM]
    rw [hT 1 (by decide), hT 2 (by decide), hT 3 (by decide)]; simp
  · intro i j hij
    rw [hM, hT i ((Fin.zero_le j).trans_lt hij).ne']
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    simp [hne]

theorem isOpen_chartCuspComplement (g : GluingData) (h : IsOpen g.cuspComplement) : IsOpen (chartCuspComplement g) :=
  h.preimage contDiff_secondComplexCoord.continuous

theorem secondComplexCoord_add_smul_single_zero (x : RealFourSpace) (t : ℝ) : secondComplexCoordinate (x + t • EuclideanSpace.single 0 1) = secondComplexCoordinate x := by
  apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]

theorem add_smul_single_zero_apply_zero (x : RealFourSpace) (t : ℝ) : (x + t • EuclideanSpace.single 0 1 : RealFourSpace) 0 = x 0 + t := by
  simp

theorem hasFDerivAt_geometricChart (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (h : DepthSmoothnessConditions c g be cW)
    (ho : IsOpen g.cuspComplement) (x : RealFourSpace) (hx : x ∈ chartCuspComplement g) :
    HasFDerivAt (geometricChart c g be S cW y) (fderiv ℝ (geometricChart c g be S cW y) x) x ∧
    (∀ i : Fin 4, i ≠ 0 → ∀ v, fderiv ℝ (geometricChart c g be S cW y) x v i = v i) ∧
    fderiv ℝ (geometricChart c g be S cW y) x (EuclideanSpace.single 0 1) 0 = sliceDeriv c g be S cW y (secondComplexCoordinate x) (x 0) := by
  have hca : ContDiffAt ℝ ∞ (fun p : ℝ × RealFourSpace => geometricChart c g be S cW p.1 p.2) (y, x) :=
    (contDiffOn_geometricChart c g be S cW h).contDiffAt (prod_mem_nhds univ_mem ((isOpen_chartCuspComplement g ho).mem_nhds hx))
  have hc : ContDiffAt ℝ ∞ (geometricChart c g be S cW y) x :=
    hca.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hT : HasFDerivAt (geometricChart c g be S cW y) (fderiv ℝ (geometricChart c g be S cW y) x) x :=
    (hc.differentiableAt (by simp)).hasFDerivAt
  set T := fderiv ℝ (geometricChart c g be S cW y) x
  refine ⟨hT, fun i hi v => ?_, ?_⟩
  · have h1 := (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.comp x hT
    have e : ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) ∘ geometricChart c g be S cW y) = (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) := by
      funext w; simp [geometricChart_apply, hi]
    rw [e] at h1
    have := h1.unique (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).hasFDerivAt
    have := congrArg (fun L : RealFourSpace →L[ℝ] ℝ => L v) this
    simpa using this
  · have hl : HasDerivAt (fun t : ℝ => x + t • (EuclideanSpace.single 0 1 : RealFourSpace)) ((1 : ℝ) • EuclideanSpace.single 0 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 1 : RealFourSpace)).const_add x
    have h1 := ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.comp x hT).comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by simp)
    have e : ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) ∘ geometricChart c g be S cW y) ∘
        (fun t : ℝ => x + t • (EuclideanSpace.single 0 1 : RealFourSpace)) = fun t => firstCoordOfTransform c g be S cW y (secondComplexCoordinate x) (x 0 + t) := by
      funext t; simp only [Function.comp_apply]
      rw [show (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) (geometricChart c g be S cW y (x + t • EuclideanSpace.single 0 1)) =
        geometricChart c g be S cW y (x + t • EuclideanSpace.single 0 1) 0 from rfl, geometricChart_apply_zero, secondComplexCoord_add_smul_single_zero, add_smul_single_zero_apply_zero]
    rw [e] at h1
    have h2 : HasDerivAt (fun t => firstCoordOfTransform c g be S cW y (secondComplexCoordinate x) (x 0 + t)) (sliceDeriv c g be S cW y (secondComplexCoordinate x) (x 0 + 0) * 1) 0 :=
      (hasDerivAt_firstCoordOfTransform c g be S cW y (secondComplexCoordinate x) (x 0 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
    have := h1.unique h2
    simpa using this

theorem det_fderiv_geometricChart_pos (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (h : DepthSmoothnessConditions c g be cW)
    (ho : IsOpen g.cuspComplement) (x : RealFourSpace) (hx : x ∈ chartCuspComplement g) (hG : SliceInequalities c g be cW y (secondComplexCoordinate x)) :
    (fderiv ℝ (geometricChart c g be S cW y) x).IsInvertible ∧ 0 < (fderiv ℝ (geometricChart c g be S cW y) x).det := by
  obtain ⟨-, h1, h2⟩ := hasFDerivAt_geometricChart c g be S cW y h ho x hx
  have hd : (fderiv ℝ (geometricChart c g be S cW y) x).det = sliceDeriv c g be S cW y (secondComplexCoordinate x) (x 0) := by
    rw [det_eq_apply_single_zero_of_apply_eq _ h1, h2]
  have hp : 0 < (fderiv ℝ (geometricChart c g be S cW y) x).det := by rw [hd]; exact sliceDeriv_pos c g be S cW y _ hG _
  exact ⟨⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hp.ne'⟩, hp⟩

end MonopoleEquations.DepthChartInverse
