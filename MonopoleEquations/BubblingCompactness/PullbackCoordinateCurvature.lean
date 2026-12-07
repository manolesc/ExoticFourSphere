import MonopoleEquations.BubblingCompactness.CoordinateCurvature
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.CurvaturePullback

variable {r s : ℕ}

def pullbackCoordOneForm (e' : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (y : RealFourSpace) : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  (coordOneForm e' A (ψ y)).comp (fderiv ℝ ψ y)

theorem coordCurvature_pullbackCoordOneForm (e' : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (x : RealFourSpace)
    (hb : DifferentiableAt ℝ (coordOneForm e' A) (ψ x)) (hψ : ContDiffAt ℝ ∞ ψ x) (v w : RealFourSpace) :
    coordCurvature (pullbackCoordOneForm e' A ψ) x v w = coordCurvature (coordOneForm e' A) (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) := by
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun y => coordOneForm e' A (ψ y)) x := hb.comp x hψd
  have hsym := hψ.isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hcd : fderiv ℝ (fun y => coordOneForm e' A (ψ y)) x = (fderiv ℝ (coordOneForm e' A) (ψ x)).comp (fderiv ℝ ψ x) :=
    fderiv_comp x hb hψd
  unfold coordCurvature pullbackCoordOneForm
  rw [fderiv_clm_comp hc hψ2, hcd]
  simp only [ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsym v w]
  abel

theorem fderiv_basisVector_eq_sum_matrixEntry (e e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (y : RealFourSpace)
    (heq : fderiv ℝ ψ y ∘L e y = e' (ψ y) ∘L O y) (i : Fin 4) :
    fderiv ℝ ψ y (e.basisVector i y) = ∑ j, matrixEntry (O y) j i • e'.basisVector j (ψ y) := by
  have := congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ))) heq
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [Frame.basisVector, this]
  conv_lhs => rw [eq_sum_smul_single (O y (EuclideanSpace.single i 1))]
  simp [Frame.basisVector, matrixEntry, map_sum, map_smul]

theorem pullbackPotential_eq_pullbackCoordOneForm (e e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (A : GaugePotential r s) (y : RealFourSpace)
    (hinv : (e' (ψ y)).IsInvertible) (heq : fderiv ℝ ψ y ∘L e y = e' (ψ y) ∘L O y) (i : Fin 4) :
    pullbackPotential A ψ O y i = pullbackCoordOneForm e' A ψ y (e.basisVector i y) := by
  simp only [pullbackCoordOneForm, ContinuousLinearMap.comp_apply, fderiv_basisVector_eq_sum_matrixEntry e e' ψ O y heq, map_sum, map_smul,
    coordOneForm_basisVector e' A (ψ y) hinv]
  simp [pullbackPotential, pullbackTensorMap, matrixEntry]

theorem pullbackCoordOneForm_contDiffOn (e' : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (U U' : Set RealFourSpace)
    (he' : e'.IsSmoothOn U') (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hmap : MapsTo ψ U U')
    (hA : ContDiffOn ℝ ∞ A U') : ContDiffOn ℝ ∞ (pullbackCoordOneForm e' A ψ) U :=
  ((coordOneForm_contDiffOn e' A U' he' hA).comp hψ hmap).clm_comp (hψ.fderiv_of_isOpen hU (by simp))

theorem pullbackPotential_contDiffOn (e e' : Frame) (U U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))
    (A : GaugePotential r s) (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U') (hψ : ContDiffOn ℝ ∞ ψ U)
    (hmap : MapsTo ψ U U') (heq : ∀ x ∈ U, fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x)
    (hA : ContDiffOn ℝ ∞ A U') : ContDiffOn ℝ ∞ (pullbackPotential A ψ O) U := by
  have hb := pullbackCoordOneForm_contDiffOn e' A ψ U U' he' he.isOpen hψ hmap hA
  have h : ContDiffOn ℝ ∞
      (fun y => (WithLp.toLp 2 fun i => pullbackCoordOneForm e' A ψ y (e.basisVector i y) : CotangentTensor (InfinitesimalGaugeAlgebra r s))) U := by
    refine (contDiffOn_piLp 2).2 fun i => ?_
    exact hb.clm_apply (he.contDiffOn.clm_apply contDiffOn_const)
  refine h.congr fun y hy => ?_
  ext i
  rw [pullbackPotential_eq_pullbackCoordOneForm e e' ψ O A y (he'.isInvertible _ (hmap hy)) (heq y hy) i]

theorem fieldStrength_pullbackPotential (e e' : Frame) (U U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))
    (A : GaugePotential r s) (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U') (hψ : ContDiffOn ℝ ∞ ψ U)
    (hmap : MapsTo ψ U U') (heq : ∀ x ∈ U, fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x)
    (hA : ContDiffOn ℝ ∞ A U') (x : RealFourSpace) (hx : x ∈ U) (i j : Fin 4) :
    fieldStrength e (pullbackPotential A ψ O) x i j =
      ∑ m, ∑ n, (matrixEntry (O x) m i * matrixEntry (O x) n j) • fieldStrength e' A (ψ x) m n := by
  have hU := he.isOpen
  have hU' := he'.isOpen
  have hψx : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hU.mem_nhds hx)
  have hbo := coordOneForm_contDiffOn e' A U' he' hA
  have hbx : DifferentiableAt ℝ (coordOneForm e' A) (ψ x) :=
    (hbo.contDiffAt (hU'.mem_nhds (hmap hx))).differentiableAt (by simp)
  have hedx : DifferentiableAt ℝ e x :=
    (he.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he'dx : DifferentiableAt ℝ e' (ψ x) :=
    (he'.contDiffOn.contDiffAt (hU'.mem_nhds (hmap hx))).differentiableAt (by simp)
  have hbp : DifferentiableAt ℝ (pullbackCoordOneForm e' A ψ) x :=
    ((pullbackCoordOneForm_contDiffOn e' A ψ U U' he' hU hψ hmap hA).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, pullbackPotential A ψ O y i = pullbackCoordOneForm e' A ψ y (e.basisVector i y) := by
    filter_upwards [hU.mem_nhds hx] with y hy i
    exact pullbackPotential_eq_pullbackCoordOneForm e e' ψ O A y (he'.isInvertible _ (hmap hy)) (heq y hy) i
  have ev2 : ∀ᶠ y in 𝓝 (ψ x), ∀ i, A y i = coordOneForm e' A y (e'.basisVector i y) := by
    filter_upwards [hU'.mem_nhds (hmap hx)] with y hy i
    exact (coordOneForm_basisVector e' A y (he'.isInvertible y hy) i).symm
  rw [fieldStrength_eq_coordCurvature e _ (pullbackCoordOneForm e' A ψ) x hedx (he.isInvertible x hx) hbp ev i j, coordCurvature_pullbackCoordOneForm e' A ψ x hbx hψx,
    fderiv_basisVector_eq_sum_matrixEntry e e' ψ O x (heq x hx) i, fderiv_basisVector_eq_sum_matrixEntry e e' ψ O x (heq x hx) j, coordCurvature_sum_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [fieldStrength_eq_coordCurvature e' A (coordOneForm e' A) (ψ x) he'dx (he'.isInvertible _ (hmap hx)) hbx ev2 m n]

end MonopoleEquations.CurvaturePullback
