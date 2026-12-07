import MonopoleEquations.QuasiCharts.SmoothedArgument
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace AngularFormPrimitive
open TubeModelGeometry

lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

def evenCoordsToComplexLinear : RealFourSpace →ₗ[ℝ] ℂ where
  toFun := evenCoordsToComplex
  map_add' x y := by apply Complex.ext <;> simp [evenCoordsToComplex]
  map_smul' c x := by apply Complex.ext <;> simp [evenCoordsToComplex]

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ := LinearMap.toContinuousLinearMap evenCoordsToComplexLinear

@[simp] lemma evenCoordsToComplexCLM_apply (x : RealFourSpace) : evenCoordsToComplexCLM x = evenCoordsToComplex x := rfl
@[simp] lemma evenCoordsToComplex_re (x : RealFourSpace) : (evenCoordsToComplex x).re = x 0 := rfl
@[simp] lemma evenCoordsToComplex_im (x : RealFourSpace) : (evenCoordsToComplex x).im = x 2 := rfl

def cutoffPotentialOnPlane (y : RealFourSpace) : ℝ := cutoffArgSubStep (evenCoordsToComplex y)

lemma cutoffPotentialOnPlane_contDiff : ContDiff ℝ ∞ cutoffPotentialOnPlane := cutoffArgSubStep_contDiff.comp evenCoordsToComplexCLM.contDiff

lemma cutoffPotentialOnPlane_differentiable : Differentiable ℝ cutoffPotentialOnPlane := cutoffPotentialOnPlane_contDiff.differentiable infty_ne_zero

lemma fderiv_cutoffPotentialOnPlane (x : RealFourSpace) : fderiv ℝ cutoffPotentialOnPlane x = fderiv ℝ cutoffArgSubStep (evenCoordsToComplex x) ∘L evenCoordsToComplexCLM := by
  have h : cutoffPotentialOnPlane = cutoffArgSubStep ∘ evenCoordsToComplexCLM := rfl
  rw [h, fderiv_comp x ((cutoffArgSubStep_contDiff.differentiable infty_ne_zero) _) evenCoordsToComplexCLM.differentiableAt, evenCoordsToComplexCLM.fderiv]
  rfl

def coordProj (i : Fin 4) : RealFourSpace →L[ℝ] ℝ := piLpProj ℝ i

def angularForm (x : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := (‖evenCoordsToComplex x‖ ^ 2)⁻¹ • (coordProj 0 x • coordProj 2 - coordProj 2 x • coordProj 0)

lemma angularForm_apply (x v : RealFourSpace) : angularForm x v = (‖evenCoordsToComplex x‖ ^ 2)⁻¹ * (x 0 * v 2 - x 2 * v 0) := by
  simp [angularForm, coordProj, piLpProj]

lemma argOneForm_eq_angularForm_sub_fderiv (x : RealFourSpace) : argOneForm x = angularForm x - fderiv ℝ cutoffPotentialOnPlane x := rfl

lemma argOneForm_apply (x v : RealFourSpace) :
    argOneForm x v = (‖evenCoordsToComplex x‖ ^ 2)⁻¹ * (x 0 * v 2 - x 2 * v 0) - fderiv ℝ cutoffPotentialOnPlane x v := by
  rw [argOneForm_eq_angularForm_sub_fderiv, sub_apply, angularForm_apply]

lemma contDiff_fderiv_cutoffPotentialOnPlane : ContDiff ℝ ∞ (fderiv ℝ cutoffPotentialOnPlane) :=
  cutoffPotentialOnPlane_contDiff.fderiv_right (m := ∞) (by simp)

lemma argOneForm_contDiffAt {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : ContDiffAt ℝ ∞ argOneForm x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => (‖evenCoordsToComplex y‖ ^ 2)⁻¹) x := by
    have : ContDiffAt ℝ ∞ (fun y : RealFourSpace => ‖evenCoordsToComplexCLM y‖ ^ 2) x :=
      ((contDiff_norm_sq ℝ).comp evenCoordsToComplexCLM.contDiff).contDiffAt
    exact this.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have h2 : ContDiff ℝ ∞ (fun y : RealFourSpace => coordProj 0 y • coordProj 2 - coordProj 2 y • coordProj 0) :=
    ((coordProj 0).contDiff.smul contDiff_const).sub ((coordProj 2).contDiff.smul contDiff_const)
  exact (h1.smul h2.contDiffAt).sub contDiff_fderiv_cutoffPotentialOnPlane.contDiffAt

lemma argOneForm_contDiffOn : ContDiffOn ℝ ∞ argOneForm adaptedDomain := fun _ hx =>
  (argOneForm_contDiffAt hx).contDiffWithinAt

def coordTransformLinear : RealFourSpace →ₗ[ℝ] RealFourSpace where
  toFun := negPlaneInvolution
  map_add' x y := by ext i; fin_cases i <;> simp [negPlaneInvolution] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [negPlaneInvolution]

def coordTransformCLM : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap coordTransformLinear

@[simp] lemma coordTransformCLM_apply (x : RealFourSpace) : coordTransformCLM x = negPlaneInvolution x := rfl

lemma evenCoordsToComplex_negPlaneInvolution (x : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution x) = -evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex, negPlaneInvolution]

lemma cutoffPotentialOnPlane_comp_coordTransformCLM : cutoffPotentialOnPlane ∘ coordTransformCLM = cutoffPotentialOnPlane := by
  funext y; simp [cutoffPotentialOnPlane, evenCoordsToComplex_negPlaneInvolution, cutoffArgSubStep_neg]

lemma argOneForm_negPlaneInvolution (x v : RealFourSpace) : argOneForm (negPlaneInvolution x) (negPlaneInvolution v) = argOneForm x v := by
  have hd : fderiv ℝ cutoffPotentialOnPlane x = fderiv ℝ cutoffPotentialOnPlane (coordTransformCLM x) ∘L coordTransformCLM := by
    conv_lhs => rw [← cutoffPotentialOnPlane_comp_coordTransformCLM]
    rw [fderiv_comp x (cutoffPotentialOnPlane_differentiable _) coordTransformCLM.differentiableAt, coordTransformCLM.fderiv]
  rw [argOneForm_apply, argOneForm_apply, hd, evenCoordsToComplex_negPlaneInvolution, norm_neg]
  simp only [ContinuousLinearMap.comp_apply, coordTransformCLM_apply]
  simp [negPlaneInvolution]

lemma evenCoordsToComplex_add_of_apply_zero_of_apply_two (c y : RealFourSpace) (hc0 : c 0 = 0) (hc2 : c 2 = 0) : evenCoordsToComplex (y + c) = evenCoordsToComplex y := by
  apply Complex.ext <;> simp [evenCoordsToComplex, hc0, hc2]

lemma argOneForm_add_of_evenCoords_eq_zero (c : RealFourSpace) (hc0 : c 0 = 0) (hc2 : c 2 = 0) (y : RealFourSpace) : argOneForm (y + c) = argOneForm y := by
  have hg : (fun z => cutoffPotentialOnPlane (z + c)) = cutoffPotentialOnPlane := by funext z; simp [cutoffPotentialOnPlane, evenCoordsToComplex_add_of_apply_zero_of_apply_two c z hc0 hc2]
  have hd : fderiv ℝ cutoffPotentialOnPlane (y + c) = fderiv ℝ cutoffPotentialOnPlane y := by rw [← fderiv_comp_add_right, hg]
  rw [argOneForm_eq_angularForm_sub_fderiv, argOneForm_eq_angularForm_sub_fderiv, hd]
  congr 1
  ext v
  rw [angularForm_apply, angularForm_apply, evenCoordsToComplex_add_of_apply_zero_of_apply_two c y hc0 hc2]
  simp [hc0, hc2]

lemma angleShift_eq_add (a b : ℝ) (x : RealFourSpace) : angleShift a b x = x + WithLp.toLp 2 ![0, a, 0, b] := by
  ext i; fin_cases i <;> simp [angleShift]

lemma argOneForm_angleShift (a b : ℝ) (x : RealFourSpace) : argOneForm (angleShift a b x) = argOneForm x := by
  rw [angleShift_eq_add]; exact argOneForm_add_of_evenCoords_eq_zero _ (by simp) (by simp) x

lemma argOneForm_apply_single_odd_eq_zero (x : RealFourSpace) : argOneForm x (EuclideanSpace.single 1 1) = 0 ∧
    argOneForm x (EuclideanSpace.single 3 1) = 0 := by
  have h1 : evenCoordsToComplex (EuclideanSpace.single 1 1) = 0 := by apply Complex.ext <;> simp [evenCoordsToComplex]
  have h3 : evenCoordsToComplex (EuclideanSpace.single 3 1) = 0 := by apply Complex.ext <;> simp [evenCoordsToComplex]
  constructor
  · rw [argOneForm_apply, fderiv_cutoffPotentialOnPlane, ContinuousLinearMap.comp_apply, evenCoordsToComplexCLM_apply, h1]; simp
  · rw [argOneForm_apply, fderiv_cutoffPotentialOnPlane, ContinuousLinearMap.comp_apply, evenCoordsToComplexCLM_apply, h3]; simp

end AngularFormPrimitive
end MonopoleEquations
