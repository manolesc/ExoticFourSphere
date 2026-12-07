import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FrameChangeFieldStrength
open _root_.MonopoleEquations.Frame

variable {r s : ℕ}

theorem bracket_anticomm (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  show InfinitesimalGaugeAlgebra.ofGaugeAlgebra _ = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra _
  rw [← map_neg]; congr 1; simp

def tensorToCLM : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s) :=
  ∑ j : Fin 4, (ContinuousLinearMap.smulRightL ℝ RealFourSpace (InfinitesimalGaugeAlgebra r s) (piLpProj ℝ j)) ∘L piLpProj (InfinitesimalGaugeAlgebra r s) j

theorem tensorToCLM_apply (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (w : RealFourSpace) : tensorToCLM a w = ∑ j, w j • a j := by
  simp [tensorToCLM]

def coordinateForm (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s := tensorToCLM (A y) ∘L e.coframe y

theorem coordinateForm_apply (e : Frame) (A : GaugePotential r s) (y v : RealFourSpace) : coordinateForm e A y v = ∑ j, e.coframe y v j • A y j := by
  simp [coordinateForm, tensorToCLM_apply]

variable {e e' : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {x : RealFourSpace}

theorem contDiffOn_coordinateForm (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinateForm e A) U :=
  (contDiffOn_const.clm_apply hA).clm_comp he.contDiffOn_coframe

theorem coordinateForm_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (j : Fin 4) : coordinateForm e A x (e.basisVector j x) = A x j := by
  rw [coordinateForm_apply]; simp [Frame.basisVector, he.coframe_apply_frame hx]

theorem changeFrame_eq_frameComponents_coordinateForm (e e' : Frame) (A : GaugePotential r s) (y : RealFourSpace) :
    changeFrame e e' A y = frameComponents e' (coordinateForm e A) y := by
  ext i; simp [changeFrame, frameComponents, pullbackTensorMap, coordinateForm_apply, Frame.basisVector]

theorem frameComponents_coordinateForm (he : e.IsSmoothOn U) (hx : x ∈ U) : frameComponents e (coordinateForm e A) x = A x := by
  ext j; simp [frameComponents, coordinateForm_basisVector he hx]

def curvatureOfForm (α : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x v w : RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  fderiv ℝ α x v w - fderiv ℝ α x w v + InfinitesimalGaugeAlgebra.bracket (α x v) (α x w)

theorem fieldStrength_frameComponents (he : e.IsSmoothOn U) {α : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)} (hα : ContDiffOn ℝ ∞ α U)
    (hx : x ∈ U) (i j : Fin 4) :
    fieldStrength e (frameComponents e α) x i j = curvatureOfForm α x (e.basisVector i x) (e.basisVector j x) := by
  have hv : ∀ k, DifferentiableAt ℝ (e.basisVector k) x := fun k => he.differentiableAt (he.contDiffOn_basisVector k) hx
  have ha : DifferentiableAt ℝ α x := he.differentiableAt hα hx
  have hd : ∀ a b, e.directionalDeriv a (fun y => α y (e.basisVector b y)) x =
      fderiv ℝ α x (e.basisVector a x) (e.basisVector b x) + α x (fderiv ℝ (e.basisVector b) x (e.basisVector a x)) := fun a b => by
    rw [directionalDeriv_clm_apply ha (hv b)]; rfl
  have hb : VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x =
      fderiv ℝ (e.basisVector j) x (e.basisVector i x) - fderiv ℝ (e.basisVector i) x (e.basisVector j x) := rfl
  have hc : ∑ k, e.structureCoeff i j k x • α x (e.basisVector k x) =
      α x (fderiv ℝ (e.basisVector j) x (e.basisVector i x) - fderiv ℝ (e.basisVector i) x (e.basisVector j x)) := by
    rw [← hb, he.vectorFieldBracket_basisVector hx, map_sum]; simp only [map_smul]
  show e.directionalDeriv i (fun y => α y (e.basisVector j y)) x - e.directionalDeriv j (fun y => α y (e.basisVector i y)) x +
      InfinitesimalGaugeAlgebra.bracket (α x (e.basisVector i x)) (α x (e.basisVector j x)) - ∑ k, e.structureCoeff i j k x • α x (e.basisVector k x) = _
  rw [hd, hd, hc, map_sub]; simp only [curvatureOfForm]; abel

theorem fieldStrength_congr {B : GaugePotential r s} (hU : IsOpen U) (hAB : Set.EqOn A B U) (hx : x ∈ U) :
    fieldStrength e A x = fieldStrength e B x := by
  have hev : A =ᶠ[𝓝 x] B := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hAB
  have h1 : ∀ k, (fun y => A y k) =ᶠ[𝓝 x] (fun y => B y k) := fun k => hev.mono fun y hy => by
    simp only [hy]
  have hx' : A x = B x := hAB hx
  unfold fieldStrength; congr 1; funext i; congr 1; funext j
  rw [directionalDeriv_congr (h1 j) i, directionalDeriv_congr (h1 i) j, hx']

theorem bilinear_sum_smul_sum_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (B : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] M)
    (a b : Fin 4 → ℝ) (u : Fin 4 → RealFourSpace) :
    B (∑ k, a k • u k) (∑ l, b l • u l) = ∑ k, ∑ l, (a k * b l) • B (u k) (u l) := by
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; congr 1; funext k; congr 1; funext l; rw [mul_comm]

theorem curvatureOfForm_eq_fderiv_sub_flip_add_bracket (α : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x v w : RealFourSpace) : curvatureOfForm α x v w =
    (fderiv ℝ α x - (fderiv ℝ α x).flip + InfinitesimalGaugeAlgebra.bracket.bilinearComp (α x) (α x)) v w := by
  simp [curvatureOfForm]

theorem curvatureOfForm_sum_smul_sum_smul (α : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) (a b : Fin 4 → ℝ) (u : Fin 4 → RealFourSpace) :
    curvatureOfForm α x (∑ k, a k • u k) (∑ l, b l • u l) = ∑ k, ∑ l, (a k * b l) • curvatureOfForm α x (u k) (u l) := by
  simp only [curvatureOfForm_eq_fderiv_sub_flip_add_bracket]; exact bilinear_sum_smul_sum_smul _ a b u

theorem contDiffOn_changeFrame (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (changeFrame e e' A) U := by
  have h2 : changeFrame e e' A = frameComponents e' (coordinateForm e A) := funext (changeFrame_eq_frameComponents_coordinateForm e e' A)
  rw [h2]
  show ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i => coordinateForm e A y (e'.basisVector i y) : CotangentTensor (InfinitesimalGaugeAlgebra r s))) U
  exact contDiffOn_toLp fun i => (contDiffOn_coordinateForm he hA).clm_apply (he'.contDiffOn_basisVector i)

theorem fieldStrength_changeFrame (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) : fieldStrength e' (changeFrame e e' A) x = pullbackTensorMap (e.coframe x ∘L e' x)
      (pullbackTensorMap (e.coframe x ∘L e' x) (ContinuousLinearMap.id ℝ _)) (fieldStrength e A x) := by
  have h1 : fieldStrength e A x = fieldStrength e (frameComponents e (coordinateForm e A)) x :=
    fieldStrength_congr he.isOpen (fun y hy => (frameComponents_coordinateForm he hy).symm) hx
  have h2 : changeFrame e e' A = frameComponents e' (coordinateForm e A) := funext (changeFrame_eq_frameComponents_coordinateForm e e' A)
  have hv : ∀ i, e'.basisVector i x = ∑ k, (e.coframe x (e'.basisVector i x)) k • e.basisVector k x := fun i => by
    conv_lhs => rw [← he.frame_apply_coframe hx (e'.basisVector i x), apply_eq_sum_basisVector]
  have h3 := fieldStrength_frameComponents he (contDiffOn_coordinateForm he hA) hx
  rw [h2, h1]
  ext i j : 2
  rw [fieldStrength_frameComponents he' (contDiffOn_coordinateForm he hA) hx, hv i, hv j, curvatureOfForm_sum_smul_sum_smul]
  simp [pullbackTensorMap, h3, Finset.smul_sum, smul_smul, Frame.basisVector]

theorem cotangentTensorMap_id_comp (O O' : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ _) (pullbackTensorMap O' (ContinuousLinearMap.id ℝ _) w) =
      pullbackTensorMap (O' ∘L O) (ContinuousLinearMap.id ℝ _) w := by
  ext i : 1
  have h := apply_eq_sum_basisVector (fun _ => O') 0 (O (EuclideanSpace.single i 1))
  simp only [Frame.basisVector] at h
  simp [pullbackTensorMap, h, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem changeFrame_changeFrame (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U) (hx : x ∈ U) :
    changeFrame e' e (changeFrame e e' A) x = A x := by
  have hid : (e.coframe x ∘L e' x) ∘L (e'.coframe x ∘L e x) = ContinuousLinearMap.id ℝ RealFourSpace := by
    ext1 v; simp [he'.frame_apply_coframe hx, he.coframe_apply_frame hx]
  simp only [changeFrame]; rw [cotangentTensorMap_id_comp, hid]
  ext i : 1
  simp [pullbackTensorMap]

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show e.directionalDeriv j (fun y => A y i) x - e.directionalDeriv i (fun y => A y j) x + InfinitesimalGaugeAlgebra.bracket (A x j) (A x i) -
      ∑ k, e.structureCoeff j i k x • A x k = -(e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
      InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  rw [bracket_anticomm (A x j)]
  simp only [structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib]; abel

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det := by
  show LinearMap.det ((f : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (g : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact LinearMap.det_comp _ _

theorem det_coframe_mul_det (he : e.IsSmoothOn U) (hx : x ∈ U) : (e.coframe x).det * (e x).det = 1 := by
  have h : e.coframe x ∘L e x = ContinuousLinearMap.id ℝ RealFourSpace := by ext1 v; simp [he.coframe_apply_frame hx]
  rw [← det_comp, h]; simp [ContinuousLinearMap.det]

theorem topologicalChargeDensity_mul_volumeDensity_changeFrame [Fact TopologicalChargeDensityFormulas] (he : e.IsSmoothOn U) (he' : e'.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (hpos : 0 < (e.coframe x ∘L e' x).det) (f : GaugeFactor r s) :
    topologicalChargeDensity f (fieldStrength e' (changeFrame e e' A) x) * e'.volumeDensity x = topologicalChargeDensity f (fieldStrength e A x) * e.volumeDensity x := by
  rw [fieldStrength_changeFrame he he' hA hx,
    ((Fact.out (p := TopologicalChargeDensityFormulas)) f (fieldStrength e A x) (fun i j => fieldStrength_swap e A x i j)).2.2]
  have h1 := det_coframe_mul_det he hx
  have hne := he.det_ne_zero hx
  rw [det_comp] at hpos ⊢
  simp only [Frame.volumeDensity]
  set a := (e.coframe x).det
  set b := (e' x).det
  set c := (e x).det
  have hb : |b| = a * b * |c| := by
    rw [← abs_of_pos hpos, ← abs_mul]; congr 1
    calc b = (a * c) * b := by rw [h1, one_mul]
      _ = a * b * c := by ring
  rw [hb]
  have hc : |c| ≠ 0 := abs_ne_zero.mpr hne
  field_simp
  exact mul_div_cancel_left₀ _ hpos.ne'

end FrameChangeFieldStrength

open FrameChangeFieldStrength in
theorem fieldStrengthChangeOfFrame_holds [Fact TopologicalChargeDensityFormulas] : FieldStrengthChangeOfFrame := by
  intro r s e e' U A he he' hA
  exact ⟨contDiffOn_changeFrame he he' hA, fun x hx => ⟨fieldStrength_changeFrame he he' hA hx,
    changeFrame_changeFrame he he' hx, fun hpos f => topologicalChargeDensity_mul_volumeDensity_changeFrame he he' hA hx hpos f⟩⟩

instance instFactFieldStrengthChangeOfFrame [Fact TopologicalChargeDensityFormulas] : Fact FieldStrengthChangeOfFrame := ⟨fieldStrengthChangeOfFrame_holds⟩

end MonopoleEquations
