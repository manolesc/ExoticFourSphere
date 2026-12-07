import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PerturbationLinearCombinationEval
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem eval_zero (x : MatterSpace) : (0 : BoundedPolynomialMap).eval x = 0 := by simp [BoundedPolynomialMap.eval]

theorem eval_linearCombination {n : ℕ} (l : RealCoordinateSpace n) (e : Fin n → ℂ → BoundedPolynomialMap) (z : ℂ) (x : MatterSpace) :
    (linearCombination l e z).eval x = ∑ j, l j • (e j z).eval x := by
  simp only [BoundedPolynomialMap.eval, linearCombination, Finset.sum_apply, ContinuousMultilinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

theorem differentiable_eval (e : BoundedPolynomialMap) : Differentiable ℝ e.eval := by
  unfold BoundedPolynomialMap.eval
  intro x
  refine DifferentiableAt.fun_sum fun d _ => ?_
  exact (((e d).contDiff (n := 1)).comp (contDiff_pi.2 fun _ => contDiff_id)).differentiable (by norm_num) x

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem fderiv_eval_linearCombination {n : ℕ} (l : RealCoordinateSpace n) (e : Fin n → ℂ → BoundedPolynomialMap) (z : ℂ) (x w : MatterSpace) :
    fderiv ℝ (linearCombination l e z).eval x w = ∑ j, l j • fderiv ℝ (e j z).eval x w := by
  have h : (linearCombination l e z).eval = fun y => ∑ j, l j • (e j z).eval y := funext (eval_linearCombination l e z)
  have hd : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun y => l j • (e j z).eval y) x :=
    fun j _ => (differentiable_eval _ x).const_smul (l j)
  rw [h, fderiv_fun_sum (A := fun j y => l j • (e j z).eval y) hd, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_const_smul (differentiable_eval _ x) (l j)]
  rfl

theorem fderiv_eval_zero (x w : MatterSpace) : fderiv ℝ (0 : BoundedPolynomialMap).eval x w = 0 := by
  have h : (0 : BoundedPolynomialMap).eval = fun _ => 0 := funext eval_zero
  rw [h]; simp

set_option maxHeartbeats 1600000 in
theorem contDiff_fderiv_eval (hA : FrameChangeActionProperties) : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => fderiv ℝ p.1.eval p.2) := by
  have hF : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) :=
    (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1
  have h1 : ContDiff ℝ ∞ (fun q : (BoundedPolynomialMap × MatterSpace) × MatterSpace => q.1.1.eval q.2) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (f := fun p : BoundedPolynomialMap × MatterSpace => p.1.eval) (g := fun p : BoundedPolynomialMap × MatterSpace => p.2) h1 contDiff_snd (by simp)

theorem spinorComponent_apply (x : FieldSpace) : spinorComponent x = x.snd := rfl

theorem contDiff_linearCombination {n : ℕ} (l : RealCoordinateSpace n) (e : Fin n → ℂ → BoundedPolynomialMap) (h : ∀ j, ContDiff ℝ ∞ (e j)) :
    ContDiff ℝ ∞ (linearCombination l e) := by
  have : linearCombination l e = fun z => ∑ j, l j • e j z := rfl
  rw [this]
  exact ContDiff.sum fun j _ => (h j).const_smul (l j)

theorem linearCombination_eq_zero_of_norm_le_or_le {n : ℕ} (l : RealCoordinateSpace n) {e : Fin n → ℂ → BoundedPolynomialMap} {R₁ R₂ α : ℝ} (hP : ∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) (z : ℂ)
    (h : ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖) : linearCombination l e z = 0 := by
  simp [linearCombination, (hP _).eq_zero_of_norm_le_or_ge z h]

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem apply_inverse_of_isInvertible {f : X →L[ℝ] Y} (h : f.IsInvertible) (w : Y) : f (f.inverse w) = w := by
  obtain ⟨E, rfl⟩ := h
  simp [ContinuousLinearMap.inverse_equiv]
theorem injective_of_isInvertible {f : X →L[ℝ] Y} (h : f.IsInvertible) : Function.Injective f := by
  obtain ⟨E, rfl⟩ := h
  exact E.injective
theorem inverse_apply_comm_of_comp_comm {f σ : X →L[ℝ] X} (h : f.IsInvertible) (hc : f ∘L σ = σ ∘L f) (w : X) :
    f.inverse (σ w) = σ (f.inverse w) := by
  apply injective_of_isInvertible h
  rw [apply_inverse_of_isInvertible h]
  have := congrArg (fun g : X →L[ℝ] X => g (f.inverse w)) hc
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [this, apply_inverse_of_isInvertible h]
end

theorem fieldDiagonal_isInvertible (hF : FieldComponentProperties) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : (fieldDiagonal a b c).IsInvertible := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, h21, -⟩ := hF
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := fieldDiagonal a⁻¹ b⁻¹ c⁻¹) ?_ ?_
  · rw [((h20 a b c).2.2.2.2 a⁻¹ b⁻¹ c⁻¹).1, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, h21]
    rfl
  · rw [((h20 a⁻¹ b⁻¹ c⁻¹).2.2.2.2 a b c).1, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, h21]
    rfl

theorem connectionWeights_spinorWeight_pos (hW : ScaleFunctionsProperties) (D : CouplingPath) (s : ℝ) (z : ℂ) : 0 < D.baseConnectionWeight s z ∧ 0 < D.fiberConnectionWeight s z ∧ 0 < D.spinorWeight s z := by
  obtain ⟨-, -, hg, -⟩ := hW
  have h1 : 0 < lengthScale z := (hg z).1
  have h2 : 0 < slowWeight z := lt_of_lt_of_le one_pos (hg z).2.2.1
  have h3 : 0 < coshWeight z := by unfold coshWeight; positivity
  have h4 : 0 < doubledLengthScale z := (hg (2 * z)).1
  have hb : 0 < D.commonWeight s z := by unfold CouplingPath.commonWeight; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold CouplingPath.baseConnectionWeight; positivity
  · unfold CouplingPath.fiberConnectionWeight; positivity
  · unfold CouplingPath.spinorWeight; positivity

theorem fieldNormalization_eq_fieldDiagonal_comp (hW : ScaleFunctionsProperties) (hF : FieldComponentProperties) (D : CouplingPath) (s : ℝ) (z z' : ℂ) :
    D.fieldNormalization s z = fieldDiagonal (D.baseConnectionWeight s z / D.baseConnectionWeight s z') (D.fiberConnectionWeight s z / D.fiberConnectionWeight s z') (D.spinorWeight s z / D.spinorWeight s z') ∘L D.fieldNormalization s z' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -⟩ := hF
  obtain ⟨p1, p2, p3⟩ := connectionWeights_spinorWeight_pos hW D s z'
  unfold CouplingPath.fieldNormalization
  rw [← ContinuousLinearMap.comp_assoc, ((h20 _ _ _).2.2.2.2 _ _ _).1, div_mul_cancel₀ _ p1.ne',
    div_mul_cancel₀ _ p2.ne', div_mul_cancel₀ _ p3.ne']

theorem fieldNormalization_isInvertible_of_one (hW : ScaleFunctionsProperties) (hF : FieldComponentProperties) (D : CouplingPath) (s : ℝ) (h1 : (D.fieldNormalization s 1).IsInvertible) (z : ℂ) :
    (D.fieldNormalization s z).IsInvertible := by
  obtain ⟨p1, p2, p3⟩ := connectionWeights_spinorWeight_pos hW D s z
  obtain ⟨q1, q2, q3⟩ := connectionWeights_spinorWeight_pos hW D s 1
  rw [fieldNormalization_eq_fieldDiagonal_comp hW hF D s z 1]
  exact (fieldDiagonal_isInvertible hF (div_pos p1 q1).ne' (div_pos p2 q2).ne' (div_pos p3 q3).ne').comp h1

theorem fieldNormalization_comm_fieldNegationSymmetry (hF : FieldComponentProperties) (D : CouplingPath) (s : ℝ) (z : ℂ) : D.fieldNormalization s z ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L D.fieldNormalization s z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -, -, -, -, -, h26, -⟩ := hF
  unfold CouplingPath.fieldNormalization
  rw [ContinuousLinearMap.comp_assoc, (h26 D.sqrtTwiceCoupling).1, ← ContinuousLinearMap.comp_assoc, (h20 _ _ _).1,
    ContinuousLinearMap.comp_assoc]

theorem fieldNormalization_neg (hMW : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.fieldNormalization s (-z) = D.fieldNormalization s z := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsym⟩ := hMW.2.2.2.2.2.2 D hD
  unfold CouplingPath.fieldNormalization
  rw [(hsym s z).1, (hsym s z).2.1, (hsym s z).2.2.1]

theorem deformationEquationProj_gaugeIncl_add_equationIncl (hF : FieldComponentProperties) (a : GaugeAlgebra) (b : EquationSpace) : deformationEquationProj (deformationGaugeIncl a + deformationEquationIncl b) = b := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, h11, -⟩ := hF
  have e1 := congrArg (fun g : EquationSpace →L[ℝ] EquationSpace => g b) h9
  have e2 := congrArg (fun g : GaugeAlgebra →L[ℝ] EquationSpace => g a) h11
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  rw [map_add, e1, e2]
  simp

theorem deformationGaugeProj_gaugeIncl_add_equationIncl (hF : FieldComponentProperties) (a : GaugeAlgebra) (b : EquationSpace) : deformationGaugeProj (deformationGaugeIncl a + deformationEquationIncl b) = a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, h12, -⟩ := hF
  have e1 := congrArg (fun g : GaugeAlgebra →L[ℝ] GaugeAlgebra => g a) h10
  have e2 := congrArg (fun g : EquationSpace →L[ℝ] GaugeAlgebra => g b) h12
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  rw [map_add, e1, e2]
  simp

theorem contDiffOn_apply_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (s : ℝ) : ContDiffOn ℝ ∞ (m s) originComplement :=
  h.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨trivial, hz⟩)

theorem contDiffOn_equationNormalization (hF : FieldComponentProperties) (hMW : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun z => D.equationNormalization s z) originComplement := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨L, hL⟩, -⟩ := hF
  obtain ⟨-, -, -, -, -, -, -, -, -, hna, hnh, hnf, -⟩ := hMW.2.2.2.2.2.2 D hD
  have e : (fun z => D.equationNormalization s z) = fun z => (L (D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z)).comp (equationCouplingScale D.invSqrtTwiceCoupling) := by
    funext z
    unfold CouplingPath.equationNormalization
    rw [hL]
  rw [e]
  exact (L.contDiff.comp_contDiffOn ((contDiffOn_apply_of_isWeightFamily hna s).prodMk ((contDiffOn_apply_of_isWeightFamily hnh s).prodMk (contDiffOn_apply_of_isWeightFamily hnf s)))).clm_comp
    contDiffOn_const

end PerturbationLinearCombinationEval
end MonopoleEquations
