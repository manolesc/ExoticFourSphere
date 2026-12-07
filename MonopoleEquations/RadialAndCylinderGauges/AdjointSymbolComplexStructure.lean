import MonopoleEquations.RadialAndCylinderGauges.WeakAdjointEquation
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationAdjoint
open PlanarFieldEquations

def equationSelfDualProj (a : Fin 3) : EquationSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra a ∘L orthogonalSumFst (SelfDualTensor GaugeAlgebra) MatterSpace
def equationSpinorProj : EquationSpace →L[ℝ] MatterSpace := orthogonalSumSnd (SelfDualTensor GaugeAlgebra) MatterSpace
@[simp] theorem equationSelfDualProj_apply (a : Fin 3) (y : EquationSpace) : equationSelfDualProj a y = y.fst a := rfl
@[simp] theorem equationSpinorProj_apply (y : EquationSpace) : equationSpinorProj y = y.snd := rfl

def adjointSymbolReal : EquationSpace →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM ![0, equationSelfDualProj 0, equationSelfDualProj 1, equationSelfDualProj 2]) equationSpinorProj
def adjointSymbolImag : EquationSpace →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM ![-equationSelfDualProj 1, -equationSelfDualProj 2, 0, equationSelfDualProj 0]) (imaginaryUnitAction 1 ∘L equationSpinorProj)
def fieldComplexStructure : FieldSpace →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM ![connectionProj 1, -connectionProj 0, connectionProj 3, -connectionProj 2]) (-(imaginaryUnitAction 1 ∘L spinorProj))
def equationToField : EquationSpace →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM ![equationSelfDualProj 0, equationSelfDualProj 2, equationSelfDualProj 1, 0]) equationSpinorProj
def fieldRearrange : FieldSpace →L[ℝ] FieldSpace := orthogonalSumProd (piLpCLM ![connectionProj 1, connectionProj 3, connectionProj 2, -connectionProj 0]) spinorProj

@[simp] theorem quaternionMk_re (a b c d : ℝ) : (quaternionMk a b c d).re = a := rfl
@[simp] theorem quaternionMk_imI (a b c d : ℝ) : (quaternionMk a b c d).imI = b := rfl
@[simp] theorem quaternionMk_imJ (a b c d : ℝ) : (quaternionMk a b c d).imJ = c := rfl
@[simp] theorem quaternionMk_imK (a b c d : ℝ) : (quaternionMk a b c d).imK = d := rfl
theorem imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_imaginaryUnits_one : star (imaginaryUnits 1) = -imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits]
theorem imaginaryUnitAction_one_apply_apply (x : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 x) = -x := by
  have h := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_mul (imaginaryUnits 1) (imaginaryUnits 1)
  rw [imaginaryUnits_one_mul_self, map_neg, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one] at h
  have := congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L x) h
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply] at this
  exact this.symm
theorem inner_imaginaryUnitAction_one_left (x y : MatterSpace) : ⟪imaginaryUnitAction 1 x, y⟫ = -⟪x, imaginaryUnitAction 1 y⟫ := by
  have h := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.inner_quaternionMul_left (imaginaryUnits 1) x y
  rw [star_imaginaryUnits_one, map_neg, ContinuousLinearMap.neg_apply, inner_neg_right] at h
  exact h

theorem inner_fieldSpace_eq_sum (v w : FieldSpace) : ⟪v, w⟫ = ⟪v.fst 0, w.fst 0⟫ + ⟪v.fst 1, w.fst 1⟫ + ⟪v.fst 2, w.fst 2⟫ +
    ⟪v.fst 3, w.fst 3⟫ + ⟪v.snd, w.snd⟫ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_four]; rfl
theorem inner_equationSpace_eq_sum (v w : EquationSpace) : ⟪v, w⟫ = ⟪v.fst 0, w.fst 0⟫ + ⟪v.fst 1, w.fst 1⟫ + ⟪v.fst 2, w.fst 2⟫ +
    ⟪v.snd, w.snd⟫ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three]; rfl

theorem inner_principalPartReal_left (w : FieldSpace) (y : EquationSpace) : ⟪principalPartReal w, y⟫ = ⟪w, adjointSymbolReal y⟫ := by
  rw [inner_equationSpace_eq_sum, inner_fieldSpace_eq_sum]; simp [principalPartReal, adjointSymbolReal]; try ring
theorem inner_principalPartImag_left (w : FieldSpace) (y : EquationSpace) : ⟪principalPartImag w, y⟫ = ⟪w, adjointSymbolImag y⟫ := by
  rw [inner_equationSpace_eq_sum, inner_fieldSpace_eq_sum]; simp [principalPartImag, adjointSymbolImag, inner_neg_left, inner_neg_right, inner_imaginaryUnitAction_one_left]; try ring

theorem fieldComplexStructure_isOrthogonalComplexStructure : IsOrthogonalComplexStructure fieldComplexStructure := by
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · apply orthogonalSum_ext
    · refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [fieldComplexStructure]
    · simp [fieldComplexStructure, imaginaryUnitAction_one_apply_apply]
  · rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]; simp [fieldComplexStructure, inner_neg_left, inner_neg_right, inner_imaginaryUnitAction_one_left]; try ring

theorem equationToField_sub_fieldComplexStructure_equationToField (a b : EquationSpace) : equationToField a - fieldComplexStructure (equationToField b) = fieldRearrange (adjointSymbolReal a + adjointSymbolImag b) := by
  apply orthogonalSum_ext
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [equationToField, fieldComplexStructure, fieldRearrange, adjointSymbolReal, adjointSymbolImag] <;> abel
  · simp [equationToField, fieldComplexStructure, fieldRearrange, adjointSymbolReal, adjointSymbolImag]

theorem norm_fieldRearrange (x : FieldSpace) : ‖fieldRearrange x‖ = ‖x‖ := by
  have h : ⟪fieldRearrange x, fieldRearrange x⟫ = ⟪x, x⟫ := by rw [inner_fieldSpace_eq_sum, inner_fieldSpace_eq_sum]; simp [fieldRearrange]; try ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (fieldRearrange x), norm_nonneg x]
theorem norm_equationToField (y : EquationSpace) : ‖equationToField y‖ = ‖y‖ := by
  have h : ⟪equationToField y, equationToField y⟫ = ⟪y, y⟫ := by rw [inner_fieldSpace_eq_sum, inner_equationSpace_eq_sum]; simp [equationToField]; try ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (equationToField y), norm_nonneg y]

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem continuousOn_orthogonalSumProd_apply {U : Set ℂ} {f : ℂ → A →L[ℝ] W} {g : ℂ → A →L[ℝ] W'} {a : A}
    (hf : ContinuousOn (fun z => f z a) U) (hg : ContinuousOn (fun z => g z a) U) :
    ContinuousOn (fun z => orthogonalSumProd (f z) (g z) a) U :=
  (WithLp.prod_continuous_toLp 2 W W').comp_continuousOn (hf.prodMk hg)
theorem continuousOn_piLpCLM_fin_three_apply {U : Set ℂ} {f0 f1 f2 : ℂ → A →L[ℝ] W} {a : A}
    (h0 : ContinuousOn (fun z => f0 z a) U) (h1 : ContinuousOn (fun z => f1 z a) U)
    (h2 : ContinuousOn (fun z => f2 z a) U) :
    ContinuousOn (fun z => piLpCLM ![f0 z, f1 z, f2 z] a) U := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  fin_cases j
  exacts [h0, h1, h2]
end

theorem continuousOn_derivAlongReal_and_derivAlongImag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (derivAlongReal f) U ∧ ContinuousOn (derivAlongImag f) U :=
  ⟨(hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply continuousOn_const,
    (hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply continuousOn_const⟩

theorem continuousOn_zerothOrderPart_apply {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {c : ℂ → FieldSpace}
    (hc : ContinuousOn c U) (w : FieldSpace) : ContinuousOn (fun z => zerothOrderPart t m z (c z) w) U := by
  have hU := hm.isOpen
  have hσ := hm.contDiffOn_logConformalFactor.continuousOn
  have hPl : ContDiffOn ℝ ∞ (logFirstFiberWarp m) U := hm.contDiffOn_firstFiberWarp.log fun z hz => (hm.fiberWarps_pos z hz).1.ne'
  have hQl : ContDiffOn ℝ ∞ (logSecondFiberWarp m) U := hm.contDiffOn_secondFiberWarp.log fun z hz => (hm.fiberWarps_pos z hz).2.ne'
  have hLl : ContDiffOn ℝ ∞ (logConformalWarpProduct m) U := hm.contDiffOn_logConformalFactor.add ((hm.contDiffOn_firstFiberWarp.mul hm.contDiffOn_secondFiberWarp).log fun z hz =>
    (mul_pos (hm.fiberWarps_pos z hz).1 (hm.fiberWarps_pos z hz).2).ne')
  have hE : ContDiffOn ℝ ∞ (fun x => Real.exp (m.logConformalFactor x)) U := hm.contDiffOn_logConformalFactor.exp
  obtain ⟨a1, a2⟩ := continuousOn_derivAlongReal_and_derivAlongImag hU hPl
  obtain ⟨a3, a4⟩ := continuousOn_derivAlongReal_and_derivAlongImag hU hQl
  obtain ⟨a5, a6⟩ := continuousOn_derivAlongReal_and_derivAlongImag hU hLl
  obtain ⟨a7, a8⟩ := continuousOn_derivAlongReal_and_derivAlongImag hU hE
  have hc0 : ∀ i, ContinuousOn (fun z => (c z).fst i) U := fun i => (connectionProj i).continuous.comp_continuousOn hc
  have hcS : ContinuousOn (fun z => (c z).snd) U := spinorProj.continuous.comp_continuousOn hc
  have h0 := hc0 0
  have h1 := hc0 1
  have h2 := hc0 2
  have h3 := hc0 3
  unfold zerothOrderPart
  refine continuousOn_orthogonalSumProd_apply (continuousOn_piLpCLM_fin_three_apply ?_ ?_ ?_) ?_
  all_goals simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    connectionProj_apply, spinorProj_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.flip_apply]
  all_goals fun_prop

end LinearizationAdjoint
end MonopoleEquations
