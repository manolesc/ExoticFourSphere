import MonopoleEquations.WeightedAnalysis.IntertwiningOperatorParts
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace NormalizingMapIntertwining
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

section
variable [Fact WeightProperties]
theorem weightedPairingRatio_bounded_even_pos (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) :
    (∀ s, IsScaledDerivBounded (-2) (D.weightedPairingRatio s) ∧ IsScaledDerivBounded (-2) (D.pairingRatio s)) ∧ (∀ s z, D.weightedPairingRatio s (-z) = D.weightedPairingRatio s z ∧ D.pairingRatio s (-z) = D.pairingRatio s z) ∧
    (∀ s, ∀ z ∈ originComplement, 0 < D.weightedPairingRatio s z ∧ 0 < D.pairingRatio s z) ∧ (∀ z : ℂ, 1 / 2 ≤ ‖z‖ → doubledLengthScale z = 1) := by
  obtain ⟨-, -, -, -, -, hz, hDD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hN, hN', -, -, -, -, -, -, hT, hsym⟩ := hDD D hD
  exact ⟨hT, fun s z => ⟨(hsym s z).2.2.2.2.2.2.1, (hsym s z).2.2.2.2.2.2.2.1⟩,
    fun s z hz' => ⟨hN.pos s z hz', hN'.pos s z hz'⟩, fun z => (hz z).2.2.2.2.2.1⟩
theorem weightedPairingRatio_eq_pairingRatio_of_half_le_norm (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (h : 1 / 2 ≤ ‖z‖) : D.weightedPairingRatio s z = D.pairingRatio s z := by
  rw [ModelDeformationComplex.CouplingPath.weightedPairingRatio, (weightedPairingRatio_bounded_even_pos D hD).2.2.2 z h, Real.one_rpow, mul_one]
end

theorem cutoff_eq_one_of_norm_le_half (z : ℂ) (h : ‖z‖ ≤ 1 / 2) : WeightedPuncturedPlane.diskCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem equationPairingScale_modelCoefficient [Fact WeightProperties] (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (v : FieldSpace) :
    D.equationPairingScale s z (D.modelCoefficient s z v) = D.modelCoefficient s z (D.fieldPairingScale s z v) := by
  rcases lt_or_ge ‖z‖ (1 / 2) with h | h
  · have := DFunLike.congr_fun (intertwinesDiagonal_modelCoefficient D s z (cutoff_eq_one_of_norm_le_half z h.le) (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z)) v
    rw [equationPairingScale_eq_normalizingMap, fieldPairingScale_eq_fieldDiagonal]; simpa only [ContinuousLinearMap.comp_apply] using this
  · rw [equationPairingScale_eq_normalizingMap, fieldPairingScale_eq_fieldDiagonal, weightedPairingRatio_eq_pairingRatio_of_half_le_norm D hD s z h, normalizingMap_const, fieldDiagonal_const]
    simp

theorem equationPairingScale_symbol (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) (i : Fin 2) (v : FieldSpace) :
    D.equationPairingScale s z (symbol i v) = symbol i (D.fieldPairingScale s z v) := by
  have := DFunLike.congr_fun (normalizingMap_comp_symbol (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z) i) v
  rw [equationPairingScale_eq_normalizingMap, fieldPairingScale_eq_fieldDiagonal]; simpa only [ContinuousLinearMap.comp_apply] using this

section
variable [Fact FieldComponentProperties]
theorem negationSymmetry_comm_and_diagonal_properties :
    (deformationGaugeProj ∘L deformationNegationSymmetry = gaugeNegationSymmetry ∘L deformationGaugeProj ∧ deformationEquationProj ∘L deformationNegationSymmetry = equationNegationSymmetry ∘L deformationEquationProj ∧ deformationNegationSymmetry ∘L deformationGaugeIncl = deformationGaugeIncl ∘L gaugeNegationSymmetry ∧ deformationNegationSymmetry ∘L deformationEquationIncl = deformationEquationIncl ∘L equationNegationSymmetry) ∧
    (∀ α β γ, fieldDiagonal α β γ ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldDiagonal α β γ ∧ equationDiagonal α β γ ∘L equationNegationSymmetry = equationNegationSymmetry ∘L equationDiagonal α β γ ∧
      IsAdjointPair (fieldDiagonal α β γ) (fieldDiagonal α β γ)) ∧
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ q, L q = fieldDiagonal q.1 q.2.1 q.2.2) ∧
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] EquationSpace →L[ℝ] EquationSpace, ∀ q, L q = equationDiagonal q.1 q.2.1 q.2.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14, h15, h16, -, -, -, h20, -, -, hLX, hLY, -⟩ :=
    (Fact.out : FieldComponentProperties)
  exact ⟨⟨h13, h14, h15, h16⟩, fun α β γ => ⟨(h20 α β γ).1, (h20 α β γ).2.1, (h20 α β γ).2.2.1⟩, hLX, hLY⟩

theorem normalizingMap_comm_deformationNegationSymmetry (α β γ : ℝ) : normalizingMap α β γ ∘L deformationNegationSymmetry = deformationNegationSymmetry ∘L normalizingMap α β γ := by
  obtain ⟨⟨h13, h14, h15, h16⟩, h20, -, -⟩ := negationSymmetry_comm_and_diagonal_properties
  have e13 : ∀ w, deformationGaugeProj (deformationNegationSymmetry w) = gaugeNegationSymmetry (deformationGaugeProj w) := fun w => DFunLike.congr_fun h13 w
  have e14 : ∀ w, deformationEquationProj (deformationNegationSymmetry w) = equationNegationSymmetry (deformationEquationProj w) := fun w => DFunLike.congr_fun h14 w
  have e15 : ∀ ξ, deformationNegationSymmetry (deformationGaugeIncl ξ) = deformationGaugeIncl (gaugeNegationSymmetry ξ) := fun ξ => DFunLike.congr_fun h15 ξ
  have e16 : ∀ y, deformationNegationSymmetry (deformationEquationIncl y) = deformationEquationIncl (equationNegationSymmetry y) := fun y => DFunLike.congr_fun h16 y
  have e20 : ∀ y, equationDiagonal α β γ (equationNegationSymmetry y) = equationNegationSymmetry (equationDiagonal α β γ y) := fun y => DFunLike.congr_fun (h20 α β γ).2.1 y
  ext1 w
  simp only [normalizingMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, map_add, map_smul, e13, e14, e15, e16, e20]
end

theorem isAdjointPair_normalizingMap_self (α β γ : ℝ) : IsAdjointPair (normalizingMap α β γ) (normalizingMap α β γ) := by
  intro v w
  rw [inner_deformationTarget_eq, inner_deformationTarget_eq]
  simp only [normalizingMap_apply_fst_fst, normalizingMap_apply_fst_snd_zero, normalizingMap_apply_fst_snd_one, normalizingMap_apply_fst_snd_two, normalizingMap_apply_snd, real_inner_smul_left, real_inner_smul_right]

theorem fieldDiagonal_injective {α β γ : ℝ} (ha : α ≠ 0) (hb : β ≠ 0) (hc : γ ≠ 0) : Function.Injective (fieldDiagonal α β γ) := by
  intro u v h
  have key : ∀ w, fieldDiagonal α⁻¹ β⁻¹ γ⁻¹ (fieldDiagonal α β γ w) = w := fun w => by
    rw [fieldDiagonal_apply_fieldDiagonal, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, fieldDiagonal_const, one_smul]; rfl
  rw [← key u, ← key v, h]

theorem equationPairingScale_comp_deformationGaugeIncl (D : ModelDeformationComplex.CouplingPath) (s : ℝ) (z : ℂ) : D.equationPairingScale s z ∘L deformationGaugeIncl = D.weightedPairingRatio s z • deformationGaugeIncl := by
  rw [funext (equationPairingScale_eq_normalizingMap D s)]; exact normalizingMap_comp_deformationGaugeIncl _ _ _

section
variable [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledDerivBoundedCalculus]
theorem isScaledDerivBounded_pairingRatio_triple (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) :
    IsScaledDerivBounded (-2) (fun z => (D.weightedPairingRatio s z, D.pairingRatio s z, D.pairingRatio s z)) := by
  obtain ⟨h1, h2⟩ := (weightedPairingRatio_bounded_even_pos D hD).1 s
  have hp := ((Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ).2.2.2.2.2.2.1 (-2) _ _ h2 h2
  exact ((Fact.out : ScaledDerivBoundedCalculus) ℝ (ℝ × ℝ) ℝ).2.2.2.2.2.2.1 (-2) _ _ h1 hp
theorem isScaledDerivBounded_fieldPairingScale (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : IsScaledDerivBounded (-2) (D.fieldPairingScale s) := by
  obtain ⟨-, -, ⟨L, hL⟩, -⟩ := negationSymmetry_comm_and_diagonal_properties
  have h := ((Fact.out : ScaledDerivBoundedCalculus) (ℝ × ℝ × ℝ) (FieldSpace →L[ℝ] FieldSpace) ℝ).2.2.2.2.1 L (-2) _ (isScaledDerivBounded_pairingRatio_triple D hD s)
  have e : D.fieldPairingScale s = fun z => L (D.weightedPairingRatio s z, D.pairingRatio s z, D.pairingRatio s z) := funext fun z => by rw [hL]; rfl
  rw [e]; exact h
theorem isScaledDerivBounded_equationPairingScale (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : IsScaledDerivBounded (-2) (D.equationPairingScale s) := by
  obtain ⟨-, -, -, ⟨L, hL⟩⟩ := negationSymmetry_comm_and_diagonal_properties
  let K : ℝ × ℝ × ℝ →L[ℝ] DeformationTarget →L[ℝ] DeformationTarget :=
    (ContinuousLinearMap.compL ℝ DeformationTarget DeformationTarget DeformationTarget (deformationGaugeIncl ∘L deformationGaugeProj)).comp
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] DeformationTarget →L[ℝ] DeformationTarget).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) +
      ((ContinuousLinearMap.compL ℝ DeformationTarget EquationSpace DeformationTarget deformationEquationIncl).comp ((ContinuousLinearMap.compL ℝ DeformationTarget EquationSpace EquationSpace).flip deformationEquationProj)).comp L
  have h := ((Fact.out : ScaledDerivBoundedCalculus) (ℝ × ℝ × ℝ) (DeformationTarget →L[ℝ] DeformationTarget) ℝ).2.2.2.2.1 K (-2) _ (isScaledDerivBounded_pairingRatio_triple D hD s)
  have e : D.equationPairingScale s = fun z => K (D.weightedPairingRatio s z, D.pairingRatio s z, D.pairingRatio s z) := funext fun z => by
    ext1 w; simp [K, hL, ModelDeformationComplex.CouplingPath.equationPairingScale]
  rw [e]; exact h

theorem fderiv_fieldPairingScale_apply (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) (u : ℂ → FieldSpace)
    (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (fun x => D.fieldPairingScale s x (u x)) z v = D.fieldPairingScale s z (fderiv ℝ u z v) +
      fieldDiagonal (fderiv ℝ (D.weightedPairingRatio s) z v) (fderiv ℝ (D.pairingRatio s) z v) (fderiv ℝ (D.pairingRatio s) z v) (u z) := by
  obtain ⟨-, -, ⟨L, hL⟩, -⟩ := negationSymmetry_comm_and_diagonal_properties
  obtain ⟨h1, h2⟩ := (weightedPairingRatio_bounded_even_pos D hD).1 s
  have d1 : DifferentiableAt ℝ (D.weightedPairingRatio s) z :=
    (h1.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  have d2 : DifferentiableAt ℝ (D.pairingRatio s) z :=
    (h2.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  have e : D.fieldPairingScale s = fun z => L (D.weightedPairingRatio s z, D.pairingRatio s z, D.pairingRatio s z) := funext fun z => by rw [hL]; rfl
  have hN : HasFDerivAt (D.fieldPairingScale s)
      (L.comp ((fderiv ℝ (D.weightedPairingRatio s) z).prod ((fderiv ℝ (D.pairingRatio s) z).prod (fderiv ℝ (D.pairingRatio s) z)))) z := by
    rw [e]; exact L.hasFDerivAt.comp z (d1.hasFDerivAt.prodMk (d2.hasFDerivAt.prodMk d2.hasFDerivAt))
  have : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
  have hc := hN.clm_apply hu.hasFDerivAt
  rw [hc.fderiv]
  simp [hL]
end

section
variable [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledDerivBoundedCalculus]
theorem firstOrderOperator_fieldPairingScale_comm (D : ModelDeformationComplex.CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (hz : z ∈ originComplement) (u : ℂ → FieldSpace)
    (hu : DifferentiableAt ℝ u z) :
    firstOrderOperator symbol (D.conjugatedZerothOrderPart s) (fun x => D.fieldPairingScale s x (u x)) z = D.equationPairingScale s z (firstOrderOperator symbol (D.modelCoefficient s) u z) := by
  obtain ⟨-, -, hpos, -⟩ := weightedPairingRatio_bounded_even_pos D hD
  have hN := (hpos s z hz).1.ne'
  have hN' := (hpos s z hz).2.ne'
  have h2 : ∀ i, fieldDiagonal (partialLogDeriv (D.weightedPairingRatio s) z i) (partialLogDeriv (D.pairingRatio s) z i) (partialLogDeriv (D.pairingRatio s) z i) (D.fieldPairingScale s z (u z)) =
      fieldDiagonal (fderiv ℝ (D.weightedPairingRatio s) z (coordDirection i)) (fderiv ℝ (D.pairingRatio s) z (coordDirection i)) (fderiv ℝ (D.pairingRatio s) z (coordDirection i)) (u z) :=
    fun i => by rw [fieldPairingScale_eq_fieldDiagonal, fieldDiagonal_apply_fieldDiagonal, partialLogDeriv, partialLogDeriv, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN']
  unfold firstOrderOperator ModelDeformationComplex.CouplingPath.conjugatedZerothOrderPart
  simp only [fderiv_fieldPairingScale_apply D hD s z hz u hu, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, h2, map_add, map_smul, map_sum,
    equationPairingScale_symbol, equationPairingScale_modelCoefficient D hD, Finset.sum_add_distrib, smul_add]
  abel
end

end NormalizingMapIntertwining

open WeightedPuncturedPlane ModelDeformationComplex NormalizingMapIntertwining in
theorem weightOperatorProperties_holds [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledDerivBoundedCalculus] : WeightOperatorProperties := by
  intro D hD s
  refine ⟨isScaledDerivBounded_fieldPairingScale D hD s, isScaledDerivBounded_equationPairingScale D hD s, fun z hz => ?_⟩
  obtain ⟨-, hsym, hpos, -⟩ := weightedPairingRatio_bounded_even_pos D hD
  obtain ⟨-, h20, -, -⟩ := negationSymmetry_comm_and_diagonal_properties
  have hNz : D.weightedPairingRatio s (-z) = D.weightedPairingRatio s z := (hsym s z).1
  have hN'z : D.pairingRatio s (-z) = D.pairingRatio s z := (hsym s z).2
  refine ⟨?_, ?_, ?_, ?_, ?_, equationPairingScale_comp_deformationGaugeIncl D s z, ?_, firstOrderOperator_fieldPairingScale_comm D hD s z hz⟩
  · rw [fieldPairingScale_eq_fieldDiagonal, fieldPairingScale_eq_fieldDiagonal, hNz, hN'z]; exact (h20 _ _ _).1
  · rw [equationPairingScale_eq_normalizingMap, equationPairingScale_eq_normalizingMap, hNz, hN'z]; exact normalizingMap_comm_deformationNegationSymmetry _ _ _
  · rw [fieldPairingScale_eq_fieldDiagonal]; exact (h20 _ _ _).2.2
  · rw [equationPairingScale_eq_normalizingMap]; exact isAdjointPair_normalizingMap_self _ _ _
  · rw [fieldPairingScale_eq_fieldDiagonal]; exact fieldDiagonal_injective (hpos s z hz).1.ne' (hpos s z hz).2.ne' (hpos s z hz).2.ne'
  · intro h; rw [equationPairingScale_eq_normalizingMap, weightedPairingRatio_eq_pairingRatio_of_half_le_norm D hD s z h, normalizingMap_const]

instance instFactWeightOperatorProperties [Fact WeightProperties] [Fact FieldComponentProperties] [Fact ScaledDerivBoundedCalculus] :
    Fact WeightOperatorProperties := ⟨weightOperatorProperties_holds⟩
end MonopoleEquations
