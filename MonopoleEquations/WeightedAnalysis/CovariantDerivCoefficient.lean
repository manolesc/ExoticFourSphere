import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumProd_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (x : OrthogonalSum W W') : orthogonalSumFst W W' x = x.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (x : OrthogonalSum W W') : orthogonalSumSnd W W' x = x.snd := rfl
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
theorem orthogonalSum_inner (x y : OrthogonalSum W W') : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := WithLp.prod_inner_apply x y
end

theorem fibreTensorSpace_ext {x y : FibreTensorSpace} (h1 : ∀ i, x.fst i = y.fst i) (h2 : x.snd = y.snd) : x = y :=
  orthogonalSum_ext (PiLp.ext h1) h2
@[simp] theorem toLp_prod_fst (a : CotangentTensor ModelFibreAlgebra) (b : MatterSpace) : (WithLp.toLp 2 (a, b) : FibreTensorSpace).fst = a := rfl
@[simp] theorem toLp_prod_snd (a : CotangentTensor ModelFibreAlgebra) (b : MatterSpace) : (WithLp.toLp 2 (a, b) : FibreTensorSpace).snd = b := rfl
@[simp] theorem cotangentTensor_toLp_apply (f : Fin 4 → ModelFibreAlgebra) (i : Fin 4) : (WithLp.toLp 2 f : CotangentTensor ModelFibreAlgebra) i = f i := rfl
@[simp] theorem fibreTensorSpace_add_fst (x y : FibreTensorSpace) (i : Fin 4) : (x + y).fst i = x.fst i + y.fst i := rfl
@[simp] theorem fibreTensorSpace_add_snd (x y : FibreTensorSpace) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fibreTensorSpace_smul_fst (c : ℝ) (x : FibreTensorSpace) (i : Fin 4) : (c • x).fst i = c • x.fst i := rfl
@[simp] theorem fibreTensorSpace_smul_snd (c : ℝ) (x : FibreTensorSpace) : (c • x).snd = c • x.snd := rfl
@[simp] theorem fibreTensorSpace_neg_fst (x : FibreTensorSpace) (i : Fin 4) : (-x).fst i = -x.fst i := rfl
@[simp] theorem fibreTensorSpace_neg_snd (x : FibreTensorSpace) : (-x).snd = -x.snd := rfl
@[simp] theorem fibreTensorSpace_zero_fst (i : Fin 4) : (0 : FibreTensorSpace).fst i = 0 := rfl
@[simp] theorem fibreTensorSpace_zero_snd : (0 : FibreTensorSpace).snd = 0 := rfl

def slotInclusion (i : Fin 4) : ModelFibreAlgebra →L[ℝ] FibreTensorSpace := orthogonalSumProd (piLpCLM fun j => if j = i then (1 : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) else 0) 0
def spinorInclusion : MatterSpace →L[ℝ] FibreTensorSpace := orthogonalSumProd 0 1
@[simp] theorem slotInclusion_fst (i j : Fin 4) (w : ModelFibreAlgebra) : (slotInclusion i w).fst j = if j = i then w else 0 := by
  by_cases h : j = i <;> simp [slotInclusion, h]
@[simp] theorem slotInclusion_snd (i : Fin 4) (w : ModelFibreAlgebra) : (slotInclusion i w).snd = 0 := rfl
@[simp] theorem spinorInclusion_fst (v : MatterSpace) (j : Fin 4) : (spinorInclusion v).fst j = 0 := rfl
@[simp] theorem spinorInclusion_snd (v : MatterSpace) : (spinorInclusion v).snd = v := rfl
def evenSlot : Fin 2 → Fin 4 := ![0, 2]
def pairedSlotInclusion (i : Fin 2) : ModelFibreAlgebra →L[ℝ] FibreTensorSpace := slotInclusion (evenSlot i)
def pairedSlotProjection (i : Fin 2) : FibreTensorSpace →L[ℝ] ModelFibreAlgebra := piLpProj ModelFibreAlgebra (evenSlot i) ∘L orthogonalSumFst _ _
@[simp] theorem pairedSlotProjection_apply (i : Fin 2) (τ : FibreTensorSpace) : pairedSlotProjection i τ = τ.fst (evenSlot i) := rfl
def positivePartEval (v : MatterSpace) : ModelFibreAlgebra →L[ℝ] MatterSpace := clmOfFun fun w : ModelFibreAlgebra => w.positivePart v
def commutatorRep (ξ : GaugeAlgebra) : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ)
def covariantDerivCoeff (D : CouplingPath) (s : ℝ) (z : ℂ) : ModelFibreAlgebra →L[ℝ] FibreTensorSpace :=
  (lengthScale z * partialLogDeriv connectionWeight z 0) • slotInclusion 0 + slotInclusion 0 ∘L commutatorRep (lengthScale z • D.basePotential s z 0) +
  lengthScale z ^ D.coneExponentAt s • (slotInclusion 1 ∘L commutatorRep (firstFiberPotential (D.referenceConfigurationAt s) z)) +
  (lengthScale z * partialLogDeriv connectionWeight z 1) • slotInclusion 2 + slotInclusion 2 ∘L commutatorRep (lengthScale z • D.basePotential s z 1) +
  lengthScale z ^ D.coneExponentAt s • (slotInclusion 3 ∘L commutatorRep (secondFiberPotential (D.referenceConfigurationAt s) z)) +
  lengthScale z ^ D.coneExponentAt s • (spinorInclusion ∘L positivePartEval (D.referenceConfigurationAt s z).snd)

theorem covariantDerivCoeff_fst (D : CouplingPath) (s : ℝ) (z : ℂ) (w : ModelFibreAlgebra) (i : Fin 4) : (covariantDerivCoeff D s z w).fst i =
    ![(lengthScale z * partialLogDeriv connectionWeight z 0) • w + commutatorRep (lengthScale z • D.basePotential s z 0) w, lengthScale z ^ D.coneExponentAt s • commutatorRep (firstFiberPotential (D.referenceConfigurationAt s) z) w,
      (lengthScale z * partialLogDeriv connectionWeight z 1) • w + commutatorRep (lengthScale z • D.basePotential s z 1) w, lengthScale z ^ D.coneExponentAt s • commutatorRep (secondFiberPotential (D.referenceConfigurationAt s) z) w] i := by
  fin_cases i <;> simp [covariantDerivCoeff]
theorem covariantDerivCoeff_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (w : ModelFibreAlgebra) :
    (covariantDerivCoeff D s z w).snd = lengthScale z ^ D.coneExponentAt s • positivePartEval (D.referenceConfigurationAt s z).snd w := by
  simp [covariantDerivCoeff]
end MonopoleEquations.CovariantDerivCoefficient

namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
theorem fieldNegationSymmetry_eq_mkField [Fact FieldComponentProperties] (u : FieldSpace) : fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact h u
theorem fibreCommutator_eq_mul_sub_mul [Fact FieldComponentProperties] (k w : ModelFibreAlgebra) : fibreCommutator k w = k.mul w - w.mul k := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h k w).2
theorem exists_clm_eq_fibreCommutator [Fact FieldComponentProperties] : ∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ k, L k = fibreCommutator k := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact h
theorem fibreNegationSymmetry_mul [Fact FieldComponentProperties] (w w' : ModelFibreAlgebra) : fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact (h w w').1
theorem fibreNegationSymmetry_infinitesimalToFibreAlgebra [Fact FieldComponentProperties] (ξ : GaugeAlgebra) : fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact h ξ
theorem positivePart_fibreNegationSymmetry_apply [Fact FieldComponentProperties] (w : ModelFibreAlgebra) (v : MatterSpace) : (fibreNegationSymmetry w).positivePart (bifundamentalDoubletFirstRep.positiveAction negationLift v) = bifundamentalDoubletFirstRep.positiveAction negationLift (w.positivePart v) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties)
  exact (h w).2.2.2.2.2 v
theorem fibreTensorNegationSymmetry_components [Fact FieldComponentProperties] (τ : FibreTensorSpace) : (fibreTensorNegationSymmetry τ).snd = bifundamentalDoubletFirstRep.positiveAction negationLift τ.snd ∧
    ∀ i, (fibreTensorNegationSymmetry τ).fst i = (![-1, 1, -1, 1] i : ℝ) • fibreNegationSymmetry (τ.fst i) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FieldComponentProperties); exact h τ
theorem exists_clm_eq_infinitesimalToFibreAlgebra [Fact FibreAlgebraOperationsContinuousLinear] : ∃ L : GaugeAlgebra →L[ℝ] ModelFibreAlgebra, ∀ ξ, L ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary); exact h
theorem exists_clm_eq_positivePart [Fact FibreAlgebraOperationsContinuousLinear] : ∃ L : ModelFibreAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace, ∀ w, L w = w.positivePart := by
  obtain ⟨-,-,-,-,-, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary); exact h
theorem fibreAlgebra_mk_components [Fact FibreAlgebraOperationsContinuousLinear] (g : GaugeAmbientAlgebra 2 2) (a : GaugeAlgebra →L[ℝ] GaugeAlgebra) (p m : MatterSpace →L[ℝ] MatterSpace) :
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary); exact h g a p m
theorem fibreAlgebra_mk_eta [Fact FibreAlgebraOperationsContinuousLinear] (w : ModelFibreAlgebra) : FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary); exact h w

theorem exists_clm_eq_commutatorRep [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] : ∃ Φ : GaugeAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ ξ, Φ ξ = commutatorRep ξ := by
  obtain ⟨L, hL⟩ := exists_clm_eq_fibreCommutator
  obtain ⟨J, hJ⟩ := exists_clm_eq_infinitesimalToFibreAlgebra
  exact ⟨L ∘L J, fun ξ => by simp [commutatorRep, hL, hJ]⟩
theorem commutatorRep_smul [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] (c : ℝ) (ξ : GaugeAlgebra) : commutatorRep (c • ξ) = c • commutatorRep ξ := by
  obtain ⟨Φ, hΦ⟩ := exists_clm_eq_commutatorRep; simp only [← hΦ, map_smul]
theorem commutatorRep_neg [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] (ξ : GaugeAlgebra) : commutatorRep (-ξ) = -commutatorRep ξ := by
  obtain ⟨Φ, hΦ⟩ := exists_clm_eq_commutatorRep; simp only [← hΦ, map_neg]
theorem commutatorRep_zero [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] : commutatorRep 0 = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_clm_eq_commutatorRep; simp only [← hΦ, map_zero]
theorem fibreNegationSymmetry_commutatorRep [Fact FieldComponentProperties] (ξ : GaugeAlgebra) (w : ModelFibreAlgebra) : fibreNegationSymmetry (commutatorRep ξ w) = commutatorRep (gaugeNegationSymmetry ξ) (fibreNegationSymmetry w) := by
  simp only [commutatorRep, fibreCommutator_eq_mul_sub_mul, map_sub, fibreNegationSymmetry_mul, fibreNegationSymmetry_infinitesimalToFibreAlgebra]
theorem positivePartEval_apply [Fact FibreAlgebraOperationsContinuousLinear] (v : MatterSpace) (w : ModelFibreAlgebra) : positivePartEval v w = w.positivePart v := by
  obtain ⟨L, hL⟩ := exists_clm_eq_positivePart
  exact clmOfFun_apply ⟨L.flip v, fun x => by simp [hL]⟩ w
theorem positivePart_add [Fact FibreAlgebraOperationsContinuousLinear] (w w' : ModelFibreAlgebra) : (w + w').positivePart = w.positivePart + w'.positivePart := by
  obtain ⟨L, hL⟩ := exists_clm_eq_positivePart; simp only [← hL, map_add]
theorem positivePart_smul [Fact FibreAlgebraOperationsContinuousLinear] (c : ℝ) (w : ModelFibreAlgebra) : (c • w).positivePart = c • w.positivePart := by
  obtain ⟨L, hL⟩ := exists_clm_eq_positivePart; simp only [← hL, map_smul]
theorem positivePart_zero [Fact FibreAlgebraOperationsContinuousLinear] : (0 : ModelFibreAlgebra).positivePart = 0 := by
  obtain ⟨L, hL⟩ := exists_clm_eq_positivePart; simp only [← hL, map_zero]
theorem positivePart_fibreOne [Fact FibreAlgebraOperationsContinuousLinear] : fibreOne.positivePart = 1 := (fibreAlgebra_mk_components _ _ _ _).2.2.1
theorem fibreCommutator_fibreOne [Fact FieldComponentProperties] [Fact FibreAlgebraOperationsContinuousLinear] (k : ModelFibreAlgebra) : fibreCommutator k fibreOne = 0 := by
  rw [fibreCommutator_eq_mul_sub_mul]
  have h1 : k.mul fibreOne = k := by
    simp only [FibreAlgebra.mul, fibreOne, (fibreAlgebra_mk_components _ _ _ _).1, (fibreAlgebra_mk_components _ _ _ _).2.1, (fibreAlgebra_mk_components _ _ _ _).2.2.1, (fibreAlgebra_mk_components _ _ _ _).2.2.2,
      mul_one, fibreAlgebra_mk_eta]
  have h2 : fibreOne.mul k = k := by
    simp only [FibreAlgebra.mul, fibreOne, (fibreAlgebra_mk_components _ _ _ _).1, (fibreAlgebra_mk_components _ _ _ _).2.1, (fibreAlgebra_mk_components _ _ _ _).2.2.1, (fibreAlgebra_mk_components _ _ _ _).2.2.2,
      one_mul, fibreAlgebra_mk_eta]
  rw [h1, h2, sub_self]
end

theorem pairedSlotProjection_pairedSlotInclusion (i j : Fin 2) (w : ModelFibreAlgebra) : pairedSlotProjection i (pairedSlotInclusion j w) = if i = j then w else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pairedSlotInclusion, evenSlot]
theorem pairedSlotProjection_comp_pairedSlotInclusion (i j : Fin 2) : pairedSlotProjection i ∘L pairedSlotInclusion j = if i = j then 1 else 0 := by
  ext1 w; rw [ContinuousLinearMap.comp_apply, pairedSlotProjection_pairedSlotInclusion]; by_cases h : i = j <;> simp [h]
theorem isAdjointPair_pairedSlotInclusion (i : Fin 2) : IsAdjointPair (pairedSlotInclusion i) (pairedSlotProjection i) := by
  intro v τ
  rw [orthogonalSum_inner, PiLp.inner_apply]
  fin_cases i <;> simp [pairedSlotInclusion, evenSlot, Fin.sum_univ_four]
theorem pairedSlotInclusion_comp_fibreNegationSymmetry [Fact FieldComponentProperties] (i : Fin 2) : pairedSlotInclusion i ∘L fibreNegationSymmetry = -fibreTensorNegationSymmetry ∘L pairedSlotInclusion i := by
  ext1 w
  refine fibreTensorSpace_ext (fun j => ?_) ?_
  · have := (fibreTensorNegationSymmetry_components (pairedSlotInclusion i w)).2 j
    simp only [ContinuousLinearMap.comp_apply, neg_apply, fibreTensorSpace_neg_fst, this]
    fin_cases i <;> fin_cases j <;> simp [pairedSlotInclusion, evenSlot]
  · simp only [ContinuousLinearMap.comp_apply, neg_apply, fibreTensorSpace_neg_snd, (fibreTensorNegationSymmetry_components _).1]
    simp [pairedSlotInclusion]
end MonopoleEquations.CovariantDerivCoefficient
