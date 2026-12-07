import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.BlockOperator
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantComplement
import MonopoleEquations.ThickenedFiniteIndexSystems.ComplexLinearConjugateRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationSignIdProdNeg
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationActionSignComplexLinear
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

open Module

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem orientationActionSign_of_eq_smul [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom]
    [Fact SignFiniteRankEqDetSign] [Fact OrientationActionSignEqRelativeSign] (B : E →L[ℝ] F) (hB : IsFiniteIndex B) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F)
    (c : ℝ) (hc : c = 1 ∨ c = -1) (ha : ∀ x, a x = c • x) (hb : ∀ y, b y = c • y) :
    orientationActionSign B a b = if c = 1 ∨ Even (index B) then 1 else -1 := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have has : ∀ x, a.symm x = c • x := fun x => by
    rw [ContinuousLinearEquiv.symm_apply_eq, ha, smul_smul, hcc, one_smul]
  have hab : IsFiniteRankLimit (conjugate a b B - B) := by
    have e : conjugate a b B = B := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp [conjugate, has, hb, smul_smul, hcc]
    rw [e, sub_self]; exact isFiniteRankLimit_zero
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (B : E →ₗ[ℝ] F))
  have : FiniteDimensional ℝ (LinearMap.ker (B : E →ₗ[ℝ] F)) := finiteDimensional_ker_of_isFiniteIndex B hB
  have : FiniteDimensional ℝ C := finiteDimensional_compl_range_of_isFiniteIndex B hB C hC
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker (B : E →ₗ[ℝ] F))
  set m := finrank ℝ C
  set n := finrank ℝ (LinearMap.ker (B : E →ₗ[ℝ] F))
  let eC : RealCoordinateSpace m ≃L[ℝ] C := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let eN : LinearMap.ker (B : E →ₗ[ℝ] F) ≃L[ℝ] RealCoordinateSpace n := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  set T := blockOperator B (C.subtypeL ∘L (eC : RealCoordinateSpace m →L[ℝ] C)) ((eN : _ →L[ℝ] RealCoordinateSpace n) ∘L p) with hT
  have hTinv : T.IsInvertible := blockOperator_isInvertible_of_isCompl B C hC eC p hp eN
  have hTc : IsFiniteRankLimit (T - stabilization B m n) := isFiniteRankLimit_blockOperator_sub_stabilization B _ _
  rw [(((Fact.out : OrientationActionSignEqRelativeSign) E F B hB).2 a b hab).1 m n T hTinv hTc]
  rcases hc with rfl | rfl
  · have has1 : ∀ x, a.symm x = x := fun x => by rw [has, one_smul]
    have hb1 : ∀ y, b y = y := fun y => by rw [hb, one_smul]
    have e : conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T = T := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp only [conjugate, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl', has1, hb1,
        id]
    rw [e, ((Fact.out : RelativeSignCalculus) (E × RealCoordinateSpace m) (F × RealCoordinateSpace n)).1 T hTinv, if_pos (Or.inl rfl)]
  · have ha' : ∀ x, a x = -x := fun x => by rw [ha, neg_one_smul]
    have hb' : ∀ y, b y = -y := fun y => by rw [hb, neg_one_smul]
    rw [hT, conjugate_neg_blockOperator B _ _ a b ha' hb', ← hT, relativeSign_idProdNeg_comp T hTinv, index_eq_of_stabilization B hB T hTinv hTc]
    have h1 : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp only [h1, false_or, Int.even_sub, Int.even_coe_nat]
    by_cases hn : Even n <;> by_cases hm : Even m <;> simp [hn, hm]

end OrientationActionSignComplex

theorem orientationActionSignComplexAndScalar_of_facts [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom]
    [Fact SignFiniteRankEqDetSign] [Fact SignEqOneOfComplexLinear] [Fact OrientationActionSignEqRelativeSign] : OrientationActionSignComplexAndScalar := by
  intro E _ _ _ F _ _ _ B hB a b
  exact ⟨fun hab J J' hJ hJ' hBJ haJ hbJ =>
      OrientationActionSignComplex.orientationActionSign_eq_one_of_complexLinear B hB a b hab J J' hJ hJ' hBJ haJ hbJ,
    fun c hc ha hb => OrientationActionSignComplex.orientationActionSign_of_eq_smul B hB a b c hc ha hb⟩

instance instFactOrientationActionSignComplexAndScalar
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom]
    [Fact SignFiniteRankEqDetSign] [Fact SignEqOneOfComplexLinear] [Fact OrientationActionSignEqRelativeSign] : Fact OrientationActionSignComplexAndScalar := ⟨orientationActionSignComplexAndScalar_of_facts⟩

end MonopoleEquations
