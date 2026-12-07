import MonopoleEquations.ProductDecompositionDegree.BifundamentalDoubletBlockProjections
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalDoubletRepresentation

theorem inrL_infinitesimalAction_secondDoublet (ξ : InfinitesimalGaugeAlgebra 2 3) (w : QuaternionInnerProductSpace (Fin 2)) : inrL (jointSecondDoubletRep.infinitesimalAction ξ w) = bifundamentalTwoDoubletRep.infinitesimalAction ξ (inrL w) := by
  rw [infinitesimalAction_map_of_intertwines bifundamentalTwoDoubletRep_isQuaternionicUnitary jointSecondDoubletRep_isQuaternionicUnitary isSubrepresentation_jointSecondDoubletRep.groupAction_incl, infinitesimalGaugeAlgebra_restrict_id]
theorem inrL_groupAction_secondDoublet (g : GaugeAmbientAlgebra 2 3) (w : QuaternionInnerProductSpace (Fin 2)) : inrL (jointSecondDoubletRep.groupAction g w) = bifundamentalTwoDoubletRep.groupAction g (inrL w) := by
  rw [isSubrepresentation_jointSecondDoubletRep.groupAction_incl]; rfl
theorem twoScalarBlockProjections_two_inrL (w : QuaternionInnerProductSpace (Fin 2)) : twoScalarBlockProjections 2 (inrL w : BifundamentalTwoDoubletSpace) = inrL w := by
  ext1 i; rcases i with (i | i) | i <;> simp

theorem secondDoublet_infinitesimalAction_mul_self_eq_neg_one [Fact RepsHaveUnitChargeBlocks] : jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) * jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) = -1 := by
  ext1 w
  apply inrL_injective
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply,
    map_neg]
  rw [inrL_infinitesimalAction_secondDoublet, inrL_infinitesimalAction_secondDoublet, ← ContinuousLinearMap.mul_apply, bifundamentalTwoDoubletRep_isUnitChargeBlock_two.basisVector_mul_self_eq_neg_proj, ContinuousLinearMap.neg_apply,
    twoScalarBlockProjections_two_inrL]

theorem secondDoublet_groupAction_commute_infinitesimalAction [Fact RepsHaveUnitChargeBlocks] (g : GaugeAmbientAlgebra 2 3) :
    jointSecondDoubletRep.groupAction g * jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) = jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) * jointSecondDoubletRep.groupAction g := by
  ext1 w
  apply inrL_injective
  simp only [ContinuousLinearMap.mul_apply]
  rw [inrL_groupAction_secondDoublet, inrL_infinitesimalAction_secondDoublet, inrL_infinitesimalAction_secondDoublet, inrL_groupAction_secondDoublet]
  exact (congrArg (fun T : BifundamentalTwoDoubletSpace →L[ℝ] BifundamentalTwoDoubletSpace => T (inrL w)) (bifundamentalTwoDoubletRep_isUnitChargeBlock_two.basisVector_commute_groupAction g)).symm

theorem secondDoublet_groupAction_mulSingle_eq_re_add_im [Fact RepsHaveUnitChargeBlocks] (z : ℂ) :
    jointSecondDoubletRep.groupAction (1, Pi.mulSingle 2 z) = z.re • (1 : QuaternionInnerProductSpace (Fin 2) →L[ℝ] QuaternionInnerProductSpace (Fin 2)) +
      z.im • jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) := by
  ext1 w
  apply inrL_injective
  rw [inrL_groupAction_secondDoublet, bifundamentalTwoDoubletRep_isUnitChargeBlock_two.groupAction_mulSingle_eq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_add, map_smul, twoScalarBlockProjections_two_inrL, inrL_infinitesimalAction_secondDoublet]
  abel

theorem norm_fst_apply_eq_one_of_mem_unitary {r s : ℕ} {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin r) :
    ‖g.1 a‖ = 1 := by
  have h := congrFun (congrArg Prod.fst (Unitary.star_mul_self_of_mem hg)) a
  have h' : star (g.1 a) * g.1 a = 1 := h
  have hn := congrArg norm h'
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (g.1 a)]

theorem secondDoublet_groupAction_exists_of_adjointAction_eq_one [Fact RepsHaveUnitChargeBlocks] [Fact ConjImMatrixKernelSign] (g : GaugeAmbientAlgebra 2 3) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 3)) (hAd : InfinitesimalGaugeAlgebra.adjointAction g = 1) :
    ∃ a b : ℝ, jointSecondDoubletRep.groupAction g = a • 1 + b • jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) := by
  have had : ∀ k l, conjImMatrix (g.1 1) k l = if k = l then 1 else 0 := fun k l => by
    have := congrArg (fun T : InfinitesimalGaugeAlgebra 2 3 →L[ℝ] InfinitesimalGaugeAlgebra 2 3 => T (InfinitesimalGaugeAlgebra.basisVector (.inl (1, l))) (.inl (1, k))) hAd
    simp only [InfinitesimalGaugeAlgebra.adjointAction_inl, ContinuousLinearMap.one_apply] at this
    simpa [InfinitesimalGaugeAlgebra.basisVector, eq_comm] using this
  rcases ((Fact.out : ConjImMatrixKernelSign) _ (norm_fst_apply_eq_one_of_mem_unitary hg 1)).2.2.1 had with h | h
  · refine ⟨(g.2 2).re, (g.2 2).im, ?_⟩
    rw [← secondDoublet_groupAction_mulSingle_eq_re_add_im]
    ext1 w; ext1 a
    simp [jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, h]
  · refine ⟨-(g.2 2).re, -(g.2 2).im, ?_⟩
    rw [neg_smul, neg_smul, ← neg_add, ← secondDoublet_groupAction_mulSingle_eq_re_add_im]
    ext1 w; ext1 a
    simp [jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, h, doubletMatrix]

def secondFactorMatrixMap : GaugeAmbientAlgebra 2 2 →ₗ[ℝ] Fin 2 → Fin 2 → ℍ where
  toFun h := fun a b => complexMulMatrix 1 a b • star (h.1 1)
  map_add' x y := by funext a b; simp [smul_add]
  map_smul' c x := by
    funext a b
    show complexMulMatrix 1 a b • star (c • x.1 1) = c • (complexMulMatrix 1 a b • star (x.1 1))
    rw [show star (c • x.1 1) = c • star (x.1 1) from MatrixRepresentationCriterion.starLinearMap.map_smul c (x.1 1), smul_comm]

def secondFactorAction : GaugeAmbientAlgebra 2 2 →L[ℝ] QuaternionInnerProductSpace (Fin 2) →L[ℝ] QuaternionInnerProductSpace (Fin 2) :=
  LinearMap.toContinuousLinearMap (MatrixRepresentationCriterion.rightMatrixActionLinear.comp secondFactorMatrixMap)

theorem secondDoublet_groupAction_eq_secondFactorAction (g : GaugeAmbientAlgebra 2 3) (hg : g.2 2 = 1) : jointSecondDoubletRep.groupAction g = secondFactorAction (GaugeAmbientAlgebra.restrict ![0, 1] g) := by
  show QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (g.1 1) (g.2 2)) = QuaternionInnerProductSpace.rightMatrixAction _
  rw [hg]; rfl

theorem rightMatrixAction_eq_neg_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℍ)
    (h : ∀ i j, M i j = if i = j then -1 else 0) : QuaternionInnerProductSpace.rightMatrixAction M = -1 := by
  ext1 v; ext1 i
  simp [QuaternionInnerProductSpace.rightMatrixAction_apply, h]

theorem conjImMatrix_neg_one (k l : Fin 3) : conjImMatrix (-1) k l = if k = l then 1 else 0 := by
  rw [← conjImMatrix_one]; simp [conjImMatrix]

theorem bifundamentalMatrix_neg_one (i j : BifundamentalIndex) : bifundamentalMatrix (-1) (-1) 1 i j = if i = j then -1 else 0 := by
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  simp only [bifundamentalMatrix, complexMulMatrix_one, conjImMatrix_neg_one, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

theorem doubletMatrix_neg_one (a b : Fin 2) : doubletMatrix (-1) 1 a b = if a = b then -1 else 0 := by
  simp only [doubletMatrix, complexMulMatrix_one]; split_ifs <;> simp

def chargeVector : SpinGaugeMonoid 2 3 := (-1, -1, (![-1, -1], 1))

theorem chargeVector_mem_unitary_and_central : chargeVector ∈ unitary (SpinGaugeMonoid 2 3) ∧ (∀ k, chargeVector * k = k * chargeVector) ∧ leftRightMulCLM chargeVector.1 chargeVector.2.1 = 1 := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [Unitary.mem_iff]
    constructor <;>
      exact Prod.ext (by simp [chargeVector]) (Prod.ext (by simp [chargeVector])
        (Prod.ext (funext fun i => by fin_cases i <;> simp [chargeVector]) (by simp [chargeVector])))
  · exact Prod.ext (by simp [chargeVector]) (Prod.ext (by simp [chargeVector])
      (Prod.ext (funext fun i => by fin_cases i <;> simp [chargeVector]) (by simp [chargeVector])))
  · ext1 x; ext1 m
    fin_cases m <;> simp [chargeVector, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four]

theorem bifundamentalTwoDoubletRep_groupAction_chargeVector : bifundamentalTwoDoubletRep.groupAction chargeVector.2.2 = -1 := by
  refine rightMatrixAction_eq_neg_one _ ?_
  rintro ((i | i) | i) ((j | j) | j) <;> simp [chargeVector, blockDiagonal, bifundamentalMatrix_neg_one, doubletMatrix_neg_one]

theorem secondDoublet_groupAction_chargeVector : jointSecondDoubletRep.groupAction chargeVector.2.2 = -1 := by
  refine rightMatrixAction_eq_neg_one _ ?_
  intro i j; simpa [chargeVector] using doubletMatrix_neg_one i j

theorem bifundamentalTwoDoubletRep_isIneffectiveCentral_neg_one : bifundamentalTwoDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1], 1)) := by
  refine ⟨chargeVector_mem_unitary_and_central.1, chargeVector_mem_unitary_and_central.2.1, chargeVector_mem_unitary_and_central.2.2, ?_, ?_⟩ <;>
  · show bifundamentalTwoDoubletRep.quaternionMul (-1) * bifundamentalTwoDoubletRep.groupAction chargeVector.2.2 = 1
    rw [bifundamentalTwoDoubletRep_groupAction_chargeVector]; ext1 v; ext1 i; simp [bifundamentalTwoDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]

theorem secondDoublet_isIneffectiveCentral_neg_one : jointSecondDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1], 1)) := by
  refine ⟨chargeVector_mem_unitary_and_central.1, chargeVector_mem_unitary_and_central.2.1, chargeVector_mem_unitary_and_central.2.2, ?_, ?_⟩ <;>
  · show jointSecondDoubletRep.quaternionMul (-1) * jointSecondDoubletRep.groupAction chargeVector.2.2 = 1
    rw [secondDoublet_groupAction_chargeVector]; ext1 v; ext1 i; simp [jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]

theorem gaugeAmbientAlgebra_restrict_mem_unitary {r s s' : ℕ} (σ : Fin s' → Fin s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    GaugeAmbientAlgebra.restrict σ g ∈ unitary (GaugeAmbientAlgebra r s') := by
  rw [Unitary.mem_iff] at hg ⊢
  have a1 := congrArg Prod.fst hg.1
  have a2 := congrArg Prod.snd hg.1
  have b1 := congrArg Prod.fst hg.2
  have b2 := congrArg Prod.snd hg.2
  refine ⟨Prod.ext ?_ (funext fun b => ?_), Prod.ext ?_ (funext fun b => ?_)⟩
  · exact a1
  · exact congrFun a2 (σ b)
  · exact b1
  · exact congrFun b2 (σ b)

theorem finite_setOf_groupAction_eq_one [Fact ExamplesSatisfyAlgebraicHypotheses] : {g ∈ unitary (GaugeAmbientAlgebra 2 3) | bifundamentalTwoDoubletRep.groupAction g = 1}.Finite := by
  obtain ⟨-, -, -, -, -, -, S1, S2, -⟩ := (Fact.out : ExamplesSatisfyAlgebraicHypotheses)
  refine ((S1.prod S2).image fun p : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2 =>
    ((p.1.1, ![p.1.2 0, p.1.2 1, p.2.2 1]) : GaugeAmbientAlgebra 2 3)).subset ?_
  rintro g ⟨hg, ha⟩
  refine ⟨(GaugeAmbientAlgebra.restrict ![0, 1] g, GaugeAmbientAlgebra.restrict ![0, 2] g),
    ⟨⟨gaugeAmbientAlgebra_restrict_mem_unitary _ hg, isDirectSumDecomposition_bifundamentalDoubletFirstRep.groupAction_restrict_left_eq_one ha⟩, ⟨gaugeAmbientAlgebra_restrict_mem_unitary _ hg, isDirectSumDecomposition_bifundamentalDoubletSecondRep.groupAction_restrict_left_eq_one ha⟩⟩, ?_⟩
  exact Prod.ext rfl (funext fun c => by fin_cases c <;> rfl)

end BifundamentalDoubletRepresentation
end MonopoleEquations
