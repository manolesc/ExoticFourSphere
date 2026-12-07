import MonopoleEquations.BundlePairOrientation.QuaternionicComponentEquiv
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace QuaternionicVectorRealSplitting

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  ext1 v; ext j
  simp [leftRightMulCLM, leftRightMulMatrix_one]

theorem comp_inverse_eq_inverse_comp_of_comp_eq {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V ≃L[ℝ] W) (f : V →L[ℝ] V) (g : W →L[ℝ] W)
    (h : (e : V →L[ℝ] W) ∘L f = g ∘L (e : V →L[ℝ] W)) :
    f ∘L (e : V →L[ℝ] W).inverse = (e : V →L[ℝ] W).inverse ∘L g := by
  rw [ContinuousLinearMap.inverse_equiv]
  ext1 y
  apply e.injective
  have := congrArg (fun T : V →L[ℝ] W => T (e.symm y)) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this ⊢
  exact this

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem realImagEquiv_comp_realMatrixAction (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (realImagEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) ∘L QuaternionInnerProductSpace.realMatrixAction L = scalarSelfDualMap L ∘L (realImagEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) :=
  realImagComponents_comp_of_eq_conj 1 (by simp) (QuaternionInnerProductSpace.realMatrixAction L) L fun v i => by simp

theorem negStarCotangentEquiv_comp_realMatrixAction (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    (negStarCotangentEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) ∘L QuaternionInnerProductSpace.realMatrixAction L = oneFormMap L ∘L (negStarCotangentEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) := by
  have h := negStarComponents_comp_of_eq_mul_mul_star (ι := ι) 1 1 (QuaternionInnerProductSpace.realMatrixAction L) L fun v i => by simp
  rw [star_one, leftRightMulCLM_one_one] at h
  exact h

end QuaternionicVectorRealSplitting

open QuaternionicVectorRealSplitting in
theorem spinorOperator_eq_codiffSelfDualAdjoint [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact CodiffSelfDualFunctorial] [Fact IndexSignIsoInvariant] : SpinorOperatorEqCodiffSelfDualAdjoint := by
  intro X _ _ _ _ _ _ _ 𝒜 r s ι _ _ P B M N hP hq hN hact
  have hV := (Fact.out : BundlePairAxioms) X 𝒜 r s (QuaternionInnerProductSpace ι) P B M hP
  have hcD : B.spinorPair.IsAnticommutingSymbol M.frameGeometry := hV.1
  have hadj : (B.codiffSelfDualPair N).adjoint.IsAnticommutingSymbol M.frameGeometry := (hV.2.2.1 (EuclideanSpace ℝ ι) N hN).2
  have hI : B.spinorPair.IsIso (B.codiffSelfDualPair N).adjoint (fun _ _ => (realImagEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _))
      (fun _ _ => (negStarCotangentEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _)) := by
    refine ⟨⟨fun _ => contDiffOn_const, fun a b x hx => ?_⟩,
      ⟨fun _ => contDiffOn_const, fun a b x hx => ?_⟩, fun _ _ _ => ⟨⟨realImagEquiv ι, rfl⟩, ⟨negStarCotangentEquiv ι, rfl⟩⟩,
      fun _ _ _ i => ?_⟩
    · have hk := congrArg Prod.fst (Unitary.mul_star_self_of_mem (B.liftedTransition_mem_unitary a b x hx))
      simp only [Prod.fst_mul, Prod.fst_star, Prod.fst_one] at hk
      show realImagComponents ι ∘L P.positiveAction (B.liftedTransition a b x) =
        orthogonalSumProd (N a b x ∘L orthogonalSumFst _ _) (selfDualTensorMap (B.liftedTransition a b x).1 (N a b x) ∘L orthogonalSumSnd _ _) ∘L realImagComponents ι
      refine realImagComponents_comp_of_eq_conj _ hk _ _ fun v i => ?_
      show (P.quaternionMul (B.liftedTransition a b x).1 * P.groupAction (B.liftedTransition a b x).2.2) v i = _
      rw [hq]
      show (B.liftedTransition a b x).1 * P.groupAction (B.liftedTransition a b x).2.2 v i = _
      rw [hact a b x hx v i, mul_assoc]
    · show negStarComponents ι ∘L P.negativeAction (B.liftedTransition a b x) =
        pullbackTensorMap (leftRightMulCLM (star (B.liftedTransition a b x).1) (star (B.liftedTransition a b x).2.1)) (N a b x) ∘L negStarComponents ι
      refine negStarComponents_comp_of_eq_mul_mul_star _ _ _ _ fun v i => ?_
      show (P.quaternionMul (B.liftedTransition a b x).2.1 * P.groupAction (B.liftedTransition a b x).2.2) v i = _
      rw [hq]
      show (B.liftedTransition a b x).2.1 * P.groupAction (B.liftedTransition a b x).2.2 v i = _
      rw [hact a b x hx v i, mul_assoc]
    · show negStarComponents ι ∘L P.quaternionMul (star (quaternionBasis i)) = codiffSelfDualSymbolAdjoint _ i ∘L realImagComponents ι
      rw [hq]
      exact negStarComponents_comp_leftMul_star i
  have hCI := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry (QuaternionInnerProductSpace ι) (QuaternionInnerProductSpace ι) B.spinorPair hcD _ _ (B.codiffSelfDualPair N).adjoint hadj _ _ hI
  have hD := ((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s (QuaternionInnerProductSpace ι) P B M hP 0 (EuclideanSpace ℝ ι) N hN).1
  refine ⟨by rw [← hCI.1, hD], fun k L hL => ?_⟩
  have hCI2 := (Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair N).adjoint hadj (QuaternionInnerProductSpace ι) (QuaternionInnerProductSpace ι) B.spinorPair hcD _ _ hCI.2.1
  have hLadj := (((Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s (QuaternionInnerProductSpace ι) P B M hP (EuclideanSpace ℝ ι)
    (EuclideanSpace ℝ ι) N N hN hN).1 L hL).2
  exact hCI2.2.2 _ _ (fun a x => QuaternionInnerProductSpace.realMatrixAction (L a x)) (fun a x => QuaternionInnerProductSpace.realMatrixAction (L a x)) k hLadj
    fun a x _ => ⟨comp_inverse_eq_inverse_comp_of_comp_eq _ _ _ (realImagEquiv_comp_realMatrixAction (L a x)), comp_inverse_eq_inverse_comp_of_comp_eq _ _ _ (negStarCotangentEquiv_comp_realMatrixAction (L a x))⟩

instance instFactSpinorOperatorEqCodiffSelfDualAdjoint
    [Fact BundlePairAxioms] [Fact CodiffSelfDualSignProperties] [Fact CodiffSelfDualFunctorial] [Fact IndexSignIsoInvariant] : Fact SpinorOperatorEqCodiffSelfDualAdjoint :=
  ⟨spinorOperator_eq_codiffSelfDualAdjoint⟩

end MonopoleEquations
