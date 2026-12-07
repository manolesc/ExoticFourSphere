import MonopoleEquations.SectionSpacesAndFibreAlgebras.OperatorSymbolsAlongPath
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace OperatorCoefficientsAlongPath

theorem cotangentTensorSingle_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i k : Fin 4) (v : W) :
    (cotangentTensorSingle i : W →L[ℝ] CotangentTensor W) v k = if k = i then v else 0 := by
  simp only [cotangentTensorSingle, piLpCLM_apply]; split_ifs <;> simp

theorem inner_cotangentTensorSingle {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i j : Fin 4) (v w : W) :
    ⟪(cotangentTensorSingle i : W →L[ℝ] CotangentTensor W) v, cotangentTensorSingle j w⟫ = if i = j then ⟪v, w⟫ else 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp only [cotangentTensorSingle_apply, if_true]; split_ifs with h <;> simp
  · intro k _ hk; simp [cotangentTensorSingle_apply, hk]
  · simp

theorem inner_cotangentTensorSingle_add_swap {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i j : Fin 4) (v w : W) :
    ⟪(cotangentTensorSingle i : W →L[ℝ] CotangentTensor W) v, cotangentTensorSingle j w⟫ + ⟪(cotangentTensorSingle j : W →L[ℝ] CotangentTensor W) v, cotangentTensorSingle i w⟫ =
      if i = j then 2 * ⟪v, w⟫ else 0 := by
  rw [inner_cotangentTensorSingle, inner_cotangentTensorSingle]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]

theorem orthogonalSum_fst_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (f : Fin 4 → OrthogonalSum W W') : (∑ i, f i).fst = ∑ i, (f i).fst :=
  by
  have := map_sum (orthogonalSumFst W W') f Finset.univ; simp only [orthogonalSumFst_apply] at this; exact this

theorem orthogonalSum_snd_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (f : Fin 4 → OrthogonalSum W W') : (∑ i, f i).snd = ∑ i, (f i).snd :=
  by
  have := map_sum (orthogonalSumSnd W W') f Finset.univ; simp only [orthogonalSumSnd_apply] at this; exact this

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem fibreAlgebraCovariantDeriv_eq_firstOrderOp (Lm : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hLm : ∀ w w', Lm w w' = w.mul w')
    (Lmk : FibreAlgebraComponents r s V →L[ℝ] FibreAlgebra r s V) (hLmk : ∀ z, Lmk z = FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2)
    (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) :
    P.fibreAlgebraCovariantDeriv e A w x = firstOrderOp (covDerivSymbol e) (connectionCommutator Lm Lmk P e A) w x := by
  ext i
  simp [QuaternionicRepresentation.fibreAlgebraCovariantDeriv, firstOrderOp, covDerivSymbol, connectionCommutator, connectionFibreElement, hLm, hLmk, Frame.directionalDeriv]

theorem fibreAlgebraCovariantDeriv_eq_sum_add (Lm : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hLm : ∀ w w', Lm w w' = w.mul w')
    (Lmk : FibreAlgebraComponents r s V →L[ℝ] FibreAlgebra r s V) (hLmk : ∀ z, Lmk z = FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2)
    (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) :
    P.fibreAlgebraCovariantDeriv e A w x = ∑ i, cotangentTensorSingle i (e.directionalDeriv i w x) + connectionCommutator Lm Lmk P e A x (w x) := by
  ext k
  simp [QuaternionicRepresentation.fibreAlgebraCovariantDeriv, cotangentTensorSingle_apply, connectionCommutator, connectionFibreElement, hLm, hLmk]

theorem deformationAtZero_zero (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (u : ConfigurationFibre r s V) : P.zerothOrderDeformation c 0 u = 0 := by
  simp [QuaternionicRepresentation.zerothOrderDeformation, QuaternionicRepresentation.infinitesimalActionDual, QuaternionicRepresentation.scaledMomentMap]
  exact ⟨rfl, rfl⟩

theorem deformationOperator_fst_fst_eq_firstOrderOp (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → ConfigurationFibre r s V)
    (x : RealFourSpace) (hw : DifferentiableAt ℝ w x) :
    (P.deformationOperator c e A 0 w x).fst.fst = firstOrderOp (gaugeCodiffSymbol e) (gaugeCodiffZerothOrder e A) w x := by
  have h1 : ∀ i, fderiv ℝ (fun y => (w y).fst) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).fst :=
    fun i => by
      have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) hw i; exact this
  simp [QuaternionicRepresentation.deformationOperator, deformationAtZero_zero, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, gaugeCodiffSymbol, gaugeCodiffZerothOrder, Frame.directionalDeriv, h1, Finset.sum_add_distrib, orthogonalSum_fst_sum, orthogonalSum_snd_sum]

theorem toLp_deformationOperator_eq_firstOrderOp (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → ConfigurationFibre r s V)
    (x : RealFourSpace) (hw : DifferentiableAt ℝ w x) :
    WithLp.toLp 2 ((P.deformationOperator c e A 0 w x).fst.snd, (P.deformationOperator c e A 0 w x).snd) =
      firstOrderOp (linearizedEquationSymbol P e) (linearizedEquationZerothOrder P e A) w x := by
  have h1 : ∀ i, fderiv ℝ (fun y => (w y).fst) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).fst :=
    fun i => by
      have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) hw i; exact this
  have h2 : ∀ i, fderiv ℝ (fun y => (w y).snd) x (e.basisVector i x) = (fderiv ℝ w x (e.basisVector i x)).snd :=
    fun i => by
      have := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) hw i; exact this
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [QuaternionicRepresentation.deformationOperator, deformationAtZero_zero, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, linearizedEquationSymbol, linearizedEquationZerothOrder, Frame.directionalDeriv, h1, Finset.sum_add_distrib, orthogonalSum_fst_sum, orthogonalSum_snd_sum]
  · simp [QuaternionicRepresentation.deformationOperator, deformationAtZero_zero, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, firstOrderOp, linearizedEquationSymbol, linearizedEquationZerothOrder, Frame.directionalDeriv, h2, Finset.sum_add_distrib, orthogonalSum_fst_sum, orthogonalSum_snd_sum]

end OperatorCoefficientsAlongPath
end MonopoleEquations
