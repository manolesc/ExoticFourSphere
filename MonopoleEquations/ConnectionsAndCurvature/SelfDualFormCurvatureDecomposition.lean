import MonopoleEquations.ConnectionsAndCurvature.CodifferentialAntiSelfDualSymbolSum
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature

theorem curvatureSymmetries_curvatureTensor [Fact CurvatureTensorSymmetries] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    CurvatureSymmetries (e.curvatureTensor x) :=
  ⟨fun i j k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_antisymm_first_pair e x i j k l,
    fun i j k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_antisymm_last_pair he x hx i j k l,
    fun i j k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_pair_symm he x hx i j k l,
    fun i j k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_cyclic_sum_eq_zero he x hx i j k l⟩

theorem isSkew_curvature [Fact CurvatureIdentities] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {Γ : Connection W} {x : RealFourSpace} : IsSkew (fun i j => curvature e Γ x i j) :=
  ⟨fun i j => (Fact.out : CurvatureIdentities).curvature_swap e Γ x i j⟩

theorem imCoords_commutator_selfDualCurvatureQuaternion (e : Frame) (x : RealFourSpace) (i j : Fin 4) (a c : Fin 3) :
    imCoords (e.selfDualCurvatureQuaternion x i j * imaginaryUnits c - imaginaryUnits c * e.selfDualCurvatureQuaternion x i j) a = ∑ k, ∑ l, e.curvatureTensor x i j k l / 4 * adBasisMulStarBasisCoeff k l a c := by
  rw [← adjointActionCoord_apply]; unfold Frame.selfDualCurvatureQuaternion
  simp only [map_sum, map_smul, smul_eq_mul, adjointActionCoord_apply, imCoords_commutator_basisMulStarBasis]

theorem imCoords_commutator_antiSelfDualCurvatureQuaternion (e : Frame) (x : RealFourSpace) (i j : Fin 4) (a c : Fin 3) :
    imCoords (e.antiSelfDualCurvatureQuaternion x i j * imaginaryUnits c - imaginaryUnits c * e.antiSelfDualCurvatureQuaternion x i j) a =
      -∑ k, ∑ l, e.curvatureTensor x i j k l / 4 * adStarBasisMulBasisCoeff k l a c := by
  rw [← adjointActionCoord_apply]; unfold Frame.antiSelfDualCurvatureQuaternion
  simp only [map_neg, map_sum, map_smul, smul_eq_mul, adjointActionCoord_apply, imCoords_commutator_starBasisMulBasis]

theorem curvatureSelfDualBlock_eq (e : Frame) (x : RealFourSpace) (c f : Fin 3) :
    e.curvatureSelfDualBlock x c f = selfDualComponents (fun k l => selfDualComponents (fun i j => e.curvatureTensor x i j k l) c) f := by
  fin_cases c <;> fin_cases f <;> rfl

theorem curvatureAntiSelfDualBlock_eq (e : Frame) (x : RealFourSpace) (c f : Fin 3) :
    e.curvatureAntiSelfDualBlock x c f = antiSelfDualCoords (fun k l => antiSelfDualCoords (fun i j => e.curvatureTensor x i j k l) c) f := by
  fin_cases c <;> fin_cases f <;> rfl

theorem scalarCurvature_eq_sum_curvatureTensor (e : Frame) (x : RealFourSpace) : e.scalarCurvature x = ∑ j, ∑ i, e.curvatureTensor x i j j i := rfl

theorem curvature_selfDualTensor_antiSelfDualTensor [Fact CurvatureOfInducedConnections] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (x : RealFourSpace)
    (hx : x ∈ U) (i j : Fin 4) (w : SelfDualTensor W) (a : Fin 3) :
    curvature e (Γ.selfDualTensor e) x i j w a = curvature e Γ x i j (w a) +
      ∑ b, imCoords (e.selfDualCurvatureQuaternion x i j * imaginaryUnits b - imaginaryUnits b * e.selfDualCurvatureQuaternion x i j) a • w b ∧
    curvature e (Γ.antiSelfDualTensor e) x i j w a = curvature e Γ x i j (w a) +
      ∑ b, imCoords (e.antiSelfDualCurvatureQuaternion x i j * imaginaryUnits b - imaginaryUnits b * e.antiSelfDualCurvatureQuaternion x i j) a • w b := by
  constructor
  · have h := curvature_imaginaryTensor he hΓ he.contDiffOn_selfDualConnectionForm hx i j w a
    rw [quaternionFormCurvature_selfDualConnectionForm he hx] at h; exact h
  · have h := curvature_imaginaryTensor he hΓ he.contDiffOn_antiSelfDualConnectionForm hx i j w a
    rw [quaternionFormCurvature_antiSelfDualConnectionForm he hx] at h; exact h

theorem neg_firstOrderOperator_comp_oneForm_eq [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {a : RealFourSpace → CotangentTensor W} (he : e.IsSmoothOn U) (hΓm : Γ.IsMetricOn U) (ha : ContDiffOn ℝ ∞ a U)
    (x : RealFourSpace) (hx : x ∈ U) (k : Fin 4) :
    (-covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) (codiffSelfDualOperator e Γ a) x) k = -divCovariantDeriv e (Γ.cotangentTensor e) a x k +
      ∑ l, e.contractedCurvature x k l • a x l + ∑ c, ∑ l, quaternionCoords (quaternionBasis l * imaginaryUnits c) k • antiSelfDualCurvature e Γ x c (a x l) := by
  have hT := (Fact.out : CodiffSelfDualIdentities).selfDual_hasParallelAnticommutingSymbol e U Γ
  have hw := (Fact.out : FirstOrderOperatorIdentities).neg_firstOrderOperator_comp_eq he (hΓm.cotangentTensor he) (hΓm.orthogonalSum (hΓm.selfDualTensor he)) hT ha x hx
  have hc : ∀ i j, curvature e (Γ.cotangentTensor e) x i j (a x) = WithLp.toLp 2 (fun m => curvature e Γ x i j (a x m)) -
      WithLp.toLp 2 (fun m => ∑ l, e.curvatureTensor x i j m l • a x l) := by
    intro i j; ext m
    rw [(Fact.out : CurvatureOfInducedConnections).curvature_cotangentTensor_apply he hΓm.contDiffOn x hx i j (a x) m]
    simp
  have h1 := sum_adjoint_comp_codiffSelfDualSymbol_of_isSkew (fun i j => curvature e Γ x i j) isSkew_curvature (a x) k
  have h2 := sum_adjoint_comp_codiffSelfDualSymbol_of_curvatureSymmetries (e.curvatureTensor x) (curvatureSymmetries_curvatureTensor he hx) (a x) k
  beta_reduce at h1 h2
  show (-covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) (covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffSelfDualSymbol W) a) x) k = _
  rw [hw]
  simp only [hc, map_sub, Finset.sum_sub_distrib, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
  rw [h1, h2]
  simp only [Frame.contractedCurvature, antiSelfDualCurvature]
  module

theorem neg_firstOrderOperator_comp_selfDual_eq [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {b : RealFourSpace → OrthogonalSum W (SelfDualTensor W)} (he : e.IsSmoothOn U) (hΓm : Γ.IsMetricOn U)
    (hb : ContDiffOn ℝ ∞ b U) (x : RealFourSpace) (hx : x ∈ U) :
    (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) b) x).fst = -(divCovariantDeriv e (Γ.orthogonalSum (Γ.selfDualTensor e)) b x).fst - ∑ a, selfDualCurvature e Γ x a ((b x).snd a) ∧
    ∀ f, (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) b) x).snd f =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.selfDualTensor e)) b x).snd f + ∑ c, e.curvatureSelfDualBlock x c f • (b x).snd c +
      (e.scalarCurvature x / 2) • (b x).snd f + selfDualCurvature e Γ x f (b x).fst +
      ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • selfDualCurvature e Γ x a ((b x).snd c) := by
  have hT := (Fact.out : CodiffSelfDualIdentities).selfDual_hasParallelAnticommutingSymbol e U Γ
  have hTs := (Fact.out : FirstOrderOperatorIdentities).hasParallelAnticommutingSymbol_symm (hΓm.cotangentTensor he) (hΓm.orthogonalSum (hΓm.selfDualTensor he)) hT
  have hw := (Fact.out : FirstOrderOperatorIdentities).neg_firstOrderOperator_comp_eq he (hΓm.orthogonalSum (hΓm.selfDualTensor he)) (hΓm.cotangentTensor he) hTs hb x hx
  have hc : ∀ i j, curvature e (Γ.orthogonalSum (Γ.selfDualTensor e)) x i j (b x) =
      (WithLp.toLp 2 (curvature e Γ x i j (b x).fst,
        (WithLp.toLp 2 fun a => curvature e Γ x i j ((b x).snd a) : SelfDualTensor W)) : OrthogonalSum W (SelfDualTensor W)) +
      (WithLp.toLp 2 (0, (WithLp.toLp 2 fun a =>
        ∑ c, (∑ k, ∑ l, e.curvatureTensor x i j k l / 4 * adBasisMulStarBasisCoeff k l a c) • (b x).snd c : SelfDualTensor W)) :
        OrthogonalSum W (SelfDualTensor W)) := by
    intro i j
    rw [(Fact.out : CurvatureOfInducedConnections).curvature_orthogonalSum he hΓm.contDiffOn (hΓm.selfDualTensor he).contDiffOn x hx i j]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp
    · show curvature e (Γ.selfDualTensor e) x i j (b x).snd = _
      ext a
      have h := curvature_imaginaryTensor he hΓm.contDiffOn he.contDiffOn_selfDualConnectionForm hx i j (b x).snd a
      rw [quaternionFormCurvature_selfDualConnectionForm he hx] at h
      rw [show Γ.selfDualTensor e = Γ.imaginaryTensor e.selfDualConnectionForm from rfl, h]
      simp [imCoords_commutator_selfDualCurvatureQuaternion]
  have hC := isSkew_curvature (e := e) (Γ := Γ) (x := x)
  have hR := curvatureSymmetries_curvatureTensor he hx
  have h1 := sum_codiffSelfDualSymbol_comp_adjoint_of_isSkew (fun i j => curvature e Γ x i j) hC (b x).fst (b x).snd
  have h2 := sum_codiffSelfDualSymbol_comp_adjoint_of_curvatureSymmetries (e.curvatureTensor x) hR (b x).snd
  beta_reduce at h1 h2
  rw [hw]
  simp only [hc, map_add, Finset.sum_add_distrib]
  constructor
  · simp only [← orthogonalSumFst_apply, map_sub, map_neg, map_smul, map_add]
    simp only [orthogonalSumFst_apply]
    rw [h1.1, h2.1]
    simp only [selfDualCurvature]
    module
  · intro f
    simp only [← orthogonalSumSnd_apply, map_sub, map_neg, map_smul, map_add]
    simp only [orthogonalSumSnd_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply]
    rw [h1.2 f, h2.2 f]
    simp only [curvatureSelfDualBlock_eq, scalarCurvature_eq_sum_curvatureTensor, imCoords_imaginaryUnits_mul, selfDualCurvature]
    module

theorem neg_firstOrderOperator_comp_antiSelfDual_eq [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {b : RealFourSpace → OrthogonalSum W (SelfDualTensor W)} (he : e.IsSmoothOn U) (hΓm : Γ.IsMetricOn U)
    (hb : ContDiffOn ℝ ∞ b U) (x : RealFourSpace) (hx : x ∈ U) :
    (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbolAdjoint W) b) x).fst = -(divCovariantDeriv e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) b x).fst - ∑ a, antiSelfDualCurvature e Γ x a ((b x).snd a) ∧
    ∀ f, (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbolAdjoint W) b) x).snd f =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) b x).snd f + ∑ c, e.curvatureAntiSelfDualBlock x c f • (b x).snd c +
      (e.scalarCurvature x / 2) • (b x).snd f + antiSelfDualCurvature e Γ x f (b x).fst -
      ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • antiSelfDualCurvature e Γ x a ((b x).snd c) := by
  have hT := (Fact.out : CodiffSelfDualIdentities).antiSelfDual_hasParallelAnticommutingSymbol e U Γ
  have hTs := (Fact.out : FirstOrderOperatorIdentities).hasParallelAnticommutingSymbol_symm (hΓm.cotangentTensor he) (hΓm.orthogonalSum (hΓm.antiSelfDualTensor he)) hT
  have hw := (Fact.out : FirstOrderOperatorIdentities).neg_firstOrderOperator_comp_eq he (hΓm.orthogonalSum (hΓm.antiSelfDualTensor he)) (hΓm.cotangentTensor he) hTs hb x hx
  have hc : ∀ i j, curvature e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) x i j (b x) =
      (WithLp.toLp 2 (curvature e Γ x i j (b x).fst,
        (WithLp.toLp 2 fun a => curvature e Γ x i j ((b x).snd a) : SelfDualTensor W)) : OrthogonalSum W (SelfDualTensor W)) +
      (WithLp.toLp 2 (0, (WithLp.toLp 2 fun a =>
        ∑ c, (-∑ k, ∑ l, e.curvatureTensor x i j k l / 4 * adStarBasisMulBasisCoeff k l a c) • (b x).snd c : SelfDualTensor W)) :
        OrthogonalSum W (SelfDualTensor W)) := by
    intro i j
    rw [(Fact.out : CurvatureOfInducedConnections).curvature_orthogonalSum he hΓm.contDiffOn (hΓm.antiSelfDualTensor he).contDiffOn x hx i j]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp
    · show curvature e (Γ.antiSelfDualTensor e) x i j (b x).snd = _
      ext a
      have h := curvature_imaginaryTensor he hΓm.contDiffOn he.contDiffOn_antiSelfDualConnectionForm hx i j (b x).snd a
      rw [quaternionFormCurvature_antiSelfDualConnectionForm he hx] at h
      rw [show Γ.antiSelfDualTensor e = Γ.imaginaryTensor e.antiSelfDualConnectionForm from rfl, h]
      simp [imCoords_commutator_antiSelfDualCurvatureQuaternion]
  have hC := isSkew_curvature (e := e) (Γ := Γ) (x := x)
  have hR := curvatureSymmetries_curvatureTensor he hx
  have h1 := sum_codiffAntiSelfDualSymbol_comp_adjoint_of_isSkew (fun i j => curvature e Γ x i j) hC (b x).fst (b x).snd
  have h2 := sum_codiffAntiSelfDualSymbol_comp_adjoint_of_curvatureSymmetries (e.curvatureTensor x) hR (b x).snd
  beta_reduce at h1 h2
  rw [hw]
  simp only [hc, map_add, Finset.sum_add_distrib]
  constructor
  · simp only [← orthogonalSumFst_apply, map_sub, map_neg, map_smul, map_add]
    simp only [orthogonalSumFst_apply]
    rw [h1.1, h2.1]
    simp only [antiSelfDualCurvature]
    module
  · intro f
    simp only [← orthogonalSumSnd_apply, map_sub, map_neg, map_smul, map_add]
    simp only [orthogonalSumSnd_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply]
    rw [h1.2 f, h2.2 f]
    simp only [curvatureAntiSelfDualBlock_eq, scalarCurvature_eq_sum_curvatureTensor, imCoords_imaginaryUnits_mul, antiSelfDualCurvature]
    module

end SelfDualFormCurvature

open SelfDualFormCurvature in
theorem squareFormulas_of_curvatureIdentities [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries]
    [Fact CurvatureIdentities] : FormSecondOrderCurvatureIdentities where
  curvature_selfDualTensor_eq := fun he hΓ x hx i j w a => curvature_selfDualTensor_antiSelfDualTensor he hΓ x hx i j w a
  neg_comp_codiff_eq_lap_add_curvature_oneForm := fun he hΓm ha x hx k => neg_firstOrderOperator_comp_oneForm_eq he hΓm ha x hx k
  codiffSelfDual_comp_eq := fun he hΓm hb x hx => neg_firstOrderOperator_comp_selfDual_eq he hΓm hb x hx
  neg_codiff_comp_eq_lap_add_curvature_antiSelfDual := fun he hΓm hb x hx => neg_firstOrderOperator_comp_antiSelfDual_eq he hΓm hb x hx

instance instFactDifferentialFormCurvatureDecomposition
    [Fact FirstOrderOperatorIdentities] [Fact CodiffSelfDualIdentities] [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact CurvatureIdentities] :
    Fact FormSecondOrderCurvatureIdentities := ⟨squareFormulas_of_curvatureIdentities⟩

end MonopoleEquations
