import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorSplitting
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TensorSelfDualSplitting
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (W) in
def traceCLM : CotangentTensor (CotangentTensor W) →L[ℝ] W := ∑ i, cotangentTensorEntry W i i
theorem traceCLM_apply (B : CotangentTensor (CotangentTensor W)) : traceCLM W B = ∑ i, B i i := by simp [traceCLM]

theorem fst_sum {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {ι : Type}
    (s : Finset ι) (p : ι → OrthogonalSum W W') : (∑ i ∈ s, p i).fst = ∑ i ∈ s, (p i).fst :=
  map_sum (orthogonalSumFst W W') p s
theorem snd_sum {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {ι : Type}
    (s : Finset ι) (p : ι → OrthogonalSum W W') : (∑ i ∈ s, p i).snd = ∑ i ∈ s, (p i).snd :=
  map_sum (orthogonalSumSnd W W') p s
theorem piLp_sum_apply {κ ι : Type} [Fintype κ] (s : Finset ι) (p : ι → PiLp 2 (fun _ : κ => W)) (j : κ) :
    (∑ i ∈ s, p i) j = ∑ i ∈ s, p i j :=
  map_sum (piLpProj W j) p s

theorem principalSymbol_tensorSplitComponent_fst (τ) (B : CotangentTensor (CotangentTensor W)) : (principalSymbol (tensorSplitComponent W τ) B).fst = -traceCLM W B := by
  rw [principalSymbol_apply, fst_sum, traceCLM_apply, ← Finset.sum_neg_distrib]; simp only [tensorSplitComponent_fst]
theorem principalSymbol_tensorSplitComponent_snd (τ) (B : CotangentTensor (CotangentTensor W)) (a : Fin 3) :
    (principalSymbol (tensorSplitComponent W τ) B).snd a = ∑ i, ∑ j, τ a i j • B i j := by
  rw [principalSymbol_apply, snd_sum, piLp_sum_apply]; simp only [tensorSplitComponent_snd]

theorem principalSymbol_codiffSelfDualSymbol : principalSymbol (codiffSelfDualSymbol W) = orthogonalSumProd (-traceCLM W) (selfDualComponents W ∘L antisymmetrize W) := by
  ext B : 1
  apply orthogonalSum_ext
  · rw [show codiffSelfDualSymbol W = tensorSplitComponent W leftMulImagUnitTable from funext codiffSelfDualSymbol_eq_tensorSplitComponent, principalSymbol_tensorSplitComponent_fst]; rfl
  · refine PiLp.ext fun a => ?_
    rw [show codiffSelfDualSymbol W = tensorSplitComponent W leftMulImagUnitTable from funext codiffSelfDualSymbol_eq_tensorSplitComponent, principalSymbol_tensorSplitComponent_snd]
    fin_cases a <;> simp [selfDualComponents, leftMulImagUnitTable, leftMulImagUnitCoeff, Fin.sum_univ_four] <;> module
theorem principalSymbol_codiffAntiSelfDualSymbol : principalSymbol (codiffAntiSelfDualSymbol W) = orthogonalSumProd (-traceCLM W) (antiSelfDualComponents W ∘L antisymmetrize W) := by
  ext B : 1
  apply orthogonalSum_ext
  · rw [show codiffAntiSelfDualSymbol W = tensorSplitComponent W rightMulImagUnitTable from funext codiffAntiSelfDualSymbol_eq_tensorSplitComponent, principalSymbol_tensorSplitComponent_fst]; rfl
  · refine PiLp.ext fun a => ?_
    rw [show codiffAntiSelfDualSymbol W = tensorSplitComponent W rightMulImagUnitTable from funext codiffAntiSelfDualSymbol_eq_tensorSplitComponent, principalSymbol_tensorSplitComponent_snd]
    fin_cases a <;> simp [antiSelfDualComponents, rightMulImagUnitTable, rightMulImagUnitCoeff, Fin.sum_univ_four] <;> module

section
variable {W₀ W₁ W₂ : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [NormedAddCommGroup W₁]
  [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

theorem isParallel_orthogonalSumProd {e : Frame} {U : Set RealFourSpace} {Γ₀ : Connection W₀} {Γ₁ : Connection W₁} {Γ₂ : Connection W₂}
    {f : W₀ →L[ℝ] W₁} {g : W₀ →L[ℝ] W₂} (h₁ : IsParallel e U Γ₀ Γ₁ fun _ => f)
    (h₂ : IsParallel e U Γ₀ Γ₂ fun _ => g) : IsParallel e U Γ₀ (Γ₁.orthogonalSum Γ₂) fun _ => orthogonalSumProd f g := by
  refine ⟨contDiffOn_const, fun x hx i => ?_⟩
  have e₁ := h₁.frameDeriv_add_comp_eq_comp x hx i
  have e₂ := h₂.frameDeriv_add_comp_eq_comp x hx i
  simp only [Frame.directionalDeriv_const, zero_add] at e₁ e₂ ⊢
  ext w : 1
  apply orthogonalSum_ext
  · have := congrArg (fun L : W₀ →L[ℝ] W₁ => L w) e₁
    simpa [Connection.orthogonalSum] using this
  · have := congrArg (fun L : W₀ →L[ℝ] W₂ => L w) e₂
    simpa [Connection.orthogonalSum] using this
end

theorem isParallel_neg_traceCLM (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) Γ fun _ => -traceCLM W := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  simp only [Frame.directionalDeriv_const, zero_add]
  ext B : 1
  have hs : ∑ j, ∑ k, e.connectionCoeff i j k x • B k j = -∑ j, ∑ k, e.connectionCoeff i j k x • B j k := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Frame.connectionCoeff_swap_right, neg_smul]
  have hc : ∀ j, ((Γ.cotangentTensor e).cotangentTensor e) x i B j j =
      Γ x i (B j j) - ∑ k, e.connectionCoeff i j k x • B j k - ∑ k, e.connectionCoeff i j k x • B k j := by
    intro j; rw [Connection.cotangentTensor_apply, PiLp.sub_apply, Connection.cotangentTensor_apply, piLp_sum_apply]; simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, neg_apply, neg_apply,
    traceCLM_apply, traceCLM_apply, map_neg, map_sum]
  simp only [hc, Finset.sum_sub_distrib, hs]
  abel

theorem hasParallelAnticommutingSymbol_codiffSelfDual (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (hF : TwoFormDecomposition) :
    HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbol W) (codiffSelfDualSymbolAdjoint W) where
  inner_apply_eq_inner_adjoint i v w := by rw [codiffSelfDualSymbol_eq_tensorSplitComponent, codiffSelfDualSymbolAdjoint_eq_tensorSplitComponentAdjoint]; exact inner_tensorSplitComponent_left leftMulImagUnitTable i v w
  adjoint_comp_add_adjoint_comp i j v := by simp only [codiffSelfDualSymbol_eq_tensorSplitComponent, codiffSelfDualSymbolAdjoint_eq_tensorSplitComponentAdjoint]; exact tensorSplitComponentAdjoint_anticomm isImagUnitMulTable_leftMulImagUnitTable i j v
  comp_adjoint_add_comp_adjoint i j w := by simp only [codiffSelfDualSymbol_eq_tensorSplitComponent, codiffSelfDualSymbolAdjoint_eq_tensorSplitComponentAdjoint]; exact tensorSplitComponent_anticomm isImagUnitMulTable_leftMulImagUnitTable i j w
  symbol_isParallel := by rw [principalSymbol_codiffSelfDualSymbol]; exact isParallel_orthogonalSumProd (isParallel_neg_traceCLM e U Γ) (hF.inclusions_projections_isParallel e U Γ).2.2.1
theorem hasParallelAnticommutingSymbol_codiffAntiSelfDual (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (hF : TwoFormDecomposition) :
    HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbol W) (codiffAntiSelfDualSymbolAdjoint W) where
  inner_apply_eq_inner_adjoint i v w := by rw [codiffAntiSelfDualSymbol_eq_tensorSplitComponent, codiffAntiSelfDualSymbolAdjoint_eq_adjoint]; exact inner_tensorSplitComponent_left rightMulImagUnitTable i v w
  adjoint_comp_add_adjoint_comp i j v := by simp only [codiffAntiSelfDualSymbol_eq_tensorSplitComponent, codiffAntiSelfDualSymbolAdjoint_eq_adjoint]; exact tensorSplitComponentAdjoint_anticomm isImagUnitMulTable_rightMulImagUnitTable i j v
  comp_adjoint_add_comp_adjoint i j w := by simp only [codiffAntiSelfDualSymbol_eq_tensorSplitComponent, codiffAntiSelfDualSymbolAdjoint_eq_adjoint]; exact tensorSplitComponent_anticomm isImagUnitMulTable_rightMulImagUnitTable i j w
  symbol_isParallel := by rw [principalSymbol_codiffAntiSelfDualSymbol]; exact isParallel_orthogonalSumProd (isParallel_neg_traceCLM e U Γ) (hF.inclusions_projections_isParallel e U Γ).2.2.2

theorem components_codiffSelfDual_codiffAntiSelfDual (e : Frame) (Γ : Connection W) (a : RealFourSpace → CotangentTensor W) (x : RealFourSpace) :
    (codiffSelfDualOperator e Γ a x).fst = -divergence e Γ a x ∧
      (codiffSelfDualOperator e Γ a x).snd = selfDualComponents W (antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x)) ∧
      (covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) a x).fst = -divergence e Γ a x ∧
      (covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) a x).snd = antiSelfDualComponents W (antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x)) := by
  unfold codiffSelfDualOperator
  simp only [firstOrderOperator_eq_principalSymbol, principalSymbol_codiffSelfDualSymbol, principalSymbol_codiffAntiSelfDualSymbol, orthogonalSumProd_fst, orthogonalSumProd_snd, neg_apply,
    ContinuousLinearMap.comp_apply, traceCLM_apply, divergence, covariantDeriv_apply, and_self]

theorem neg_firstOrderOperator_tensorSplitComponentAdjoint {τ : Fin 3 → Fin 4 → Fin 4 → ℝ} {e : Frame} {Γ : Connection W} {Γ' : Connection (SelfDualTensor W)}
    {ι : SelfDualTensor W →L[ℝ] CotangentTensor (CotangentTensor W)} (hpar : IsParallel e Set.univ Γ' ((Γ.cotangentTensor e).cotangentTensor e) fun _ => ι)
    (hcoef : ∀ v i j, (2 : ℝ) • ι v i j = ∑ a, τ a i j • v a)
    (f : RealFourSpace → W) (w : RealFourSpace → SelfDualTensor W) (x : RealFourSpace) (hf : DifferentiableAt ℝ f x)
    (hw : DifferentiableAt ℝ w x) :
    -covariantFirstOrderOperator e (Γ.orthogonalSum Γ') (tensorSplitComponentAdjoint W τ) (fun y => WithLp.toLp 2 (f y, w y)) x =
      covariantDeriv e Γ f x - (2 : ℝ) • divergence e (Γ.cotangentTensor e) (fun y => ι (w y)) x := by
  have hb : DifferentiableAt ℝ (fun y => WithLp.toLp 2 (f y, w y)) x :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ W (SelfDualTensor W)).symm.differentiableAt).comp x (hf.prodMk hw)
  have hcov : ∀ i, covariantDerivAlong e (Γ.orthogonalSum Γ') i (fun y => WithLp.toLp 2 (f y, w y)) x =
      WithLp.toLp 2 (covariantDerivAlong e Γ i f x, covariantDerivAlong e Γ' i w x) := by
    intro i; apply orthogonalSum_ext
    · show WithLp.fst (e.directionalDeriv i (fun y => WithLp.toLp 2 (f y, w y)) x +
        (Γ.orthogonalSum Γ') x i (WithLp.toLp 2 (f x, w x))) = e.directionalDeriv i f x + Γ x i (f x)
      rw [WithLp.add_fst]; congr 1
      exact (Frame.directionalDeriv_continuousLinearMap (orthogonalSumFst W (SelfDualTensor W)) hb i).symm
    · show WithLp.snd (e.directionalDeriv i (fun y => WithLp.toLp 2 (f y, w y)) x +
        (Γ.orthogonalSum Γ') x i (WithLp.toLp 2 (f x, w x))) = e.directionalDeriv i w x + Γ' x i (w x)
      rw [WithLp.add_snd]; congr 1
      exact (Frame.directionalDeriv_continuousLinearMap (orthogonalSumSnd W (SelfDualTensor W)) hb i).symm
  have hιd : ∀ i, covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i (fun y => ι (w y)) x = ι (covariantDerivAlong e Γ' i w x) := by
    intro i
    have h := congrArg (fun L : SelfDualTensor W →L[ℝ] CotangentTensor (CotangentTensor W) => L (w x)) (hpar.frameDeriv_add_comp_eq_comp x (Set.mem_univ x) i)
    simp only [Frame.directionalDeriv_const, zero_add, ContinuousLinearMap.comp_apply] at h
    unfold covariantDerivAlong; rw [Frame.directionalDeriv_continuousLinearMap ι hw, map_add, h]
  refine PiLp.ext fun j => ?_
  have R : (covariantDeriv e Γ f x - (2 : ℝ) • divergence e (Γ.cotangentTensor e) (fun y => ι (w y)) x) j =
      covariantDerivAlong e Γ j f x - ∑ i, ∑ a, τ a i j • covariantDerivAlong e Γ' i w x a := by
    rw [PiLp.sub_apply, PiLp.smul_apply, covariantDeriv_apply, divergence, piLp_sum_apply, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariantDeriv_apply, hιd, hcoef]
  rw [R]
  simp only [covariantFirstOrderOperator, hcov, PiLp.neg_apply, piLp_sum_apply, tensorSplitComponentAdjoint_apply]
  simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem two_smul_selfDualInclusion_apply (v : SelfDualTensor W) (i j : Fin 4) : (2 : ℝ) • selfDualToTwoTensor W v i j = ∑ a, leftMulImagUnitTable a i j • v a := by
  simp only [selfDualToTwoTensor, piLpCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, piLpProj_apply, imCoords_basis_mul_star_basis, Finset.smul_sum, smul_smul, leftMulImagUnitTable]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring
theorem two_smul_antiSelfDualInclusion_apply (v : SelfDualTensor W) (i j : Fin 4) : (2 : ℝ) • antiSelfDualInclusion W v i j = ∑ a, rightMulImagUnitTable a i j • v a := by
  simp only [antiSelfDualInclusion, piLpCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, piLpProj_apply, imCoords_star_basis_mul_basis, Finset.smul_sum, smul_smul, rightMulImagUnitTable]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

end TensorSelfDualSplitting

open TensorSelfDualSplitting in
theorem codiffSelfDualIdentities_holds [Fact TwoFormDecomposition] : CodiffSelfDualIdentities where
  selfDual_hasParallelAnticommutingSymbol := fun e U Γ => TensorSelfDualSplitting.hasParallelAnticommutingSymbol_codiffSelfDual e U Γ Fact.out
  antiSelfDual_hasParallelAnticommutingSymbol := fun e U Γ => TensorSelfDualSplitting.hasParallelAnticommutingSymbol_codiffAntiSelfDual e U Γ Fact.out
  firstOrderOperator_eq_divergence_antisymmetrize := fun e Γ a x => TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual e Γ a x
  neg_firstOrderOperator_adjoint_eq := fun {W} _ _ e Γ f w x hf hw => by
    have hF : TwoFormDecomposition := Fact.out
    constructor
    · rw [show codiffSelfDualSymbolAdjoint W = tensorSplitComponentAdjoint W leftMulImagUnitTable from funext codiffSelfDualSymbolAdjoint_eq_tensorSplitComponentAdjoint]
      exact neg_firstOrderOperator_tensorSplitComponentAdjoint (hF.inclusions_projections_isParallel e Set.univ Γ).1 two_smul_selfDualInclusion_apply f w x hf hw
    · rw [show codiffAntiSelfDualSymbolAdjoint W = tensorSplitComponentAdjoint W rightMulImagUnitTable from funext codiffAntiSelfDualSymbolAdjoint_eq_adjoint]
      exact neg_firstOrderOperator_tensorSplitComponentAdjoint (hF.inclusions_projections_isParallel e Set.univ Γ).2.1 two_smul_antiSelfDualInclusion_apply f w x hf hw

instance instFactCodiffSelfDualIdentities [Fact TwoFormDecomposition] : Fact CodiffSelfDualIdentities := ⟨codiffSelfDualIdentities_holds⟩

end MonopoleEquations
