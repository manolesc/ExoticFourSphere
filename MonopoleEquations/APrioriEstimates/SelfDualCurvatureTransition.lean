import MonopoleEquations.APrioriEstimates.SelfDualPartCoefficients
import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open MonopoleEquations.SelfDualCurrentCovariance MonopoleEquations.SelfDualCurvatureTransform

variable {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

namespace SelfDualCurvatureTransform
theorem sum_sum_sum_mul_mul_eq_sum_mul_sum_sum (A : Fin 3 → ℝ) (W : Fin 3 → Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → Fin 4 → ℝ) :
    ∑ m, ∑ l, (∑ b, A b * W b m l) * Z m l = ∑ b, A b * ∑ m, ∑ l, W b m l * Z m l := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]; ring

theorem antisymmetrize_apply_swap (F : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) : antisymmetrize ℝ F j i = -antisymmetrize ℝ F i j := by
  simp only [antisymmetrize_apply]; ring

theorem selfDualTensorMap_one_apply (p : ℍ) (w : SelfDualTensor ℝ) (a : Fin 3) :
    selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) w a = ∑ b, conjImMatrix p a b * w b := by
  simp [selfDualTensorMap, piLpCLM_apply, smul_eq_mul]
end SelfDualCurvatureTransform
open SelfDualCurvatureTransform

theorem twistSelfDualCurvature_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) :
    e.twistSelfDualCurvature (e.scaledComplexGradient c f) x = conjImMatrix (k x).1 0 0 • selfDualTensorMap (k x).1 (1 : ℝ →L[ℝ] ℝ) (e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x)) := by
  obtain ⟨-, hq, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  set F := antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient c f y) x)
  set F' := antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun y => e'.connectionFormICoeff y + e'.scaledComplexGradient c f' y) (ψ x))
  have hF : ∀ i j, F i j = conjImMatrix (k x).1 0 0 *
      ∑ m, ∑ l, leftRightMulMatrix (k x).1 (k x).2.1 i m * leftRightMulMatrix (k x).1 (k x).2.1 j l * F' m l :=
    antisymmetrize_covariantDeriv_eq_of_isTransition c hT hN hf' hfe hx
  ext a
  have h1 := two_mul_selfDualPart_eq_sum F (antisymmetrize_apply_swap _) a
  have h2 : ∀ b, 2 * selfDualComponents ℝ F' b = ∑ i, ∑ j, selfDualFormCoeff b i j * F' i j := fun b => two_mul_selfDualPart_eq_sum _ (antisymmetrize_apply_swap _) b
  rw [PiLp.smul_apply, selfDualTensorMap_one_apply, smul_eq_mul]
  show selfDualComponents ℝ F a = _
  have e1 : e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x) = selfDualComponents ℝ F' := rfl
  rw [e1]
  have : 2 * selfDualComponents ℝ F a = 2 * (conjImMatrix (k x).1 0 0 * ∑ b, conjImMatrix (k x).1 a b * selfDualComponents ℝ F' b) := by
    rw [h1]
    simp_rw [hF]
    simp_rw [mul_left_comm _ (conjImMatrix (k x).1 0 0), ← Finset.mul_sum]
    rw [sum_sum_mul_sum_sum_mul_mul_eq_sum_sum]
    simp_rw [sum_sum_selfDualFormCoeff_leftRightMulMatrix_of_norm_right (k x).1 hq a]
    rw [sum_sum_sum_mul_mul_eq_sum_mul_sum_sum]
    simp_rw [← h2]
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  linarith

theorem twistAntiSelfDualCurvature_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) :
    e.twistAntiSelfDualCurvature (e.scaledComplexGradient c f) x = conjImMatrix (k x).1 0 0 • selfDualTensorMap (k x).2.1 (1 : ℝ →L[ℝ] ℝ) (e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x)) := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  set F := antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient c f y) x)
  set F' := antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun y => e'.connectionFormICoeff y + e'.scaledComplexGradient c f' y) (ψ x))
  have hF : ∀ i j, F i j = conjImMatrix (k x).1 0 0 *
      ∑ m, ∑ l, leftRightMulMatrix (k x).1 (k x).2.1 i m * leftRightMulMatrix (k x).1 (k x).2.1 j l * F' m l :=
    antisymmetrize_covariantDeriv_eq_of_isTransition c hT hN hf' hfe hx
  ext a
  have h1 := two_mul_antiSelfDualPart_eq_sum F (antisymmetrize_apply_swap _) a
  have h2 : ∀ b, 2 * antiSelfDualComponents ℝ F' b = ∑ i, ∑ j, antiSelfDualCoeff b i j * F' i j := fun b => two_mul_antiSelfDualPart_eq_sum _ (antisymmetrize_apply_swap _) b
  rw [PiLp.smul_apply, selfDualTensorMap_one_apply, smul_eq_mul]
  show antiSelfDualComponents ℝ F a = _
  have e1 : e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x) = antiSelfDualComponents ℝ F' := rfl
  rw [e1]
  have : 2 * antiSelfDualComponents ℝ F a = 2 * (conjImMatrix (k x).1 0 0 * ∑ b, conjImMatrix (k x).2.1 a b * antiSelfDualComponents ℝ F' b) := by
    rw [h1]
    simp_rw [hF]
    simp_rw [mul_left_comm _ (conjImMatrix (k x).1 0 0), ← Finset.mul_sum]
    rw [sum_sum_mul_sum_sum_mul_mul_eq_sum_sum]
    simp_rw [sum_antiSelfDualCoeff_mul_leftRightMulMatrix (k x).1 (k x).2.1 a, sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one hp, one_mul]
    rw [sum_sum_sum_mul_mul_eq_sum_mul_sum_sum]
    simp_rw [← h2]
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  linarith

theorem quarterTwistSelfDualCurvature_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] {f f' : RealFourSpace → ℝ} (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) :
    quarterTwistSelfDualCurvature e f x = conjImMatrix (k x).1 0 0 • selfDualTensorMap (k x).1 (1 : ℝ →L[ℝ] ℝ) (quarterTwistSelfDualCurvature e' f' (ψ x)) :=
  twistSelfDualCurvature_eq_of_isTransition (1 / 4) hT hN hf' hfe hx

theorem norm_twistAntiSelfDualCurvature_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties]
    [Fact SelfDualCurrentIdentities] [Fact FieldEquationTransitionCovariance] {f f' : RealFourSpace → ℝ} (c : ℝ) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) :
    ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient c f) x‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ x)‖ := by
  obtain ⟨hp, hq, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  obtain ⟨-, -, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI (hN x hx) hp
  have h1 : |conjImMatrix (k x).1 0 0| = 1 := by
    have := abs_mul_abs_self (conjImMatrix (k x).1 0 0)
    nlinarith [abs_nonneg (conjImMatrix (k x).1 0 0), sq_abs (conjImMatrix (k x).1 0 0)]
  rw [twistAntiSelfDualCurvature_eq_of_isTransition c hT hN hf' hfe hx, norm_smul, Real.norm_eq_abs, h1, one_mul]
  exact ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (k x).2.1 1 (1 : ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).2.2.2 hq (fun v => by simp) _

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem sum_symbol_connectionFormJKPart_eq_of_isTransition [Fact ConnectionTransitionCovariance] [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) (hT : IsTransition e U e' U' ψ k)
    (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace} (hx : x ∈ U) (v : V) :
    ∑ i, P.symbol i (P.quaternionMul (e.connectionFormJKPart x i) (P.positiveAction (k x) v)) =
      P.negativeAction (k x) (∑ i, P.symbol i (P.quaternionMul (e'.connectionFormJKPart (ψ x) i) v)) := by
  obtain ⟨hp, -, -⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  set T' : CotangentTensor V := WithLp.toLp 2 fun j => P.quaternionMul (e'.connectionFormJKPart (ψ x) j) v
  have hT' : ∀ i, P.quaternionMul (e.connectionFormJKPart x i) (P.positiveAction (k x) v) = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (P.positiveAction (k x)) T' i := by
    intro i
    rw [connectionFormJKPart_eq_cotangentTensorMap_of_isTransition hT hN hx]
    simp only [cotangentTensorMap_apply, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.mulLeftRight_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := congrArg (fun L : V →L[ℝ] V => L v) (quaternionMul_conj_mul_groupAction_comm hP hp (k x).2.2 (e'.connectionFormJKPart (ψ x) j))
    simpa [QuaternionicRepresentation.positiveAction, T'] using this
  have hs := congrArg (fun L : CotangentTensor V →L[ℝ] V => L T')
    ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hP (hT.mem_unitary x hx)).1
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply] at hs
  simp_rw [hT']
  exact hs

theorem sum_directionalDeriv_smul_symbol_eq_of_isTransition [Fact LocalIsometryNaturality] [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) {f f' : RealFourSpace → ℝ}
    (hT : IsTransition e U e' U' ψ k) (hf' : ContDiffOn ℝ ∞ f' U') (hfe : ∀ x ∈ U, f x = f' (ψ x))
    {x : RealFourSpace} (hx : x ∈ U) (v : V) :
    ∑ i, e.directionalDeriv i f x • P.symbol i (P.positiveAction (k x) v) = P.negativeAction (k x) (∑ i, e'.directionalDeriv i f' (ψ x) • P.symbol i v) := by
  set T' : CotangentTensor V := WithLp.toLp 2 fun j => e'.directionalDeriv j f' (ψ x) • v
  have hc := covariantDeriv_zero_of_isTransition hT hf' hfe hx
  have hd : ∀ i, e.directionalDeriv i f x = covariantDeriv e (0 : Connection ℝ) f x i := fun i => by simp [covariantDerivAlong]
  have hd' : ∀ i, e'.directionalDeriv i f' (ψ x) = covariantDeriv e' (0 : Connection ℝ) f' (ψ x) i := fun i => by simp [covariantDerivAlong]
  have hT' : ∀ i, e.directionalDeriv i f x • P.positiveAction (k x) v = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (P.positiveAction (k x)) T' i := by
    intro i
    rw [hd, hc, cotangentTensorMap_apply, cotangentTensorMap_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [T', hd', smul_smul]
  have hs := congrArg (fun L : CotangentTensor V →L[ℝ] V => L T')
    ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hP (hT.mem_unitary x hx)).1
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply] at hs
  have h2 : ∀ i, e.directionalDeriv i f x • P.symbol i (P.positiveAction (k x) v) = P.symbol i (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (P.positiveAction (k x)) T' i) :=
    fun i => by rw [← hT', map_smul]
  simp_rw [h2]
  refine hs.trans ?_
  simp [T']
end

end MonopoleEquations
