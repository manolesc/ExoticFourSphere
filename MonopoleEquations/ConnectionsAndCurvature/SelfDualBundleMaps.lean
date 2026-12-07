import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualBundleMaps

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem antisymmetrize_cotangentTensorMap_comm (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (F : CotangentTensor (CotangentTensor W)) :
    antisymmetrize W' (pullbackTensorMap O (pullbackTensorMap O κ) F) = pullbackTensorMap O (pullbackTensorMap O κ) (antisymmetrize W F) := by
  ext i j
  simp only [antisymmetrize_apply, cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm]

theorem antisymmetrize_apply_swap (F : CotangentTensor (CotangentTensor W)) : ∀ i j, antisymmetrize W F j i = -antisymmetrize W F i j := by
  intro i j; simp [antisymmetrize_apply]

theorem selfDualParts_antisymmetrize_leftRightMul (hF : TwoFormDecomposition) {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (κ : W →L[ℝ] W')
    (F : CotangentTensor (CotangentTensor W)) :
    selfDualComponents W' (antisymmetrize W' (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) F)) =
      selfDualTensorMap p κ (selfDualComponents W (antisymmetrize W F)) ∧
    antiSelfDualComponents W' (antisymmetrize W' (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) F)) =
      selfDualTensorMap q κ (antiSelfDualComponents W (antisymmetrize W F)) := by
  rw [antisymmetrize_cotangentTensorMap_comm]
  have hs := (hF.eq_selfDual_add_antiSelfDual_of_skew (antisymmetrize W F) (antisymmetrize_apply_swap F)).1
  have key : pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) (antisymmetrize W F) =
      selfDualToTwoTensor W' (selfDualTensorMap p κ (selfDualComponents W (antisymmetrize W F))) + antiSelfDualInclusion W' (selfDualTensorMap q κ (antiSelfDualComponents W (antisymmetrize W F))) := by
    rw [← (hF.cotangentTensorMap_inclusion_eq κ hp hq _).1, ← (hF.cotangentTensorMap_inclusion_eq κ hp hq _).2, ← map_add, ← hs]
  obtain ⟨h1, h2, h3, h4, -⟩ := hF.parts_of_inclusions (selfDualTensorMap p κ (selfDualComponents W (antisymmetrize W F)))
  obtain ⟨h1', h2', h3', h4', -⟩ := hF.parts_of_inclusions (selfDualTensorMap q κ (antiSelfDualComponents W (antisymmetrize W F)))
  rw [key, map_add, map_add, h1, h3', h4, h2']
  simp
end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W)

theorem norm_liftedTransition_fst_snd_eq_one (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    ‖(B.liftedTransition a b x).1‖ = 1 ∧ ‖(B.liftedTransition a b x).2.1‖ = 1 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
  exact ⟨h1, h2⟩

theorem isConstantBundleMap_symbol (hP : P.IsQuaternionicUnitary) (hTS : PrincipalSymbolEquivariance) : (B.positiveActionCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.negativeActionCocycle (principalSymbol P.symbol) := by
  intro a b x hx
  exact ((hTS.symbol_equivariant hP (B.liftedTransition_mem_unitary a b x hx)).1).symm

theorem isConstantBundleMap_adjointSymbol (hP : P.IsQuaternionicUnitary) (hTS : PrincipalSymbolEquivariance) : (B.negativeActionCocycle.cotangentTensor M.frameGeometry).IsConstantBundleMap B.positiveActionCocycle (principalSymbol P.adjointSymbol) := by
  intro a b x hx
  exact ((hTS.symbol_equivariant hP (B.liftedTransition_mem_unitary a b x hx)).2).symm

theorem isConstantBundleMap_selfDualPart_antisymmetrize (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hF : TwoFormDecomposition) :
    ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.selfDualCocycle κ) (selfDualComponents W ∘L antisymmetrize W) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  refine ContinuousLinearMap.ext fun F => ?_
  exact ((selfDualParts_antisymmetrize_leftRightMul hF hp hq (κ a b x) F).1).symm

theorem isConstantBundleMap_antiSelfDualPart_antisymmetrize (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hF : TwoFormDecomposition) :
    ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (B.antiSelfDualCocycle κ) (antiSelfDualComponents W ∘L antisymmetrize W) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  refine ContinuousLinearMap.ext fun F => ?_
  exact ((selfDualParts_antisymmetrize_leftRightMul hF hp hq (κ a b x) F).2).symm

theorem isConstantBundleMap_selfDualInclusion (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hF : TwoFormDecomposition) :
    (B.selfDualCocycle κ).IsConstantBundleMap ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry) (selfDualToTwoTensor W) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  refine ContinuousLinearMap.ext fun w => ?_
  exact (hF.cotangentTensorMap_inclusion_eq (κ a b x) hp hq w).1

theorem isConstantBundleMap_antiSelfDualInclusion (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hF : TwoFormDecomposition) :
    (B.antiSelfDualCocycle κ).IsConstantBundleMap ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry) (antiSelfDualInclusion W) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  refine ContinuousLinearMap.ext fun w => ?_
  exact (hF.cotangentTensorMap_inclusion_eq (κ a b x) hp hq w).2

theorem isConstantBundleMap_codiffSelfDualSymbol (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hTS : PrincipalSymbolEquivariance) :
    ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (κ.orthogonalSum (B.selfDualCocycle κ)) (principalSymbol (codiffSelfDualSymbol W)) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  exact ((hTS.codiffSymbol_equivariant (κ a b x) hp hq).1).symm

theorem isConstantBundleMap_codiffAntiSelfDualSymbol (hP : P.IsQuaternionicUnitary) (hTE : FieldEquationTransitionCovariance) (hTS : PrincipalSymbolEquivariance) :
    ((κ.cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsConstantBundleMap (κ.orthogonalSum (B.antiSelfDualCocycle κ)) (principalSymbol (codiffAntiSelfDualSymbol W)) := by
  intro a b x hx
  obtain ⟨hp, hq⟩ := norm_liftedTransition_fst_snd_eq_one (B := B) hP hTE hx
  exact ((hTS.codiffSymbol_equivariant (κ a b x) hp hq).2.2).symm

theorem isMetricConnection_selfDualTensor (hTC : ConnectionTransitionCovariance) {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : κ.IsMetricConnection M.frameGeometry Γ) :
    (B.selfDualCocycle κ).IsMetricConnection M.frameGeometry fun a => (Γ a).selfDualTensor (M.frame a) :=
  ⟨fun a => (hΓ.isMetricOn a).selfDualTensor (M.frame_isSmoothOn a), fun a b => (hTC.isParallel_pullback_selfDualTensor (M.isTransition a b) (hΓ.isParallel_pullback a b)).1⟩

theorem isMetricConnection_antiSelfDualTensor (hTC : ConnectionTransitionCovariance) {Γ : Fin 𝒜.numCharts → Connection W} (hΓ : κ.IsMetricConnection M.frameGeometry Γ) :
    (B.antiSelfDualCocycle κ).IsMetricConnection M.frameGeometry fun a => (Γ a).antiSelfDualTensor (M.frame a) :=
  ⟨fun a => (hΓ.isMetricOn a).antiSelfDualTensor (M.frame_isSmoothOn a), fun a b => (hTC.isParallel_pullback_selfDualTensor (M.isTransition a b) (hΓ.isParallel_pullback a b)).2⟩

end SelfDualBundleMaps

open SelfDualBundleMaps in
theorem hasEquivariantBundleMaps [Fact TwoFormDecomposition] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] :
    HasEquivariantBundleMaps := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B M W _ _ _ κ hP _
  have hF : TwoFormDecomposition := Fact.out
  have hTC : ConnectionTransitionCovariance := Fact.out
  have hTE : FieldEquationTransitionCovariance := Fact.out
  have hTS : PrincipalSymbolEquivariance := Fact.out
  exact ⟨isConstantBundleMap_symbol M hP hTS, isConstantBundleMap_adjointSymbol M hP hTS, isConstantBundleMap_selfDualPart_antisymmetrize M κ hP hTE hF, isConstantBundleMap_antiSelfDualPart_antisymmetrize M κ hP hTE hF,
    isConstantBundleMap_selfDualInclusion M κ hP hTE hF, isConstantBundleMap_antiSelfDualInclusion M κ hP hTE hF, isConstantBundleMap_codiffSelfDualSymbol M κ hP hTE hTS, isConstantBundleMap_codiffAntiSelfDualSymbol M κ hP hTE hTS,
    fun hΓ => isMetricConnection_selfDualTensor M κ hTC hΓ, fun hΓ => isMetricConnection_antiSelfDualTensor M κ hTC hΓ⟩

instance instFactHasEquivariantBundleMaps
    [Fact TwoFormDecomposition] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] : Fact HasEquivariantBundleMaps :=
  ⟨hasEquivariantBundleMaps⟩

end MonopoleEquations
