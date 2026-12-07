import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

structure FieldEquationTransitionCovariance : Prop where
  fieldStrength_transition : ∀ {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s},
    IsTransition e U e' U' ψ k → ContDiffOn ℝ ∞ A' U' → (∀ x ∈ U, A x = transitionPotential e ψ k A' x) → ∀ x ∈ U,
    fieldStrength e A x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x))) (fieldStrength e' A' (ψ x)) ∧
    selfDualFieldStrength e A x = selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (selfDualFieldStrength e' A' (ψ x)) ∧
    antiSelfDualFieldStrength e A x = selfDualTensorMap (k x).2.1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (antiSelfDualFieldStrength e' A' (ψ x)) ∧
    (∀ f, topologicalChargeDensity f (MonopoleEquations.fieldStrength e A x) = topologicalChargeDensity f (MonopoleEquations.fieldStrength e' A' (ψ x))) ∧
    ‖selfDualFieldStrength e A x‖ = ‖selfDualFieldStrength e' A' (ψ x)‖ ∧ ‖antiSelfDualFieldStrength e A x‖ = ‖antiSelfDualFieldStrength e' A' (ψ x)‖ ∧
    ‖MonopoleEquations.fieldStrength e A x‖ = ‖MonopoleEquations.fieldStrength e' A' (ψ x)‖
  norm_action_of_mem_unitary : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {k : SpinGaugeMonoid r s}, P.IsQuaternionicUnitary → k ∈ unitary (SpinGaugeMonoid r s) → (∀ v, ‖P.positiveAction k v‖ = ‖v‖) ∧
    (∀ v, ‖P.negativeAction k v‖ = ‖v‖) ∧ (∀ ξ, ‖InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ‖ = ‖ξ‖) ∧ ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧
    k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) ∧ (∀ t v, P.weightedMomentMapNormSq t (P.positiveAction k v) = P.weightedMomentMapNormSq t v) ∧
    ∀ t v w, P.scaledMomentMap t (P.positiveAction k v) (P.positiveAction k w) = selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.scaledMomentMap t v w)
  selfDualTensorMap_comp : ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] (p q : ℍ)
    (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W'), selfDualTensorMap p κ ∘L selfDualTensorMap q κ' = selfDualTensorMap (p * q) (κ ∘L κ') ∧
      selfDualTensorMap 1 (1 : W →L[ℝ] W) = 1 ∧ selfDualTensorMap (-p) κ = selfDualTensorMap p κ ∧
      (‖p‖ = 1 → (∀ v, ‖κ v‖ = ‖v‖) → ∀ w, ‖selfDualTensorMap p κ w‖ = ‖w‖)
  chiralOperator_transition : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V}, P.IsQuaternionicUnitary →
    IsTransition e U e' U' ψ k → ContDiffOn ℝ ∞ A' U' → ContDiffOn ℝ ∞ Φ' U' →
    (∀ x ∈ U, A x = transitionPotential e ψ k A' x) →
    ((∀ x ∈ U, Φ x = P.positiveAction (k x) (Φ' (ψ x))) → ∀ x ∈ U,
      P.chiralOperator e A Φ x = P.negativeAction (k x) (P.chiralOperator e' A' Φ' (ψ x)) ∧
      ∀ t, P.curvatureResidual t e A Φ x = MonopoleEquations.selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (P.curvatureResidual t e' A' Φ' (ψ x))) ∧
    ((∀ x ∈ U, Φ x = P.negativeAction (k x) (Φ' (ψ x))) → ∀ x ∈ U,
      P.chiralOperatorAdjoint e A Φ x = P.positiveAction (k x) (P.chiralOperatorAdjoint e' A' Φ' (ψ x)))
  isSolutionOn_transition : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {t}
    {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {η η'},
    P.IsQuaternionicUnitary → IsTransition e U e' U' ψ k → P.IsSolutionOn t e' U' η' A' Φ' →
    (∀ x ∈ U, A x = transitionPotential e ψ k A' x) → (∀ x ∈ U, Φ x = P.positiveAction (k x) (Φ' (ψ x))) →
    (∀ x ∈ U, η x = MonopoleEquations.selfDualTensorMap (k x).1 (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (η' (ψ x))) → P.IsSolutionOn t e U η A Φ

structure PrincipalSymbolEquivariance : Prop where
  symbol_equivariant : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {k : SpinGaugeMonoid r s}, P.IsQuaternionicUnitary → k ∈ unitary (SpinGaugeMonoid r s) →
    principalSymbol P.symbol ∘L pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (P.positiveAction k) = P.negativeAction k ∘L principalSymbol P.symbol ∧
    principalSymbol P.adjointSymbol ∘L pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (P.negativeAction k) = P.positiveAction k ∘L principalSymbol P.adjointSymbol
  codiffSymbol_equivariant : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {p q : ℍ} (κ : W →L[ℝ] W'), ‖p‖ = 1 → ‖q‖ = 1 →
    principalSymbol (codiffSelfDualSymbol W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) =
      orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap p κ ∘L orthogonalSumSnd _ _) ∘L principalSymbol (codiffSelfDualSymbol W) ∧
    principalSymbol (codiffSelfDualSymbolAdjoint W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap p κ ∘L orthogonalSumSnd _ _)) =
      pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ ∘L principalSymbol (codiffSelfDualSymbolAdjoint W) ∧
    principalSymbol (codiffAntiSelfDualSymbol W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) =
      orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap q κ ∘L orthogonalSumSnd _ _) ∘L principalSymbol (codiffAntiSelfDualSymbol W)
  zerothOrderDeformation_equivariant : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {k : SpinGaugeMonoid r s} (t) (Φ : V) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (φ : V), P.IsQuaternionicUnitary → k ∈ unitary (SpinGaugeMonoid r s) →
    P.zerothOrderDeformation t (P.positiveAction k Φ) (WithLp.toLp 2
      (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) a, P.positiveAction k φ)) =
    WithLp.toLp 2 (WithLp.toLp 2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2 (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).fst.fst,
      selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).fst.snd),
      P.negativeAction k (P.zerothOrderDeformation t Φ (WithLp.toLp 2 (a, φ))).snd)

structure TransitionGroupoidLaws : Prop where
  isTransition_of_subset : ∀ {r s : ℕ} {e e' : Frame} {U U₁ U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s},
    IsTransition e U e' U' ψ k → IsOpen U₁ → U₁ ⊆ U → IsTransition e U₁ e' U' ψ k
  isTransition_comp_and_potential_comp : ∀ {r s : ℕ} {e e' e'' : Frame} {U U' U'' : Set RealFourSpace} {ψ ψ'} {k k' : RealFourSpace → SpinGaugeMonoid r s},
    IsTransition e U e' U' ψ k → IsTransition e' U' e'' U'' ψ' k' →
    IsTransition e U e'' U'' (ψ' ∘ ψ) (fun x => k x * k' (ψ x)) ∧ ∀ A'' : GaugePotential r s, ∀ x ∈ U,
      transitionPotential e ψ k (transitionPotential e' ψ' k' A'') x = transitionPotential e (ψ' ∘ ψ) (fun x => k x * k' (ψ x)) A'' x
  isTransition_inv : ∀ {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ χ} {k : RealFourSpace → SpinGaugeMonoid r s},
    IsTransition e U e' U' ψ k → ContDiffOn ℝ ∞ χ U' → Set.MapsTo χ U' U → (∀ y ∈ U', ψ (χ y) = y) →
    IsTransition e' U' e U χ fun y => star (k (χ y))
  transition_eq_of_isIneffectiveCentral : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {ψ ψ'} {k k' : RealFourSpace → SpinGaugeMonoid r s} {z : SpinGaugeMonoid r s} {x}, P.IsQuaternionicUnitary → P.IsIneffectiveCentral z →
    (∀ᶠ y in 𝓝 x, k' y = z * k y) → ψ' x = ψ x →
    (∀ A, transitionPotential e ψ' k' A x = transitionPotential e ψ k A x) ∧ P.positiveAction (k' x) = P.positiveAction (k x) ∧
    P.negativeAction (k' x) = P.negativeAction (k x) ∧ SpinGaugeMonoid.frameChange k' x = SpinGaugeMonoid.frameChange k x ∧
    InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k' x) = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) ∧ ((k' x).1 = (k x).1 ∨ (k' x).1 = -(k x).1) ∧
    ((k' x).2.1 = (k x).2.1 ∨ (k' x).2.1 = -(k x).2.1)
  isIneffectiveCentral_group : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V},
    P.IsQuaternionicUnitary → P.IsIneffectiveCentral 1 ∧ (∀ z z', P.IsIneffectiveCentral z → P.IsIneffectiveCentral z' → P.IsIneffectiveCentral (z * z')) ∧ ∀ z, P.IsIneffectiveCentral z → P.IsIneffectiveCentral (star z)
  action_mul : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V},
    P.IsQuaternionicUnitary → P.positiveAction 1 = 1 ∧ P.negativeAction 1 = 1 ∧
    ∀ k k', P.positiveAction (k * k') = P.positiveAction k * P.positiveAction k' ∧ P.negativeAction (k * k') = P.negativeAction k * P.negativeAction k'
  transitionPotential_sub : ∀ {r s : ℕ} (e : Frame) (ψ) (k : RealFourSpace → SpinGaugeMonoid r s) (A A' : GaugePotential r s) x,
    transitionPotential e ψ k A x - transitionPotential e ψ k A' x =
      pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (A (ψ x) - A' (ψ x))

structure DeformationExpansion : Prop where
  equations_add_eq_linear_add_quadratic : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (t)
    {e : Frame} {A a : GaugePotential r s} {Φ φ : RealFourSpace → V} {x}, P.IsQuaternionicUnitary → DifferentiableAt ℝ A x →
    DifferentiableAt ℝ a x → DifferentiableAt ℝ Φ x → DifferentiableAt ℝ φ x →
    P.curvatureResidual t e (A + a) (Φ + φ) x = P.curvatureResidual t e A Φ x +
      (P.deformationOperator t e A Φ (fun y => WithLp.toLp 2 (a y, φ y)) x).fst.snd +
      (selfDualComponents _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)) -
        P.scaledMomentMap t (φ x) (φ x)) ∧
    P.chiralOperator e (A + a) (Φ + φ) x = P.chiralOperator e A Φ x +
      (P.deformationOperator t e A Φ (fun y => WithLp.toLp 2 (a y, φ y)) x).snd + ∑ i, P.symbol i (P.infinitesimalAction (a x i) (φ x))
  deformationOperator_comp_infinitesimalGaugeAction : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (t)
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ Φ U → ContDiffOn ℝ ∞ ξ U → ∀ x ∈ U,
    (∀ a, (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).fst.snd a = InfinitesimalGaugeAlgebra.bracket (ξ x) (P.curvatureResidual t e A Φ x a)) ∧
    (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).snd = P.infinitesimalAction (ξ x) (P.chiralOperator e A Φ x) ∧
    (P.deformationOperator t e A Φ (P.infinitesimalGaugeAction e A Φ ξ) x).fst.fst =
      divCovariantDeriv e (adjointConnection A) ξ x - P.infinitesimalActionDual (Φ x) (P.infinitesimalAction (ξ x) (Φ x))
  inner_infinitesimalGaugeAction_add_inner_eq_neg_divergence : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (t)
    {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {x},
    DifferentiableAt ℝ ξ x → DifferentiableAt ℝ u x →
    ⟪P.infinitesimalGaugeAction e A Φ ξ x, u x⟫ + ⟪ξ x, (P.deformationOperator t e A Φ u x).fst.fst⟫ =
      -divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪ξ y, (u y).fst i⟫) x
  deformationOperator_eq_firstOrderOperator_add : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} (t)
    {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {x},
    DifferentiableAt ℝ u x → P.deformationOperator t e A Φ u x =
      covariantFirstOrderOperator e (((adjointConnection A).cotangentTensor e).orthogonalSum (P.positiveSpinorConnection e A))
        (fun i => orthogonalSumProd (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) (P.symbol i ∘L orthogonalSumSnd _ _)) u x +
      P.zerothOrderDeformation t (Φ x) (u x)

end MonopoleEquations
