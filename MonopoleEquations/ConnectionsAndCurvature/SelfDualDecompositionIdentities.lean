import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

def Frame.selfDualCurvatureQuaternion (e : Frame) (x : RealFourSpace) (i j : Fin 4) : ℍ :=
  ∑ k, ∑ l, (e.curvatureTensor x i j k l / 4) • (quaternionBasis l * star (quaternionBasis k))
def Frame.antiSelfDualCurvatureQuaternion (e : Frame) (x : RealFourSpace) (i j : Fin 4) : ℍ :=
  -∑ k, ∑ l, (e.curvatureTensor x i j k l / 4) • (star (quaternionBasis k) * quaternionBasis l)
def selfDualCurvature {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (x : RealFourSpace) :
    Fin 3 → (W →L[ℝ] W) :=
  ![curvature e Γ x 0 1 + curvature e Γ x 2 3, curvature e Γ x 0 2 + curvature e Γ x 3 1, curvature e Γ x 0 3 + curvature e Γ x 1 2]
def antiSelfDualCurvature {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (x : RealFourSpace) :
    Fin 3 → (W →L[ℝ] W) :=
  ![curvature e Γ x 0 1 - curvature e Γ x 2 3, curvature e Γ x 0 2 - curvature e Γ x 3 1, curvature e Γ x 0 3 - curvature e Γ x 1 2]

structure TwoFormDecomposition : Prop where
  eq_selfDual_add_antiSelfDual_of_skew : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : CotangentTensor (CotangentTensor W)),
    (∀ i j, F j i = -F i j) → F = selfDualToTwoTensor W (selfDualComponents W F) + antiSelfDualInclusion W (antiSelfDualComponents W F) ∧
      ‖F‖ ^ 2 = ‖selfDualComponents W F‖ ^ 2 + ‖antiSelfDualComponents W F‖ ^ 2 ∧ antisymmetrize W F = (2 : ℝ) • F
  parts_of_inclusions : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : SelfDualTensor W),
    selfDualComponents W (selfDualToTwoTensor W w) = w ∧ antiSelfDualComponents W (antiSelfDualInclusion W w) = w ∧ selfDualComponents W (antiSelfDualInclusion W w) = 0 ∧ antiSelfDualComponents W (selfDualToTwoTensor W w) = 0 ∧
    ‖selfDualToTwoTensor W w‖ = ‖w‖ ∧ ‖antiSelfDualInclusion W w‖ = ‖w‖ ∧ (∀ i j, selfDualToTwoTensor W w j i = -selfDualToTwoTensor W w i j) ∧
    ∀ i j, antiSelfDualInclusion W w j i = -antiSelfDualInclusion W w i j
  inclusions_projections_isParallel : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (U : Set RealFourSpace)
    (Γ : Connection W), IsParallel e U (Γ.selfDualTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => selfDualToTwoTensor W) ∧
    IsParallel e U (Γ.antiSelfDualTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => antiSelfDualInclusion W) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) (Γ.selfDualTensor e) (fun _ => selfDualComponents W ∘L antisymmetrize W) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) (Γ.antiSelfDualTensor e) fun _ => antiSelfDualComponents W ∘L antisymmetrize W
  connectionCoeff_eq_quaternionCoords : ∀ (e : Frame) x i j k, e.connectionCoeff i j k x = quaternionCoords (e.selfDualConnectionForm x i * quaternionBasis j - quaternionBasis j * e.antiSelfDualConnectionForm x i) k
  cotangentTensorMap_inclusion_eq : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {p q : ℍ} (κ : W →L[ℝ] W'), ‖p‖ = 1 → ‖q‖ = 1 → ∀ w : SelfDualTensor W,
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) (selfDualToTwoTensor W w) =
      selfDualToTwoTensor W' (selfDualTensorMap p κ w) ∧
    pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) (antiSelfDualInclusion W w) =
      antiSelfDualInclusion W' (selfDualTensorMap q κ w)

def LeftRightMulIsDoubleCover : Prop := (∀ p q p' q' : ℍ, leftRightMulCLM (p * p') (q * q') = leftRightMulCLM p q * leftRightMulCLM p' q') ∧ leftRightMulCLM 1 1 = 1 ∧
    (∀ p q : ℍ, ‖p‖ = 1 → ‖q‖ = 1 → (∀ v, ‖leftRightMulCLM p q v‖ = ‖v‖) ∧ (leftRightMulCLM p q).det = 1 ∧
      (leftRightMulCLM p q = 1 → (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1))) ∧
    ∀ O : RealFourSpace →L[ℝ] RealFourSpace, (∀ v, ‖O v‖ = ‖v‖) → 0 < O.det → ∃ p q : ℍ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ O = leftRightMulCLM p q

structure CodiffSelfDualIdentities : Prop where
  selfDual_hasParallelAnticommutingSymbol : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (U : Set RealFourSpace)
    (Γ : Connection W), HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbol W) (codiffSelfDualSymbolAdjoint W)
  antiSelfDual_hasParallelAnticommutingSymbol : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (U : Set RealFourSpace)
    (Γ : Connection W), HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbol W) (codiffAntiSelfDualSymbolAdjoint W)
  firstOrderOperator_eq_divergence_antisymmetrize : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (a : RealFourSpace → CotangentTensor W) x, (codiffSelfDualOperator e Γ a x).fst = -divergence e Γ a x ∧
      (codiffSelfDualOperator e Γ a x).snd = selfDualComponents W (antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x)) ∧
      (covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) a x).fst = -divergence e Γ a x ∧
      (covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) a x).snd = antiSelfDualComponents W (antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x))
  neg_firstOrderOperator_adjoint_eq : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (f : RealFourSpace → W) (w : RealFourSpace → SelfDualTensor W) x, DifferentiableAt ℝ f x → DifferentiableAt ℝ w x →
    -covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) (fun y => WithLp.toLp 2 (f y, w y)) x =
      covariantDeriv e Γ f x - (2 : ℝ) • divergence e (Γ.cotangentTensor e) (fun y => selfDualToTwoTensor W (w y)) x ∧
    -covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbolAdjoint W) (fun y => WithLp.toLp 2 (f y, w y)) x =
      covariantDeriv e Γ f x - (2 : ℝ) • divergence e (Γ.cotangentTensor e) (fun y => antiSelfDualInclusion W (w y)) x

structure FormSecondOrderCurvatureIdentities : Prop where
  curvature_selfDualTensor_eq : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ∀ x ∈ U, ∀ i j (w : SelfDualTensor W) a,
    curvature e (Γ.selfDualTensor e) x i j w a = curvature e Γ x i j (w a) +
      ∑ b, imCoords (e.selfDualCurvatureQuaternion x i j * imaginaryUnits b - imaginaryUnits b * e.selfDualCurvatureQuaternion x i j) a • w b ∧
    curvature e (Γ.antiSelfDualTensor e) x i j w a = curvature e Γ x i j (w a) +
      ∑ b, imCoords (e.antiSelfDualCurvatureQuaternion x i j * imaginaryUnits b - imaginaryUnits b * e.antiSelfDualCurvatureQuaternion x i j) a • w b
  neg_comp_codiff_eq_lap_add_curvature_oneForm : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {a : RealFourSpace → CotangentTensor W}, e.IsSmoothOn U → Γ.IsMetricOn U → ContDiffOn ℝ ∞ a U → ∀ x ∈ U, ∀ k,
    (-covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) (codiffSelfDualOperator e Γ a) x) k = -divCovariantDeriv e (Γ.cotangentTensor e) a x k +
      ∑ l, e.contractedCurvature x k l • a x l + ∑ c, ∑ l, quaternionCoords (quaternionBasis l * imaginaryUnits c) k • antiSelfDualCurvature e Γ x c (a x l)
  codiffSelfDual_comp_eq : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {b : RealFourSpace → OrthogonalSum W (SelfDualTensor W)}, e.IsSmoothOn U → Γ.IsMetricOn U → ContDiffOn ℝ ∞ b U →
    ∀ x ∈ U, (-codiffSelfDualOperator e Γ (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) b) x).fst =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.selfDualTensor e)) b x).fst - ∑ a, selfDualCurvature e Γ x a ((b x).snd a) ∧
    ∀ f, (-codiffSelfDualOperator e Γ (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.selfDualTensor e)) (codiffSelfDualSymbolAdjoint W) b) x).snd f =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.selfDualTensor e)) b x).snd f + ∑ c, e.curvatureSelfDualBlock x c f • (b x).snd c +
      (e.scalarCurvature x / 2) • (b x).snd f + selfDualCurvature e Γ x f (b x).fst +
      ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • selfDualCurvature e Γ x a ((b x).snd c)
  neg_codiff_comp_eq_lap_add_curvature_antiSelfDual : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {b : RealFourSpace → OrthogonalSum W (SelfDualTensor W)}, e.IsSmoothOn U → Γ.IsMetricOn U → ContDiffOn ℝ ∞ b U →
    ∀ x ∈ U, (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbolAdjoint W) b) x).fst =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) b x).fst - ∑ a, antiSelfDualCurvature e Γ x a ((b x).snd a) ∧
    ∀ f, (-covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffAntiSelfDualSymbol W) (covariantFirstOrderOperator e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) (codiffAntiSelfDualSymbolAdjoint W) b) x).snd f =
      -(divCovariantDeriv e (Γ.orthogonalSum (Γ.antiSelfDualTensor e)) b x).snd f + ∑ c, e.curvatureAntiSelfDualBlock x c f • (b x).snd c +
      (e.scalarCurvature x / 2) • (b x).snd f + antiSelfDualCurvature e Γ x f (b x).fst -
      ∑ a, ∑ c, imCoords (imaginaryUnits a * imaginaryUnits c) f • antiSelfDualCurvature e Γ x a ((b x).snd c)

structure GaugeConnectionIdentities : Prop where
  adjointConnection_isMetricOn_and_curvature : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    (adjointConnection A).IsMetricOn U ∧ ContDiffOn ℝ ∞ (fieldStrength e A) U ∧
    (∀ x ∈ U, ∀ i j, curvature e (adjointConnection A) x i j = InfinitesimalGaugeAlgebra.bracket (fieldStrength e A x i j)) ∧
    (∀ x i j, fieldStrength e A x j i = -fieldStrength e A x i j) ∧
    IsParallelBilinear U (adjointConnection A) (adjointConnection A) (adjointConnection A) InfinitesimalGaugeAlgebra.bracket ∧
    ∀ t, IsParallel e U (adjointConnection A) (adjointConnection A) fun _ => InfinitesimalGaugeAlgebra.couplingScale t
  connections_isMetricOn : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, P.IsQuaternionicUnitary → e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    (P.gaugeConnection A).IsMetricOn U ∧ (P.positiveSpinorConnection e A).IsMetricOn U ∧ (P.negativeSpinorConnection e A).IsMetricOn U
  curvature_eq_infinitesimalAction : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, P.IsQuaternionicUnitary → e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    ∀ x ∈ U, ∀ i j, curvature e (P.gaugeConnection A) x i j = P.infinitesimalAction (fieldStrength e A x i j) ∧
      curvature e (P.positiveSpinorConnection e A) x i j = P.quaternionMul (e.selfDualCurvatureQuaternion x i j) + P.infinitesimalAction (fieldStrength e A x i j) ∧
      curvature e (P.negativeSpinorConnection e A) x i j = P.quaternionMul (e.antiSelfDualCurvatureQuaternion x i j) + P.infinitesimalAction (fieldStrength e A x i j)
  hasParallelAnticommutingSymbol : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s), P.IsQuaternionicUnitary →
    HasParallelAnticommutingSymbol e U (P.positiveSpinorConnection e A) (P.negativeSpinorConnection e A) P.symbol P.adjointSymbol
  isParallelBilinear_maps : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s), P.IsQuaternionicUnitary →
    IsParallelBilinear U (adjointConnection A) (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) P.infinitesimalAction ∧
    IsParallelBilinear U (adjointConnection A) (P.negativeSpinorConnection e A) (P.negativeSpinorConnection e A) P.infinitesimalAction ∧
    (∀ t, ∃ β : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s), (∀ v w, β v w = P.scaledMomentMap t v w) ∧
      IsParallelBilinear U (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) ((adjointConnection A).selfDualTensor e) β) ∧
    (∃ β : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s, (∀ v w, β v w = P.infinitesimalActionDual v w) ∧
      IsParallelBilinear U (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) (adjointConnection A) β) ∧
    (∃ β : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V, (∀ w v, β w v = P.imQuaternionTensorAction (fun a => w a) v) ∧
      IsParallelBilinear U ((adjointConnection A).selfDualTensor e) (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e A) β) ∧
    ∃ β : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V, (∀ a v, β a v = ∑ i, P.symbol i (P.infinitesimalAction (a i) v)) ∧
      IsParallelBilinear U ((adjointConnection A).cotangentTensor e) (P.positiveSpinorConnection e A) (P.negativeSpinorConnection e A) β

structure SpinorSecondOrderCurvatureIdentities : Prop where
  chiralOperatorAdjoint_comp_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ Φ U → ∀ x ∈ U, P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x =
      -divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x + (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x)
  chiralOperator_comp_adjoint_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Ψ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ Ψ U → ∀ x ∈ U, P.chiralOperator e A (P.chiralOperatorAdjoint e A Ψ) x =
      -divCovariantDeriv e (P.negativeSpinorConnection e A) Ψ x + (e.scalarCurvature x / 4) • Ψ x - P.imQuaternionTensorAction (fun a => antiSelfDualFieldStrength e A x a) (Ψ x)
  divCovariantDeriv_of_isSolutionOn : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {t} {e : Frame} {U : Set RealFourSpace} {η} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    P.IsSolutionOn t e U η A Φ → ∀ x ∈ U,
    divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x = (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x) ∧
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖Φ y‖ ^ 2) x = 2 * ‖covariantDeriv e (P.positiveSpinorConnection e A) Φ x‖ ^ 2 +
      e.scalarCurvature x / 2 * ‖Φ x‖ ^ 2 + 2 * P.weightedMomentMapNormSq t (Φ x) + 2 * ∑ a, ⟪η x a, P.momentMap (Φ x) a⟫

structure FieldStrengthIdentities : Prop where
  covariantDeriv_fieldStrength_cyclic : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    ∀ x ∈ U, ∀ i j k, covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x i j k +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x j k i +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x k i j = 0
  divergence_fieldStrength_eq : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}, e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
    ∀ x ∈ U, divergence e ((adjointConnection A).cotangentTensor e) (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x =
        divergence e ((adjointConnection A).cotangentTensor e) (fun y => antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)) x ∧
      divergence e ((adjointConnection A).cotangentTensor e) (fieldStrength e A) x =
        (2 : ℝ) • divergence e ((adjointConnection A).cotangentTensor e) (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x
  fieldStrength_add : ∀ {r s : ℕ} {e : Frame} {A a : GaugePotential r s} {x}, DifferentiableAt ℝ A x →
    DifferentiableAt ℝ a x → ∀ i j, fieldStrength e (A + a) x i j = fieldStrength e A x i j +
      antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x) i j + InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)
  divergence_divergence_eq_curvature : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {B : RealFourSpace → CotangentTensor (CotangentTensor W)}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ B U →
    (∀ x ∈ U, ∀ i j, B x j i = -B x i j) → ∀ x ∈ U,
    MonopoleEquations.divergence e Γ (MonopoleEquations.divergence e (Γ.cotangentTensor e) B) x = (1 / 2 : ℝ) • ∑ i, ∑ j, curvature e Γ x j i (B x i j)
  lap_twoForm_eq_curvature_of_closed : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {B : RealFourSpace → CotangentTensor (CotangentTensor W)}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ B U →
    (∀ x ∈ U, ∀ i j, B x j i = -B x i j) →
    (∀ x ∈ U, ∀ i j k, covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x i j k + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k i +
      covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x k i j = 0) → ∀ x ∈ U, ∀ j k,
    divCovariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) B x j k = antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) (MonopoleEquations.divergence e (Γ.cotangentTensor e) B) x) j k +
      ∑ i, (curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i j (B x) i k - curvature e ((Γ.cotangentTensor e).cotangentTensor e) x i k (B x) i j)

structure ConnectionTransitionCovariance : Prop where
  isParallel_pullback_spinor_adjoint : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s}, P.IsQuaternionicUnitary →
    IsTransition e U e' U' ψ k → (∀ x ∈ U, A x = transitionPotential e ψ k A' x) →
    IsParallel e U ((P.positiveSpinorConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.positiveSpinorConnection e A) (fun x => P.positiveAction (k x)) ∧
    IsParallel e U ((P.negativeSpinorConnection e' A').pullback ψ (SpinGaugeMonoid.frameChange k)) (P.negativeSpinorConnection e A) (fun x => P.negativeAction (k x)) ∧
    IsParallel e U ((adjointConnection A').pullback ψ (SpinGaugeMonoid.frameChange k)) (adjointConnection A) fun x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)
  isParallel_pullback_selfDualTensor : ∀ {r s : ℕ} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e e' : Frame} {U U' : Set RealFourSpace} {ψ}
    {k : RealFourSpace → SpinGaugeMonoid r s} {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}, IsTransition e U e' U' ψ k →
    IsParallel e U (Γ'.pullback ψ (SpinGaugeMonoid.frameChange k)) Γ κ →
    IsParallel e U ((Γ'.selfDualTensor e').pullback ψ (SpinGaugeMonoid.frameChange k)) (Γ.selfDualTensor e) (fun x => selfDualTensorMap (k x).1 (κ x)) ∧
    IsParallel e U ((Γ'.antiSelfDualTensor e').pullback ψ (SpinGaugeMonoid.frameChange k)) (Γ.antiSelfDualTensor e) fun x => selfDualTensorMap (k x).2.1 (κ x)
  connectionForm_eq_of_isTransition : ∀ {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s}, IsTransition e U e' U' ψ k →
    ∀ x ∈ U, ∀ i, e.selfDualConnectionForm x i = (k x).1 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
        e'.selfDualConnectionForm (ψ x) j) * star (k x).1 - e.directionalDeriv i (fun y => (k y).1) x * star (k x).1 ∧
      e.antiSelfDualConnectionForm x i = (k x).2.1 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.antiSelfDualConnectionForm (ψ x) j) *
        star (k x).2.1 - e.directionalDeriv i (fun y => (k y).2.1) x * star (k x).2.1
  contDiffOn_transitionPotential : ∀ {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s} {A' : GaugePotential r s},
    IsTransition e U e' U' ψ k → ContDiffOn ℝ ∞ A' U' → ContDiffOn ℝ ∞ (transitionPotential e ψ k A') U
  gaugeTransform_isTransition : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s}, e.IsSmoothOn U →
    ContDiffOn ℝ ∞ g U → (∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) →
    IsTransition e U e U id (fun x => (1, 1, g x)) ∧
      ∀ A : GaugePotential r s, transitionPotential e id (fun x => (1, 1, g x)) A = gaugeTransform e g A

end MonopoleEquations
