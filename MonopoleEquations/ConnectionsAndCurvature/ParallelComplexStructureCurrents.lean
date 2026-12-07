import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def selfDualFormCoeff (a : Fin 3) (i j : Fin 4) : ℝ := -imCoords (quaternionBasis i * star (quaternionBasis j)) a

def Frame.HasParallelComplexStructureOn (e : Frame) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∀ i, (e.selfDualConnectionForm x i).imJ = 0 ∧ (e.selfDualConnectionForm x i).imK = 0

def complexStructure (v : RealFourSpace) : RealFourSpace := leftRightMulCLM (imaginaryUnits 0) 1 v

def Frame.connectionFormICoeff (e : Frame) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 fun i => (e.selfDualConnectionForm x i).imI
def Frame.connectionFormJKPart (e : Frame) (x : RealFourSpace) : CotangentTensor ℍ := WithLp.toLp 2 fun i => e.selfDualConnectionForm x i - e.connectionFormICoeff x i • imaginaryUnits 0

def Frame.scaledComplexGradient (e : Frame) (c : ℝ) (f : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace := (-c) • complexStructure (covariantDeriv e (0 : Connection ℝ) f x)

def Frame.twistSelfDualCurvature (e : Frame) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) : SelfDualTensor ℝ :=
  selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x))

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)

def twistedConnection (e : Frame) (A : GaugePotential r s) (θ : RealFourSpace → RealFourSpace) : Connection V := fun x i =>
  (e.connectionFormICoeff x i + θ x i) • P.quaternionMul (imaginaryUnits 0) + P.infinitesimalAction (A x i)

def selfDualQuadraticForm (a : Fin 3) (B : CotangentTensor V) : ℝ := ∑ i, ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (B j), B i⟫

def selfDualCurrent (a : Fin 3) (B : CotangentTensor V) (v : V) : RealFourSpace :=
  WithLp.toLp 2 fun i => ∑ j, selfDualFormCoeff a i j * ⟪P.quaternionMul (imaginaryUnits a) (B j), v⟫

def currentDivergenceError (a : Fin 3) (κ : CotangentTensor ℍ) (B : CotangentTensor V) (v : V) : ℝ :=
  ∑ i, ∑ b, imCoords (κ i * imaginaryUnits a - imaginaryUnits a * κ i) b * ∑ j, selfDualFormCoeff b i j * ⟪P.quaternionMul (imaginaryUnits a) (B j), v⟫

def antiholomorphicPartNormSq (B : CotangentTensor V) : ℝ := ‖B 0 - P.quaternionMul (imaginaryUnits 0) (B 1)‖ ^ 2 + ‖B 2 - P.quaternionMul (imaginaryUnits 0) (B 3)‖ ^ 2

structure IsConformallyRescaledSolutionOn (t : GaugeFactor r s → ℝ) (f : RealFourSpace → ℝ) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s)
    (Ψ : RealFourSpace → V) : Prop where
  contDiffOn_potential : ContDiffOn ℝ ∞ A U
  contDiffOn_section : ContDiffOn ℝ ∞ Ψ U
  fieldStrength_eq : ∀ x ∈ U, selfDualFieldStrength e A x = P.scaledMomentMap t (Ψ x) (Ψ x)
  chiralOperator_eq : ∀ x ∈ U, P.chiralOperator e A Ψ x = (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x)

structure IsVariableCouplingSolutionOn (t : GaugeFactor r s → ℝ) (T : RealFourSpace → ℝ) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s)
    (Φ : RealFourSpace → V) : Prop where
  contDiffOn_potential : ContDiffOn ℝ ∞ A U
  contDiffOn_section : ContDiffOn ℝ ∞ Φ U
  fieldStrength_eq : ∀ x ∈ U, selfDualFieldStrength e A x = T x • P.scaledMomentMap t (Φ x) (Φ x)
  chiralOperator_eq_zero : ∀ x ∈ U, P.chiralOperator e A Φ x = 0
end QuaternionicRepresentation

structure ParallelComplexStructureIdentities : Prop where
  isParallelComplexStructure_iff : ∀ (e : Frame) (U : Set RealFourSpace), e.HasParallelComplexStructureOn U ↔ IsParallel e U e.torsionFreeMetricConnection e.torsionFreeMetricConnection fun _ => leftRightMulCLM (imaginaryUnits 0) 1
  curvatureSelfDualBlock_eq : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → e.HasParallelComplexStructureOn U → ∀ x ∈ U,
    (∀ a b, e.curvatureSelfDualBlock x a b = if a = 0 ∧ b = 0 then -e.scalarCurvature x / 2 else 0) ∧
    (∀ i j, (e.selfDualCurvatureQuaternion x i j).imJ = 0 ∧ (e.selfDualCurvatureQuaternion x i j).imK = 0 ∧ (e.selfDualCurvatureQuaternion x i j).imI =
      antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => WithLp.toLp 2 fun i => (e.selfDualConnectionForm y i).imI) x) i j) ∧
    e.selfDualCurvatureQuaternion x 0 1 + e.selfDualCurvatureQuaternion x 2 3 = (-e.scalarCurvature x / 4) • imaginaryUnits 0 ∧ e.selfDualCurvatureQuaternion x 0 2 + e.selfDualCurvatureQuaternion x 3 1 = 0 ∧
    e.selfDualCurvatureQuaternion x 0 3 + e.selfDualCurvatureQuaternion x 1 2 = 0
  selfDualPart_d_complexGrad_eq : ∀ {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}, e.IsSmoothOn U → e.HasParallelComplexStructureOn U → ContDiffOn ℝ ∞ f U →
    ∀ x ∈ U, ∀ a, selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => complexStructure (covariantDeriv e (0 : Connection ℝ) f y)) x)) a =
      if a = 0 then divCovariantDeriv e (0 : Connection ℝ) f x else 0
  hasParallelComplexStructureOn_of_isTransition : ∀ {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ} {k : RealFourSpace → SpinGaugeMonoid r s}, IsTransition e U e' U' ψ k →
    (∀ x ∈ U, ((k x).1.imJ = 0 ∧ (k x).1.imK = 0) ∨ ((k x).1.re = 0 ∧ (k x).1.imI = 0)) →
    e'.HasParallelComplexStructureOn U' → e.HasParallelComplexStructureOn U

structure SelfDualCurrentIdentities : Prop where
  algebraic_identities : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (B : CotangentTensor V) (v : V), P.IsQuaternionicUnitary → ‖principalSymbol P.symbol B‖ ^ 2 = ‖B‖ ^ 2 - ∑ a, P.selfDualQuadraticForm a B ∧
    ‖B‖ ^ 2 - P.selfDualQuadraticForm 0 B = P.antiholomorphicPartNormSq B ∧ (∀ a, ‖P.selfDualCurrent a B v‖ ≤ ‖B‖ * ‖v‖) ∧
    (∀ i, ∑ a, P.selfDualCurrent a B v i = ⟪B i, v⟫ - ⟪principalSymbol P.symbol B, P.symbol i v⟫) ∧
    (∀ a κ, |P.currentDivergenceError a κ B v| ≤ 8 * ‖κ‖ * ‖B‖ * ‖v‖) ∧
    ∀ κ : CotangentTensor ℍ, ‖∑ i, P.symbol i (P.quaternionMul (κ i) v)‖ ≤ 2 * ‖κ‖ * ‖v‖
  twistedConnection_isMetricOn_and_curvature : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ θ U → (P.twistedConnection e A θ).IsMetricOn U ∧
    ∀ x ∈ U, ∀ a, selfDualCurvature e (P.twistedConnection e A θ) x a = P.infinitesimalAction (selfDualFieldStrength e A x a) + e.twistSelfDualCurvature θ x a • P.quaternionMul (imaginaryUnits 0)
  twistSelfDualCurvature_of_hasParallelComplexStructureOn : ∀ {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ), e.IsSmoothOn U → e.HasParallelComplexStructureOn U →
    ContDiffOn ℝ ∞ f U → ∀ x ∈ U, e.connectionFormJKPart x = 0 ∧ ∀ a, e.twistSelfDualCurvature (e.scaledComplexGradient c f) x a =
      if a = 0 then -e.scalarCurvature x / 4 - c * divCovariantDeriv e (0 : Connection ℝ) f x else 0
  firstOrderOperator_twistedConnection_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) (x), P.IsQuaternionicUnitary →
    (∀ θ, covariantFirstOrderOperator e (P.twistedConnection e A θ) P.symbol Ψ x =
      P.chiralOperator e A Ψ x + ∑ i, P.symbol i (P.quaternionMul (θ x i • imaginaryUnits 0 - e.connectionFormJKPart x i) (Ψ x))) ∧
    ∀ c f, ∑ i, P.symbol i (P.quaternionMul (e.scaledComplexGradient c f x i • imaginaryUnits 0) (Ψ x)) = (-c) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x)
  divergence_selfDualCurrent_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {θ : RealFourSpace → RealFourSpace} {Ψ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ θ U → ContDiffOn ℝ ∞ Ψ U → ∀ x ∈ U,
    divergence e (0 : Connection ℝ) (fun y => P.selfDualCurrent 0 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) x =
      P.selfDualQuadraticForm 0 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) + ⟪selfDualFieldStrength e A x 0, P.momentMap (Ψ x) 0⟫ - e.twistSelfDualCurvature θ x 0 * ‖Ψ x‖ ^ 2 +
      P.currentDivergenceError 0 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) ∧
    divergence e (0 : Connection ℝ) (fun y => P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ y) (Ψ y)) x =
      P.selfDualQuadraticForm 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) + P.selfDualQuadraticForm 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) +
      ⟪selfDualFieldStrength e A x 1, P.momentMap (Ψ x) 1⟫ + ⟪selfDualFieldStrength e A x 2, P.momentMap (Ψ x) 2⟫ +
      P.currentDivergenceError 1 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      P.currentDivergenceError 2 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
      2 * ⟪complexStructure (θ x), P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A θ) Ψ x) (Ψ x)⟫
  divergence_exp_mul_selfDualCurrent_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {f : RealFourSpace → ℝ} {Ψ : RealFourSpace → V} (c : ℝ), P.IsQuaternionicUnitary →
    e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ Ψ U → ∀ x ∈ U,
    divergence e (0 : Connection ℝ) (fun y => Real.exp (-2 * c * f y) •
      (P.selfDualCurrent 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y) +
        P.selfDualCurrent 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ y) (Ψ y))) x = Real.exp (-2 * c * f x) *
      (P.selfDualQuadraticForm 1 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) + P.selfDualQuadraticForm 2 (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) +
      ⟪selfDualFieldStrength e A x 1, P.momentMap (Ψ x) 1⟫ + ⟪selfDualFieldStrength e A x 2, P.momentMap (Ψ x) 2⟫ +
      P.currentDivergenceError 1 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x) +
      P.currentDivergenceError 2 (e.connectionFormJKPart x) (covariantDeriv e (P.twistedConnection e A (e.scaledComplexGradient c f)) Ψ x) (Ψ x))

structure VariableCouplingIdentities : Prop where
  isVariableCouplingSolutionOn_mul_iff_conformalRescale : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {t}
    {e : Frame} {U : Set RealFourSpace} {φ T : RealFourSpace → ℝ} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) →
    (P.IsVariableCouplingSolutionOn t (fun y => T y * φ y) e U A Φ ↔
      P.IsVariableCouplingSolutionOn t T (e.conformalRescale φ) U (fun y => φ y • A y) fun y => φ y ^ (3 / 2 : ℝ) • Φ y)
  isVariableCouplingSolutionOn_one_iff : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (t)
    (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (Φ : RealFourSpace → V),
    P.IsVariableCouplingSolutionOn t (fun _ => 1) e U A Φ ↔ P.IsSolutionOn t e U 0 A Φ
  isConformallyRescaledSolutionOn_iff : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {t}
    {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {A : GaugePotential r s} {Ψ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ f U → (P.IsConformallyRescaledSolutionOn t f e U A Ψ ↔
      P.IsSolutionOn t (e.conformalRescale fun y => Real.exp (f y / 2)) U 0 (fun y => Real.exp (f y / 2) • A y)
        fun y => Real.exp (f y / 2) • Ψ y)
  divCovariantDeriv_norm_sq_eq : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {t}
    {e : Frame} {U : Set RealFourSpace} {T : RealFourSpace → ℝ} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    P.IsVariableCouplingSolutionOn t T e U A Φ → ∀ x ∈ U, divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖Φ y‖ ^ 2) x =
      2 * ‖covariantDeriv e (P.positiveSpinorConnection e A) Φ x‖ ^ 2 + e.scalarCurvature x / 2 * ‖Φ x‖ ^ 2 + 2 * T x * P.weightedMomentMapNormSq t (Φ x)

def IntegralCutoffMulDivergenceEq : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
    (G : OrthonormalFrameMetric 𝒜) {Ω : Set X} {η : X → ℝ} {w : 𝒜.LocalFamily RealFourSpace}, IsOpen Ω →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η → tsupport η ⊆ Ω → (∀ a, ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver Ω a)) →
    (∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, w a x = pullbackTensorMap (G.transitionRotation a b x) 1 (w b (𝒜.transition a b x))) →
  G.integral (fun a x => 𝒜.localize η a x * divergence (G.frame a) (0 : Connection ℝ) (w a) x) =
    -G.integral fun a x => ⟪covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x, w a x⟫

def ExistsConformalCompatibleMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B), P.IsQuaternionicUnitary →
  (∀ φ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ p, 0 < φ p) → ∃ M' : CompatibleMetric B,
    (∀ a, M'.frame a = (M.frame a).conformalRescale (𝒜.localize φ a)) ∧
    (∀ f : X → ℝ, ∫ p, f p ∂M'.frameGeometry.frameVolumeMeasure = ∫ p, f p * (φ p ^ 4)⁻¹ ∂M.frameGeometry.frameVolumeMeasure) ∧
    (∀ A, M.IsConnection A ↔ M'.IsConnection fun a y => 𝒜.localize φ a y • A a y) ∧
    ∀ A, M.IsConnection A → ∀ f, M'.topologicalCharge f (fun a y => 𝒜.localize φ a y • A a y) = M.topologicalCharge f A) ∧
  ∀ φ : ℝ × X → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ φ → (∀ z, 0 < φ z) →
    ∃ N : ℝ → CompatibleMetric B, CompatibleMetric.IsSmoothFamily N ∧
      ∀ τ a, (N τ).frame a = (M.frame a).conformalRescale (𝒜.localize (fun p => φ (τ, p)) a)

end MonopoleEquations
