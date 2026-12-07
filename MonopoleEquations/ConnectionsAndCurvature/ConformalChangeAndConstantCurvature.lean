import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

def toQuaternion (y : RealFourSpace) : ℍ := quaternionMk (y 0) (y 1) (y 2) (y 3)

def ofQuaternion (p : ℍ) : RealFourSpace := WithLp.toLp 2 (quaternionCoords p)

def Frame.conformalRescale (e : Frame) (φ : RealFourSpace → ℝ) : Frame := fun x => φ x • e x

def Frame.stereographicSphere : Frame := Frame.flat.conformalRescale fun y => (1 + ‖y‖ ^ 2) / 2

def Frame.HasConstSectionalCurvature (e : Frame) (U : Set RealFourSpace) (K : ℝ) : Prop := ∀ x ∈ U, ∀ i j k l,
  e.curvatureTensor x i j k l = K * ((if j = k ∧ i = l then 1 else 0) - if i = k ∧ j = l then 1 else 0)

structure MetricConformalChange : Prop where
  isSmoothOn_conformalRescale : ∀ {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, 0 < φ x) → (e.conformalRescale φ).IsSmoothOn U
  directionalDeriv_conformalRescale : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (e : Frame) (φ : RealFourSpace → ℝ) (f : RealFourSpace → A) x i,
    (e.conformalRescale φ).directionalDeriv i f x = φ x • e.directionalDeriv i f x
  volumeDensity_conformalRescale : ∀ (e : Frame) (φ : RealFourSpace → ℝ) x, (e.conformalRescale φ).volumeDensity x = (φ x ^ 4)⁻¹ * e.volumeDensity x
  connectionCoeff_conformalRescale : ∀ {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, ∀ i j k,
    (e.conformalRescale φ).structureCoeff i j k x = φ x * e.structureCoeff i j k x + (if j = k then e.directionalDeriv i φ x else 0) -
      (if i = k then e.directionalDeriv j φ x else 0) ∧
    (e.conformalRescale φ).connectionCoeff i j k x = φ x * e.connectionCoeff i j k x + (if i = j then e.directionalDeriv k φ x else 0) -
      if i = k then e.directionalDeriv j φ x else 0
  curvatureTensor_conformalRescale : ∀ {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, ∀ i j k l,
    (e.conformalRescale φ).curvatureTensor x i j k l = φ x ^ 2 * e.curvatureTensor x i j k l +
      φ x * ((if j = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i l else 0) +
        (if i = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j k else 0) -
        (if i = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j l else 0) -
        (if j = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i k else 0)) -
      ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 *
        ((if j = k ∧ i = l then 1 else 0) - if i = k ∧ j = l then 1 else 0)
  scalarCurvature_conformalRescale : ∀ {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, (e.conformalRescale φ).scalarCurvature x = φ x ^ 2 * e.scalarCurvature x +
      6 * φ x * divCovariantDeriv e (0 : Connection ℝ) φ x - 12 * ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 ∧
    (∀ a b, (e.conformalRescale φ).curvatureSelfDualBlock x a b + (if a = b then (e.conformalRescale φ).scalarCurvature x / 6 else 0) =
      φ x ^ 2 * (e.curvatureSelfDualBlock x a b + if a = b then e.scalarCurvature x / 6 else 0)) ∧
    ∀ a b, (e.conformalRescale φ).curvatureAntiSelfDualBlock x a b + (if a = b then (e.conformalRescale φ).scalarCurvature x / 6 else 0) =
      φ x ^ 2 * (e.curvatureAntiSelfDualBlock x a b + if a = b then e.scalarCurvature x / 6 else 0)

structure GaugeConformalChange : Prop where
  connectionForm_conformalRescale : ∀ {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, ∀ i,
    (e.conformalRescale φ).selfDualConnectionForm x i = φ x • e.selfDualConnectionForm x i +
      ∑ k, (e.directionalDeriv k φ x / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k)) ∧
    (e.conformalRescale φ).antiSelfDualConnectionForm x i = φ x • e.antiSelfDualConnectionForm x i -
      ∑ k, (e.directionalDeriv k φ x / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)
  fieldStrength_conformalRescale : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {A : GaugePotential r s}, e.IsSmoothOn U →
    ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, DifferentiableAt ℝ A x →
    fieldStrength (e.conformalRescale φ) (fun y => φ y • A y) x = φ x ^ 2 • fieldStrength e A x
  chiralOperator_conformalRescale : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {A : GaugePotential r s} {Φ : RealFourSpace → V}, P.IsQuaternionicUnitary → e.IsSmoothOn U →
    ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U, DifferentiableAt ℝ Φ x →
    P.chiralOperator (e.conformalRescale φ) (fun y => φ y • A y) (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      φ x ^ (5 / 2 : ℝ) • P.chiralOperator e A Φ x ∧
    P.chiralOperatorAdjoint (e.conformalRescale φ) (fun y => φ y • A y) (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      φ x ^ (5 / 2 : ℝ) • P.chiralOperatorAdjoint e A Φ x
  antisymmetrize_divergence_conformalRescale : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {φ : RealFourSpace → ℝ} {Γ : Connection W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) → ∀ x ∈ U,
    (∀ a : RealFourSpace → CotangentTensor W, DifferentiableAt ℝ a x →
      antisymmetrize W (covariantDeriv (e.conformalRescale φ) (Connection.cotangentTensor (fun y => φ y • Γ y) (e.conformalRescale φ)) (fun y => φ y • a y) x) =
        φ x ^ 2 • antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x) ∧
      divergence (e.conformalRescale φ) (fun y => φ y • Γ y) (fun y => φ y ^ 3 • a y) x = φ x ^ 4 • divergence e Γ a x) ∧
    ∀ B : RealFourSpace → CotangentTensor (CotangentTensor W), DifferentiableAt ℝ B x → (∀ i j, B x j i = -B x i j) →
      divergence (e.conformalRescale φ) (Connection.cotangentTensor (fun y => φ y • Γ y) (e.conformalRescale φ)) (fun y => φ y ^ 2 • B y) x =
        φ x ^ 3 • divergence e (Γ.cotangentTensor e) B x
  conformalRescale_const : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {t}
    {e : Frame} {U : Set RealFourSpace} {η} {A : GaugePotential r s} {Φ : RealFourSpace → V} {c : ℝ}, P.IsQuaternionicUnitary → e.IsSmoothOn U → 0 < c →
    P.IsSolutionOn t e U η A Φ → P.IsSolutionOn t (e.conformalRescale fun _ => c) U (fun y => c ^ 2 • η y)
      (fun y => c • A y) fun y => c • Φ y
  comp_dilation : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} (z : RealFourSpace) {c : ℝ}, e.IsSmoothOn U → 0 < c →
    IsTransition (r := r) (s := s) (Frame.conformalRescale (fun x => e (z + c • x)) fun _ => c⁻¹)
      ((fun x => z + c • x) ⁻¹' U) e U (fun x => z + c • x) fun _ => 1

structure ConstantCurvatureModels : Prop where
  toQuaternion_ofQuaternion : (∀ p, toQuaternion (ofQuaternion p) = p) ∧ (∀ y, ofQuaternion (toQuaternion y) = y) ∧ (∀ y, ‖toQuaternion y‖ = ‖y‖) ∧
    (∀ p q y, toQuaternion (leftRightMulCLM p q y) = p * toQuaternion y * star q) ∧ ContDiff ℝ ∞ toQuaternion ∧ ContDiff ℝ ∞ ofQuaternion
  flat_hasConstSectionalCurvature_zero : Frame.flat.HasConstSectionalCurvature Set.univ 0
  stereographicSphere_hasConstSectionalCurvature_one : Frame.stereographicSphere.IsSmoothOn Set.univ ∧ Frame.stereographicSphere.HasConstSectionalCurvature Set.univ 1
  curvatures_of_hasConstSectionalCurvature : ∀ {e : Frame} {U : Set RealFourSpace} {K : ℝ}, e.HasConstSectionalCurvature U K → ∀ x ∈ U, e.scalarCurvature x = 12 * K ∧
    (∀ j k, e.contractedCurvature x j k = if j = k then 3 * K else 0) ∧
    (∀ a b, e.curvatureSelfDualBlock x a b = if a = b then -2 * K else 0) ∧
    (∀ a b, e.curvatureAntiSelfDualBlock x a b = if a = b then -2 * K else 0) ∧ ∀ a b, e.curvatureMixedBlock x a b = 0
  hasConstSectionalCurvature_of_isLocalIsometry : ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ O} {K : ℝ}, e.IsLocalIsometry U e' U' ψ O → e'.HasConstSectionalCurvature U' K →
    e.HasConstSectionalCurvature U K
  isTransition_inversion : ∀ {r s : ℕ} {g : RealFourSpace → GaugeAmbientAlgebra r s}, ContDiffOn ℝ ∞ g {0}ᶜ →
    (∀ y, y ≠ 0 → g y ∈ unitary (GaugeAmbientAlgebra r s)) →
    IsTransition Frame.stereographicSphere {0}ᶜ Frame.stereographicSphere Set.univ (fun y => ofQuaternion (-(toQuaternion y)⁻¹))
      fun y => (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), g y)

def posDefOperators : Set (RealFourSpace →L[ℝ] RealFourSpace) := {S | (∀ v w, ⟪S v, w⟫ = ⟪v, S w⟫) ∧ ∀ v, v ≠ 0 → 0 < ⟪S v, v⟫}

def ExistsSmoothInvSqrt : Prop := ∃ f : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace), ContDiffOn ℝ ∞ f posDefOperators ∧ f 1 = 1 ∧
  ∀ S ∈ posDefOperators, f S ∈ posDefOperators ∧ f S * S * f S = 1 ∧ (f S).IsInvertible ∧ 0 < (f S).det ∧
    ∀ S' ∈ posDefOperators, ∀ O : RealFourSpace →L[ℝ] RealFourSpace, O * S = S' * O → (∀ v, ‖O v‖ = ‖v‖) → O * f S = f S' * O

structure ClosedFormsExact : Prop where
  exact_oneForm_of_starConvex : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {e : Frame} {U : Set RealFourSpace} {z : RealFourSpace} {a : RealFourSpace → CotangentTensor W}, e.IsSmoothOn U → StarConvex ℝ z U →
    ContDiffOn ℝ ∞ a U → (∀ x ∈ U, antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = 0) →
    ∃ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, covariantDeriv e 0 f x = a x
  exact_twoForm_of_starConvex : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {e : Frame} {U : Set RealFourSpace} {z : RealFourSpace} {B : RealFourSpace → CotangentTensor (CotangentTensor W)}, e.IsSmoothOn U → StarConvex ℝ z U →
    ContDiffOn ℝ ∞ B U → (∀ x ∈ U, ∀ i j, B x j i = -B x i j) →
    (∀ x ∈ U, ∀ i j k, covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x i j k + covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x j k i +
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x k i j = 0) →
    ∃ a : RealFourSpace → CotangentTensor W, ContDiffOn ℝ ∞ a U ∧ ∀ x ∈ U, antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = B x
  exact_oneForm_of_punctured : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {e : Frame} {a : RealFourSpace → CotangentTensor W}, e.IsSmoothOn {0}ᶜ → ContDiffOn ℝ ∞ a {0}ᶜ →
    (∀ x, x ≠ 0 → antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = 0) →
    ∃ f : RealFourSpace → W, ContDiffOn ℝ ∞ f {0}ᶜ ∧ ∀ x, x ≠ 0 → covariantDeriv e 0 f x = a x

end MonopoleEquations
