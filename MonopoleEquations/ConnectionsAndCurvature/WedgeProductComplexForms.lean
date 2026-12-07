import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def complexAntilinearPart (I : W →L[ℝ] W) : CotangentTensor W →L[ℝ] CotangentTensor W :=
  piLpCLM fun i => (1 / 2 : ℝ) • (piLpProj W i - ∑ j, selfDualFormCoeff 0 i j • (I ∘L piLpProj W j))

def selfDualMinusAntiSelfDual (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    CotangentTensor (CotangentTensor W) →L[ℝ] CotangentTensor (CotangentTensor W) := selfDualToTwoTensor W ∘L selfDualComponents W - antiSelfDualInclusion W ∘L antiSelfDualComponents W

def wedgePairing (a b : CotangentTensor (CotangentTensor W)) : ℝ := ⟪selfDualComponents W a, selfDualComponents W b⟫ - ⟪antiSelfDualComponents W a, antiSelfDualComponents W b⟫

def extDerivOneForm (e : Frame) (Γ : Connection W) (α : RealFourSpace → CotangentTensor W) (x : RealFourSpace) : CotangentTensor (CotangentTensor W) :=
  antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) α x)

def wedgeOneForm (v : RealFourSpace) (α : CotangentTensor W) : CotangentTensor (CotangentTensor W) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => v i • α j - v j • α i

def IsClosedTwoFormOn (e : Frame) (Γ : Connection W) (U : Set RealFourSpace) (b : RealFourSpace → CotangentTensor (CotangentTensor W)) : Prop :=
  ContDiffOn ℝ ∞ b U ∧ (∀ x ∈ U, ∀ i j, b x j i = -b x i j) ∧ ∀ x ∈ U, ∀ i j k,
    covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) b x i j k + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) b x j k i + covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) b x k i j = 0

def IsTypeOneOne (b : CotangentTensor (CotangentTensor W)) : Prop := selfDualComponents W b 1 = 0 ∧ selfDualComponents W b 2 = 0
end

def dcForm (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace := complexStructure (covariantDeriv e (0 : Connection ℝ) f x)
def ddcForm (e : Frame) (f : RealFourSpace → ℝ) : RealFourSpace → CotangentTensor (CotangentTensor ℝ) := extDerivOneForm e 0 (dcForm e f)

def standardSymplecticForm : CotangentTensor (CotangentTensor ℝ) := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => selfDualFormCoeff 0 i j

def Frame.connectionFormICurvature (e : Frame) : RealFourSpace → CotangentTensor (CotangentTensor ℝ) := extDerivOneForm e 0 e.connectionFormICoeff

structure WedgeProductIdentities : Prop where
  wedgePairing_eq_inner_selfDualMinusAntiSelfDual : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a b : CotangentTensor (CotangentTensor W)),
    (∀ i j, a j i = -a i j) → wedgePairing a b = ⟪a, selfDualMinusAntiSelfDual W b⟫ ∧ wedgePairing a b = wedgePairing b a ∧
      ((∀ i j, b j i = -b i j) → |wedgePairing a b| ≤ ‖a‖ * ‖b‖)
  wedgePairing_typeOneOne_identities : ∀ (v w : RealFourSpace) (b : CotangentTensor (CotangentTensor ℝ)), IsTypeOneOne (wedgeOneForm v (complexStructure v)) ∧
    wedgePairing (wedgeOneForm v (complexStructure w)) standardSymplecticForm = 2 * ⟪v, w⟫ ∧ wedgePairing (wedgeOneForm v (complexStructure v)) (wedgeOneForm v (complexStructure v)) = 0 ∧
    wedgePairing standardSymplecticForm standardSymplecticForm = 4 ∧ wedgePairing b standardSymplecticForm = 2 * selfDualComponents ℝ b 0 ∧
    (IsTypeOneOne b → wedgePairing (wedgeOneForm v (complexStructure w)) b = wedgePairing (wedgeOneForm w (complexStructure v)) b)
  divergence_selfDualMinusAntiSelfDual_eq_zero : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {b : RealFourSpace → CotangentTensor (CotangentTensor W)}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → IsClosedTwoFormOn e Γ U b →
    ∀ x ∈ U, divergence e (Γ.cotangentTensor e) (fun y => selfDualMinusAntiSelfDual W (b y)) x = 0
  extDeriv_extDeriv_eq_zero : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {α : RealFourSpace → CotangentTensor W} {f : RealFourSpace → W}, e.IsSmoothOn U →
    (ContDiffOn ℝ ∞ α U → IsClosedTwoFormOn e 0 U (extDerivOneForm e 0 α)) ∧
    (ContDiffOn ℝ ∞ f U → ∀ x ∈ U, extDerivOneForm e 0 (covariantDeriv e 0 f) x = 0)
  wedgePairing_extDerivOneForm_eq_divergence : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {α : RealFourSpace → CotangentTensor W} {b : RealFourSpace → CotangentTensor (CotangentTensor W)}, e.IsSmoothOn U → Γ.IsMetricOn U →
    ContDiffOn ℝ ∞ α U → IsClosedTwoFormOn e Γ U b → ∀ x ∈ U, wedgePairing (extDerivOneForm e Γ α x) (b x) =
      2 * divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪α y, selfDualMinusAntiSelfDual W (b y) i⟫) x
  extDerivOneForm_smul : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {χ : RealFourSpace → ℝ} {α : RealFourSpace → CotangentTensor W} {x}, DifferentiableAt ℝ χ x → DifferentiableAt ℝ α x →
    extDerivOneForm e Γ (fun y => χ y • α y) x = χ x • extDerivOneForm e Γ α x + wedgeOneForm (covariantDeriv e (0 : Connection ℝ) χ x) (α x)
  ddcForm_and_curvature_of_parallelComplexStructure : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → e.HasParallelComplexStructureOn U →
    IsClosedTwoFormOn e 0 U (fun _ => standardSymplecticForm) ∧ IsClosedTwoFormOn e 0 U e.connectionFormICurvature ∧
    (∀ x ∈ U, IsTypeOneOne (e.connectionFormICurvature x) ∧ selfDualComponents ℝ (e.connectionFormICurvature x) 0 = -e.scalarCurvature x / 4 ∧
      wedgePairing (e.connectionFormICurvature x) (e.connectionFormICurvature x) = e.scalarCurvature x ^ 2 / 16 -
        (∑ j, ∑ k, (e.contractedCurvature x j k - if j = k then e.scalarCurvature x / 4 else 0) ^ 2) / 4) ∧
    ∀ f, ContDiffOn ℝ ∞ f U → IsClosedTwoFormOn e 0 U (ddcForm e f) ∧ ∀ x ∈ U, IsTypeOneOne (ddcForm e f x) ∧
      wedgePairing (ddcForm e f x) standardSymplecticForm = 2 * divCovariantDeriv e (0 : Connection ℝ) f x ∧
      ∀ F : ℝ → ℝ, ContDiffAt ℝ 2 F (f x) → ddcForm e (fun y => F (f y)) x = deriv F (f x) • ddcForm e f x +
        deriv (deriv F) (f x) • wedgeOneForm (covariantDeriv e (0 : Connection ℝ) f x) (dcForm e f x)
  scalarCurvature_conformalRescale_exp : ∀ {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}, e.IsSmoothOn U → ContDiffOn ℝ ∞ f U → ∀ x ∈ U,
    (e.conformalRescale fun y => Real.exp (f y)).scalarCurvature x = Real.exp (2 * f x) *
      (e.scalarCurvature x + 6 * divCovariantDeriv e (0 : Connection ℝ) f x - 6 * ‖covariantDeriv e (0 : Connection ℝ) f x‖ ^ 2)

end MonopoleEquations
