import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def leftRightMulCLM (p q : ℍ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun m => ∑ n, leftRightMulMatrix p q m n • piLpProj ℝ n
def selfDualTensorMap (q : ℍ) (κ : W →L[ℝ] W') : SelfDualTensor W →L[ℝ] SelfDualTensor W' :=
  piLpCLM fun a => ∑ b, conjImMatrix q a b • (κ ∘L piLpProj W b)
def cotangentTensorEntry (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i j : Fin 4) :
    CotangentTensor (CotangentTensor W) →L[ℝ] W := piLpProj W j ∘L piLpProj (CotangentTensor W) i
def antisymmetrize (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    CotangentTensor (CotangentTensor W) →L[ℝ] CotangentTensor (CotangentTensor W) := piLpCLM fun i => piLpCLM fun j => cotangentTensorEntry W i j - cotangentTensorEntry W j i
def selfDualComponents (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : CotangentTensor (CotangentTensor W) →L[ℝ] SelfDualTensor W :=
  piLpCLM ![cotangentTensorEntry W 0 1 + cotangentTensorEntry W 2 3, cotangentTensorEntry W 0 2 + cotangentTensorEntry W 3 1, cotangentTensorEntry W 0 3 + cotangentTensorEntry W 1 2]
def antiSelfDualComponents (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : CotangentTensor (CotangentTensor W) →L[ℝ] SelfDualTensor W :=
  piLpCLM ![cotangentTensorEntry W 0 1 - cotangentTensorEntry W 2 3, cotangentTensorEntry W 0 2 - cotangentTensorEntry W 3 1, cotangentTensorEntry W 0 3 - cotangentTensorEntry W 1 2]
abbrev OrthogonalSum (W W' : Type) := WithLp 2 (W × W')
def orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W) (g : A →L[ℝ] W') :
    A →L[ℝ] OrthogonalSum W W' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L f.prod g
def orthogonalSumFst (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : OrthogonalSum W W' →L[ℝ] W := WithLp.fstL 2 ℝ W W'
def orthogonalSumSnd (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : OrthogonalSum W W' →L[ℝ] W' := WithLp.sndL 2 ℝ W W'

namespace Frame
def selfDualConnectionForm (e : Frame) (x : RealFourSpace) (i : Fin 4) : ℍ :=
  ∑ j, ∑ k, (e.connectionCoeff i j k x / 4) • (quaternionBasis k * star (quaternionBasis j))
def antiSelfDualConnectionForm (e : Frame) (x : RealFourSpace) (i : Fin 4) : ℍ :=
  -∑ j, ∑ k, (e.connectionCoeff i j k x / 4) • (star (quaternionBasis j) * quaternionBasis k)
def curvatureAsTensor (e : Frame) (x : RealFourSpace) : CotangentTensor (CotangentTensor (CotangentTensor RealFourSpace)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => WithLp.toLp 2 fun k => WithLp.toLp 2 fun l =>
    e.curvatureTensor x i j k l
def curvatureSelfDualBlock (e : Frame) (x : RealFourSpace) (a b : Fin 3) : ℝ := selfDualComponents ℝ (selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a) b
def curvatureAntiSelfDualBlock (e : Frame) (x : RealFourSpace) (a b : Fin 3) : ℝ := antiSelfDualComponents ℝ (antiSelfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a) b
def curvatureMixedBlock (e : Frame) (x : RealFourSpace) (a b : Fin 3) : ℝ := antiSelfDualComponents ℝ (selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a) b
end Frame

namespace Connection
def imaginaryTensor (Γ : Connection W) (sp : RealFourSpace → Fin 4 → ℍ) : Connection (SelfDualTensor W) := fun x i =>
  piLpCLM fun a => Γ x i ∘L piLpProj W a + ∑ b, imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a • piLpProj W b
def selfDualTensor (Γ : Connection W) (e : Frame) : Connection (SelfDualTensor W) := Γ.imaginaryTensor e.selfDualConnectionForm
def antiSelfDualTensor (Γ : Connection W) (e : Frame) : Connection (SelfDualTensor W) := Γ.imaginaryTensor e.antiSelfDualConnectionForm
def orthogonalSum (Γ : Connection W) (Γ' : Connection W') : Connection (OrthogonalSum W W') := fun x i =>
  orthogonalSumProd (Γ x i ∘L orthogonalSumFst W W') (Γ' x i ∘L orthogonalSumSnd W W')
end Connection

def codiffSelfDualSymbol (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) :
    CotangentTensor W →L[ℝ] OrthogonalSum W (SelfDualTensor W) :=
  orthogonalSumProd (-piLpProj W i) (piLpCLM fun a => -∑ j, imCoords (quaternionBasis i * star (quaternionBasis j)) a • piLpProj W j)
def codiffSelfDualSymbolAdjoint (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) :
    OrthogonalSum W (SelfDualTensor W) →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => -(if i = j then orthogonalSumFst W (SelfDualTensor W) else 0) +
    ∑ a, quaternionCoords (imaginaryUnits a * quaternionBasis i) j • (piLpProj W a ∘L orthogonalSumSnd W (SelfDualTensor W))
def codiffAntiSelfDualSymbol (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) :
    CotangentTensor W →L[ℝ] OrthogonalSum W (SelfDualTensor W) :=
  orthogonalSumProd (-piLpProj W i) (piLpCLM fun a => ∑ j, imCoords (star (quaternionBasis i) * quaternionBasis j) a • piLpProj W j)
def codiffAntiSelfDualSymbolAdjoint (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) :
    OrthogonalSum W (SelfDualTensor W) →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => -(if i = j then orthogonalSumFst W (SelfDualTensor W) else 0) +
    ∑ a, quaternionCoords (quaternionBasis i * imaginaryUnits a) j • (piLpProj W a ∘L orthogonalSumSnd W (SelfDualTensor W))
def selfDualToTwoTensor (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : SelfDualTensor W →L[ℝ] CotangentTensor (CotangentTensor W) :=
  piLpCLM fun i => piLpCLM fun j => ∑ a, (-imCoords (quaternionBasis i * star (quaternionBasis j)) a / 2) • piLpProj W a
def antiSelfDualInclusion (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : SelfDualTensor W →L[ℝ] CotangentTensor (CotangentTensor W) :=
  piLpCLM fun i => piLpCLM fun j => ∑ a, (imCoords (star (quaternionBasis i) * quaternionBasis j) a / 2) • piLpProj W a
def codiffSelfDualOperator (e : Frame) (Γ : Connection W) (a : RealFourSpace → CotangentTensor W) : RealFourSpace → OrthogonalSum W (SelfDualTensor W) :=
  covariantFirstOrderOperator e (Γ.cotangentTensor e) (codiffSelfDualSymbol W) a
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev GaugePotential (r s : ℕ) := RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)
def adjointConnection (A : GaugePotential r s) : Connection (InfinitesimalGaugeAlgebra r s) := fun x i => InfinitesimalGaugeAlgebra.bracket (A x i)
def fieldStrength (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, e.structureCoeff i j k x • A x k
def selfDualFieldStrength (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) := selfDualComponents _ (fieldStrength e A x)
def antiSelfDualFieldStrength (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) := antiSelfDualComponents _ (fieldStrength e A x)
def topologicalChargeDensity (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) : ℝ :=
  ∑ a, ∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then (selfDualComponents _ F a α) ^ 2 - (antiSelfDualComponents _ F a α) ^ 2 else 0
def gaugeTransform (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) : GaugePotential r s := fun x =>
  WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x))
def pullbackPotential (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) : GaugePotential r s := fun x =>
  pullbackTensorMap (O x) (ContinuousLinearMap.id ℝ _) (A (ψ x))
def frameComponents {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (α : RealFourSpace → (RealFourSpace →L[ℝ] W)) (x : RealFourSpace) : CotangentTensor W := WithLp.toLp 2 fun i => α x (e.basisVector i x)

abbrev SpinGaugeMonoid (r s : ℕ) : Type := ℍ × ℍ × GaugeAmbientAlgebra r s

namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def gaugeConnection (A : GaugePotential r s) : Connection V := fun x i => P.infinitesimalAction (A x i)
def positiveSpinorConnection (e : Frame) (A : GaugePotential r s) : Connection V := fun x i => P.quaternionMul (e.selfDualConnectionForm x i) + P.infinitesimalAction (A x i)
def negativeSpinorConnection (e : Frame) (A : GaugePotential r s) : Connection V := fun x i => P.quaternionMul (e.antiSelfDualConnectionForm x i) + P.infinitesimalAction (A x i)
def symbol (i : Fin 4) : V →L[ℝ] V := P.quaternionMul (star (quaternionBasis i))
def adjointSymbol (i : Fin 4) : V →L[ℝ] V := P.quaternionMul (quaternionBasis i)
def chiralOperator (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) : RealFourSpace → V := covariantFirstOrderOperator e (P.positiveSpinorConnection e A) P.symbol Φ
def chiralOperatorAdjoint (e : Frame) (A : GaugePotential r s) (Ψ : RealFourSpace → V) : RealFourSpace → V := -covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol Ψ
def scaledMomentMap (t : GaugeFactor r s → ℝ) (v w : V) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  WithLp.toLp 2 fun a => InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a v w)
def curvatureResidual (t : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  selfDualFieldStrength e A x - P.scaledMomentMap t (Φ x) (Φ x)
structure IsSolutionOn (t : GaugeFactor r s → ℝ) (e : Frame) (U : Set RealFourSpace) (η : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s))
    (A : GaugePotential r s) (Φ : RealFourSpace → V) : Prop where
  contDiffOn_potential : ContDiffOn ℝ ∞ A U
  contDiffOn_section : ContDiffOn ℝ ∞ Φ U
  curvatureResidual_eq : ∀ x ∈ U, P.curvatureResidual t e A Φ x = η x
  chiralOperator_eq_zero : ∀ x ∈ U, P.chiralOperator e A Φ x = 0
def positiveAction (k : SpinGaugeMonoid r s) : V →L[ℝ] V := P.quaternionMul k.1 * P.groupAction k.2.2
def negativeAction (k : SpinGaugeMonoid r s) : V →L[ℝ] V := P.quaternionMul k.2.1 * P.groupAction k.2.2
def infinitesimalActionDual (v w : V) : InfinitesimalGaugeAlgebra r s := WithLp.toLp 2 fun α => ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v, w⟫
def infinitesimalGaugeAction (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) (x : RealFourSpace) :
    OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V := WithLp.toLp 2 (-covariantDeriv e (adjointConnection A) ξ x, P.infinitesimalAction (ξ x) (Φ x))
def zerothOrderDeformation (t : GaugeFactor r s → ℝ) (Φ : V) (u : OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) :
    OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
  WithLp.toLp 2 (WithLp.toLp 2 (-P.infinitesimalActionDual Φ u.snd, -(2 : ℝ) • P.scaledMomentMap t Φ u.snd),
    ∑ i, P.symbol i (P.infinitesimalAction (u.fst i) Φ))
def deformationOperator (t : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V)
    (u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (x : RealFourSpace) : OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
  WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) (fun y => (u y).fst) x, P.chiralOperator e A (fun y => (u y).snd) x) +
    P.zerothOrderDeformation t (Φ x) (u x)
def IsIneffectiveCentral (z : SpinGaugeMonoid r s) : Prop :=
  z ∈ unitary (SpinGaugeMonoid r s) ∧ (∀ k, z * k = k * z) ∧ leftRightMulCLM z.1 z.2.1 = 1 ∧ P.positiveAction z = 1 ∧ P.negativeAction z = 1
end QuaternionicRepresentation

def SpinGaugeMonoid.frameChange (k : RealFourSpace → SpinGaugeMonoid r s) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star (k x).1) (star (k x).2.1)
def SpinGaugeMonoid.gaugePart (k : RealFourSpace → SpinGaugeMonoid r s) (x : RealFourSpace) : GaugeAmbientAlgebra r s := (k x).2.2
structure IsTransition (e : Frame) (U : Set RealFourSpace) (e' : Frame) (U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace)
    (k : RealFourSpace → SpinGaugeMonoid r s) : Prop where
  isLocalIsometry : e.IsLocalIsometry U e' U' ψ (SpinGaugeMonoid.frameChange k)
  contDiffOn : ContDiffOn ℝ ∞ k U
  mem_unitary : ∀ x ∈ U, k x ∈ unitary (SpinGaugeMonoid r s)
def transitionPotential (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A' : GaugePotential r s) : GaugePotential r s :=
  gaugeTransform e (SpinGaugeMonoid.gaugePart k) (pullbackPotential A' ψ (SpinGaugeMonoid.frameChange k))

end MonopoleEquations
