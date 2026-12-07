import MonopoleEquations.BubbleTreeModels.FibredBundleSection
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {A B G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [Group G]
def prodRepresentation (a : G →* (A ≃L[ℝ] A)) (b : G →* (B ≃L[ℝ] B)) : G →* ((A × B) ≃L[ℝ] (A × B)) where
  toFun g := (a g).prodCongr (b g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl
end

structure EquivariantKernelBundle (X Y G Λ H : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H]
    [NormedSpace ℝ H] where
  extensionAction : G →* (Λ ≃L[ℝ] Λ)
  targetAction : G →* (H ≃L[ℝ] H)
  kernelOperator : ℝ → X → Λ →L[ℝ] H
  perturbation : ℝ → X → Λ →L[ℝ] Y
  innerProduct : ℝ → Λ →L[ℝ] Λ →L[ℝ] ℝ
  domain : Set (ℝ × X)
  radius : ℝ

namespace EquivariantKernelBundle
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)
def fieldEquation (t : ℝ) (z : X × Λ) : Y × H := (𝒢.fieldEquation t z.1 - Θ.perturbation t z.1 z.2, Θ.kernelOperator t z.1 z.2)
def toGaugeSystem : ParametrizedGaugeSystem (X × Λ) (Y × H) L L' G where
  action t g z := (𝒢.action t g z.1, Θ.extensionAction g z.2)
  configurationAction := prodRepresentation 𝒢.configurationAction Θ.extensionAction
  equationAction := prodRepresentation 𝒢.equationAction Θ.targetAction
  gaugeFixingAction := 𝒢.gaugeFixingAction
  expMap := 𝒢.expMap
  fieldEquation := Θ.fieldEquation 𝒢
  gaugeFixing t z := 𝒢.gaugeFixing t z.1 ∘L ContinuousLinearMap.fst ℝ X Λ
  domain := {w | (w.1, w.2.1) ∈ Θ.domain ∧ Θ.innerProduct w.1 w.2.2 w.2.2 < Θ.radius ^ 2 ∧
    Function.Surjective (fderiv ℝ (Θ.fieldEquation 𝒢 w.1) w.2)}
structure IsSmoothEquivariantSurjectiveFiniteKernel (r : ℕ) : Prop where
  radius_pos : 0 < Θ.radius
  isOpen_domain : IsOpen Θ.domain
  domain_subset : Θ.domain ⊆ 𝒢.domain
  action_mem_domain : ∀ t x g, (t, x) ∈ Θ.domain → (t, 𝒢.action t g x) ∈ Θ.domain
  actions_eq_one_of_actsTrivially : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1 ∧ Θ.targetAction g = 1
  contDiff_extensionAction_expMap : ContDiff ℝ ∞ fun ξ => (Θ.extensionAction (𝒢.expMap ξ) : Λ →L[ℝ] Λ)
  contDiff_targetAction_expMap : ContDiff ℝ ∞ fun ξ => (Θ.targetAction (𝒢.expMap ξ) : H →L[ℝ] H)
  contDiffOn_kernelOperator : ContDiffOn ℝ ∞ (fun z : ℝ × X => Θ.kernelOperator z.1 z.2) Θ.domain
  contDiffOn_perturbation : ContDiffOn ℝ ∞ (fun z : ℝ × X => Θ.perturbation z.1 z.2) Θ.domain
  contDiff_innerProduct : ContDiff ℝ ∞ Θ.innerProduct
  innerProduct_comm : ∀ t ξ η, Θ.innerProduct t ξ η = Θ.innerProduct t η ξ
  innerProduct_self_pos : ∀ t ξ, ξ ≠ 0 → 0 < Θ.innerProduct t ξ ξ
  innerProduct_map_action : ∀ t g ξ η, Θ.innerProduct t (Θ.extensionAction g ξ) (Θ.extensionAction g η) = Θ.innerProduct t ξ η
  kernelOperator_equivariant : ∀ t x g ξ, (t, x) ∈ Θ.domain → Θ.kernelOperator t (𝒢.action t g x) (Θ.extensionAction g ξ) = Θ.targetAction g (Θ.kernelOperator t x ξ)
  perturbation_equivariant : ∀ t x g ξ, (t, x) ∈ Θ.domain → Θ.perturbation t (𝒢.action t g x) (Θ.extensionAction g ξ) = 𝒢.equationAction g (Θ.perturbation t x ξ)
  surjective_kernelOperator_and_finrank_ker : ∀ t x, (t, x) ∈ Θ.domain → Function.Surjective (Θ.kernelOperator t x) ∧ FiniteDimensional ℝ (Θ.kernelOperator t x).ker ∧
    Module.finrank ℝ (Θ.kernelOperator t x).ker = r
  isFiniteRankLimit_perturbation_and_fderiv : ∀ t x ξ, (t, x) ∈ Θ.domain → IsFiniteRankLimit (Θ.perturbation t x) ∧ IsFiniteRankLimit (fderiv ℝ (fun y => Θ.perturbation t y ξ) x) ∧
    IsFiniteRankLimit (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x)
def IsOrthonormalKernelFrame {r : ℕ} (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) : Prop :=
  φ.range = (Θ.kernelOperator t x).ker ∧ ∀ a b, Θ.innerProduct t (φ a) (φ b) = ⟪a, b⟫
def frameCoordinates {r : ℕ} (t : ℝ) (φ : RealCoordinateSpace r →L[ℝ] Λ) : Λ →L[ℝ] RealCoordinateSpace r :=
  ∑ a, (Θ.innerProduct t (φ (EuclideanSpace.single a 1))).smulRight (EuclideanSpace.single a (1 : ℝ))
def referenceOperator {r : ℕ} (S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) :
    (X × Λ) →L[ℝ] ((Y × H) × L') × RealCoordinateSpace r :=
  (((ContinuousLinearMap.fst ℝ Y L' ∘L ContinuousLinearMap.fst ℝ _ _ ∘L S ∘L ContinuousLinearMap.fst ℝ X Λ).prod
      (Θ.kernelOperator t x ∘L ContinuousLinearMap.snd ℝ X Λ)).prod
    (ContinuousLinearMap.snd ℝ Y L' ∘L ContinuousLinearMap.fst ℝ _ _ ∘L S ∘L ContinuousLinearMap.fst ℝ X Λ)).prod
    (Θ.frameCoordinates t φ ∘L ContinuousLinearMap.snd ℝ X Λ)
structure IsFramedChart {r n : ℕ} (c : ℝ × X × Λ) (W : Set (ℝ × X × Λ)) (V : Set (ℝ × RealCoordinateSpace n))
    (ψ : ℝ × RealCoordinateSpace n → X × Λ) (fr : ℝ × RealCoordinateSpace n → RealCoordinateSpace r →L[ℝ] Λ) : Prop where
  isLiftedChart : (Θ.toGaugeSystem 𝒢).IsLiftedChart V ψ
  center_mem : (c.1, 0) ∈ V ∧ ψ (c.1, 0) = c.2
  mem_slice : ∀ v ∈ V, (v.1, ψ v) ∈ W ∧ 𝒢.gaugeFixing c.1 c.2.1 ((ψ v).1 - c.2.1) = 0
  contDiffOn_frame : ContDiffOn ℝ ∞ fr V
  isOrthonormalKernelFrame : ∀ v ∈ V, Θ.IsOrthonormalKernelFrame v.1 (ψ v).1 (fr v)
def IsPositivelyOriented {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X × Λ)
    (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ) : Prop :=
  ∀ v ∈ V, (Θ.toGaugeSystem 𝒢).orientationSign (fun _ => Θ.referenceOperator (R v.1) v.1 (ψ v).1 (fr v)) v.1 (ψ v) (ParametrizedGaugeSystem.fibreFderiv ψ v) = 1
structure IsThickenedModel {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (D : Set (ℝ × X × Λ))
    (W : ℝ × X × Λ → Set (ℝ × X × Λ)) (K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet) (cen : K.chartIndexType → ℝ × X × Λ)
    (ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ) (fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ) : Prop where
  center_mem : ∀ i, cen i ∈ D
  framedChart : ∀ i, Θ.IsFramedChart 𝒢 (cen i) (W (cen i)) (K.chart i).target (ψ i) (fr i)
  framedChart_pos : ∀ i, Θ.IsPositivelyOriented 𝒢 R (K.chart i).target (ψ i) (fr i)
  chart_symm_eq : ∀ i, ∀ v ∈ (K.chart i).target, ((K.chart i).symm v).1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (v.1, ψ i v)
  time_eq : ∀ y z, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace z → K.time y = z.1
  frame_localSection_eq : ∀ i, ∀ v ∈ (K.chart i).target, fr i v (K.localSection i ((K.chart i).symm v)) = (ψ i v).2
  transition_eq : ∀ i j, ∀ v ∈ (K.chart i).target, ∀ w ∈ (K.chart j).target, ∀ g, w.1 = v.1 →
    ψ i v = (Θ.toGaugeSystem 𝒢).action v.1 g (ψ j w) →
    (Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L fr j w = fr i v ∘L K.transition i j ((K.chart i).symm v)
end EquivariantKernelBundle
open ParametrizedGaugeSystem EquivariantKernelBundle

def ExistsLiftedChartInSlice : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (n : ℕ) (z₀ : ℝ × X), z₀ ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation z₀.1 z₀.2) →
  (0 ≤ index (𝒢.deformationOperator z₀.1 z₀.2) ∧ (index (𝒢.deformationOperator z₀.1 z₀.2) = n →
    ∃ v₀ : RealCoordinateSpace n →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z₀.1 z₀.2 v₀ ∧ 𝒢.gaugeFixing z₀.1 z₀.2 ∘L v₀ = 0)) ∧
  ∀ v₀ : RealCoordinateSpace n →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z₀.1 z₀.2 v₀ → 𝒢.gaugeFixing z₀.1 z₀.2 ∘L v₀ = 0 → ∀ N₀ ∈ 𝓝 z₀,
  ∃ V ψ, 𝒢.IsLiftedChart V ψ ∧ (z₀.1, 0) ∈ V ∧ ψ (z₀.1, 0) = z₀.2 ∧ fibreFderiv ψ (z₀.1, 0) = v₀ ∧
    ∀ v ∈ V, (v.1, ψ v) ∈ N₀ ∧ Function.Surjective (𝒢.linearizedEquation v.1 (ψ v)) ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (ψ v - z₀.2) = 0

def IsLiftedChartOfOpenSubset : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (n : ℕ) (V V' : Set (ℝ × RealCoordinateSpace n)) (ψ : ℝ × RealCoordinateSpace n → X), 𝒢.IsLiftedChart V ψ →
  IsOpen V' → V' ⊆ V → 𝒢.IsLiftedChart V' ψ

def ConstantReferenceSignProperties : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (r : ℕ) (S : X →L[ℝ] (Y × L') × RealCoordinateSpace r) (t : ℝ) (x : X), (t, x) ∈ 𝒢.zeroSet →
  Function.Surjective (𝒢.linearizedEquation t x) → S.IsInvertible → IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S) →
  index (𝒢.deformationOperator t x) = r ∧ ∀ v : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit t x v →
  (∃ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 ∧ P ∘L 𝒢.infinitesimalAction t x = 0) ∧
  (∀ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 → P ∘L 𝒢.infinitesimalAction t x = 0 → ((𝒢.deformationOperator t x).prod P).IsInvertible ∧
    𝒢.orientationSign (fun _ => S) t x v = relativeSign S ((𝒢.deformationOperator t x).prod P)) ∧
  (∀ S' : X →L[ℝ] (Y × L') × RealCoordinateSpace r, S'.IsInvertible → IsFiniteRankLimit (S' - S) →
    𝒢.orientationSign (fun _ => S') t x v = relativeSign S' S * 𝒢.orientationSign (fun _ => S) t x v) ∧
  (∀ (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (η : RealCoordinateSpace r →L[ℝ] L), A.det ≠ 0 → 𝒢.IsKernelBasisModOrbit t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) ∧
    𝒢.orientationSign (fun _ => S) t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) =
      𝒢.orientationSign (fun _ => S) t x v * (if 0 < A.det then 1 else -1)) ∧
  (∀ g, 𝒢.IsKernelBasisModOrbit t (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) ∧
    𝒢.orientationSign (fun _ => conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace r))) S) t
      (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) = 𝒢.orientationSign (fun _ => S) t x v) ∧
  (∀ᶠ w : ((ℝ × X) × (RealCoordinateSpace r →L[ℝ] X)) × (X →L[ℝ] (Y × L') × RealCoordinateSpace r) in 𝓝 (((t, x), v), S),
    w.1.1 ∈ 𝒢.zeroSet → 𝒢.IsKernelBasisModOrbit w.1.1.1 w.1.1.2 w.1.2 → IsFiniteRankLimit ((𝒢.deformationOperator w.1.1.1 w.1.1.2).prod (0 : X →L[ℝ] RealCoordinateSpace r) - w.2) →
    𝒢.orientationSign (fun _ => w.2) w.1.1.1 w.1.1.2 w.1.2 = 𝒢.orientationSign (fun _ => S) t x v)

def OrbitZeroSetCompactnessCriterion : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  SecondCountableTopology X → (∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) →
  T2Space 𝒢.orbitZeroSet ∧ SecondCountableTopology 𝒢.orbitZeroSet ∧ LocallyCompactSpace 𝒢.orbitZeroSet ∧
  TopologicalSpace.MetrizableSpace 𝒢.orbitZeroSet ∧ ∀ A : Set 𝒢.orbitZeroSet,
    (∀ y : ℕ → 𝒢.orbitZeroSet, (∀ n, y n ∈ A) → ∃ (φ : ℕ → ℕ) (z : ℕ → ℝ × X) (z₀ : ℝ × X), StrictMono φ ∧
      (∀ n, (y (φ n)).1 = 𝒢.toOrbitSpace (z n)) ∧ z₀ ∈ 𝒢.domain ∧ Tendsto z atTop (𝓝 z₀)) → IsCompact (closure A)

def ThickeningIsAdmissible : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  (Θ.toGaugeSystem 𝒢).IsAdmissible ∧
  (∀ w ∈ (Θ.toGaugeSystem 𝒢).domain, index ((Θ.toGaugeSystem 𝒢).deformationOperator w.1 w.2) = index (𝒢.deformationOperator w.1 w.2.1) + r ∧
    Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation w.1 w.2)) ∧
  (∀ t x, (t, x) ∈ Θ.domain → Function.Surjective (𝒢.linearizedEquation t x) → (t, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) ∧
  ∀ t x, (t, x) ∈ Θ.domain → (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, 0) = (𝒢.infinitesimalAction t x).prod 0 ∧ ∀ v η, (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0) (v, η) =
    (𝒢.linearizedEquation t x v - Θ.perturbation t x η, Θ.kernelOperator t x η)

def OrthonormalFrameProperties : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  (∀ z₀ ∈ Θ.domain, ∃ (N : Set (ℝ × X)) (φ : ℝ × X → RealCoordinateSpace r →L[ℝ] Λ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ Θ.domain ∧
    ContDiffOn ℝ ∞ φ N ∧ ∀ z ∈ N, Θ.IsOrthonormalKernelFrame z.1 z.2 (φ z)) ∧
  (∀ t x (φ : RealCoordinateSpace r →L[ℝ] Λ), (t, x) ∈ Θ.domain → Θ.IsOrthonormalKernelFrame t x φ → Θ.frameCoordinates t φ ∘L φ = 1 ∧
    (∀ ξ, Θ.kernelOperator t x ξ = 0 → φ (Θ.frameCoordinates t φ ξ) = ξ ∧ ‖Θ.frameCoordinates t φ ξ‖ ^ 2 = Θ.innerProduct t ξ ξ) ∧
    ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).IsInvertible ∧
    (∀ g, Θ.IsOrthonormalKernelFrame t (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) ∧
      Θ.frameCoordinates t ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) ∘L (Θ.extensionAction g : Λ →L[ℝ] Λ) = Θ.frameCoordinates t φ) ∧
    (∀ k ∈ unitary (StandardInnerSpaceEnd r), Θ.IsOrthonormalKernelFrame t x (φ ∘L k) ∧ Θ.frameCoordinates t (φ ∘L k) = star k ∘L Θ.frameCoordinates t φ) ∧
    ∀ φ' : RealCoordinateSpace r →L[ℝ] Λ, Θ.IsOrthonormalKernelFrame t x φ' → Θ.frameCoordinates t φ ∘L φ' ∈ unitary (StandardInnerSpaceEnd r) ∧
      φ' = φ ∘L (Θ.frameCoordinates t φ ∘L φ')) ∧
  (ContDiff ℝ ∞ fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2) ∧
  ∀ (z : ℕ → ℝ × X) (ξ : ℕ → Λ) (z₀ : ℝ × X) (C : ℝ), z₀ ∈ Θ.domain → Tendsto z atTop (𝓝 z₀) →
    (∀ n, Θ.kernelOperator (z n).1 (z n).2 (ξ n) = 0 ∧ Θ.innerProduct (z n).1 (ξ n) (ξ n) ≤ C) →
    ∃ (φ : ℕ → ℕ) (ξ₀ : Λ), StrictMono φ ∧ Tendsto (ξ ∘ φ) atTop (𝓝 ξ₀)

def ThickenedReferenceOperatorProperties : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R →
  ∀ t x (φ : RealCoordinateSpace r →L[ℝ] Λ), (t, x) ∈ Θ.domain → Θ.IsOrthonormalKernelFrame t x φ →
  (Θ.referenceOperator (R t) t x φ).IsInvertible ∧
  (∀ ξ, IsFiniteRankLimit (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ)).prod (0 : (X × Λ) →L[ℝ] RealCoordinateSpace r) - Θ.referenceOperator (R t) t x φ)) ∧
  (∀ k ∈ unitary (StandardInnerSpaceEnd r), IsFiniteRankLimit (Θ.referenceOperator (R t) t x (φ ∘L k) - Θ.referenceOperator (R t) t x φ) ∧
    relativeSign (Θ.referenceOperator (R t) t x (φ ∘L k)) (Θ.referenceOperator (R t) t x φ) = if 0 < k.det then 1 else -1) ∧
  (∀ g, relativeSign (Θ.referenceOperator (R t) t (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ))
    (conjugate ((Θ.toGaugeSystem 𝒢).configurationAction g) ((((Θ.toGaugeSystem 𝒢).equationAction g).prodCongr ((Θ.toGaugeSystem 𝒢).gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace r)))
      (Θ.referenceOperator (R t) t x φ)) = 1) ∧
  ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.referenceOperator (R p.1.1) p.1.1 p.1.2 p.2)
    (Θ.domain ×ˢ univ) ((t, x), φ) ∧
  ((𝒢.deformationOperator t x).IsInvertible → ∀ A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, A.det ≠ 0 →
    relativeSign (Θ.referenceOperator (R t) t x φ) (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L ContinuousLinearMap.snd ℝ X Λ)) =
      relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) * (if 0 < A.det then 1 else -1))

def ExistsFramedChart : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ c ∈ (Θ.toGaugeSystem 𝒢).zeroSet, ∀ W ∈ 𝓝 c,
  (0 ≤ index (𝒢.deformationOperator c.1 c.2.1) + r ∧ ∀ n : ℕ, index (𝒢.deformationOperator c.1 c.2.1) + r = n →
    ∃ (V : Set (ℝ × RealCoordinateSpace n)) (ψ : ℝ × RealCoordinateSpace n → X × Λ) (fr : ℝ × RealCoordinateSpace n → RealCoordinateSpace r →L[ℝ] Λ),
      Θ.IsFramedChart 𝒢 c W V ψ fr) ∧
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R → 0 < r →
    ∃ (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X × Λ) (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ),
      Θ.IsFramedChart 𝒢 c W V ψ fr ∧ Θ.IsPositivelyOriented 𝒢 R V ψ fr

def PositiveFramedChartsCompatible : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R →
  ∀ (w : ℝ × X × Λ) (g : G) (v v' : RealCoordinateSpace r →L[ℝ] X × Λ) (φ φ' : RealCoordinateSpace r →L[ℝ] Λ) (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (η : RealCoordinateSpace r →L[ℝ] L), w ∈ (Θ.toGaugeSystem 𝒢).zeroSet → (Θ.toGaugeSystem 𝒢).IsKernelBasisModOrbit w.1 w.2 v →
    (Θ.toGaugeSystem 𝒢).IsKernelBasisModOrbit w.1 ((Θ.toGaugeSystem 𝒢).action w.1 g w.2) v' → Θ.IsOrthonormalKernelFrame w.1 w.2.1 φ →
    Θ.IsOrthonormalKernelFrame w.1 (𝒢.action w.1 g w.2.1) φ' → A.det ≠ 0 →
    v' ∘L A = ((Θ.toGaugeSystem 𝒢).configurationAction g : X × Λ →L[ℝ] X × Λ) ∘L v +
      (Θ.toGaugeSystem 𝒢).infinitesimalAction w.1 ((Θ.toGaugeSystem 𝒢).action w.1 g w.2) ∘L η →
    (Θ.toGaugeSystem 𝒢).orientationSign (fun _ => Θ.referenceOperator (R w.1) w.1 w.2.1 φ) w.1 w.2 v = 1 →
    (Θ.toGaugeSystem 𝒢).orientationSign (fun _ => Θ.referenceOperator (R w.1) w.1 (𝒢.action w.1 g w.2.1) φ') w.1
      ((Θ.toGaugeSystem 𝒢).action w.1 g w.2) v' = 1 →
    0 < A.det * (Θ.frameCoordinates w.1 φ' ∘L (Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ).det

def ExistsFibredBundleSectionOfThickening : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R → 0 < r →
  ∀ (D : Set (ℝ × X × Λ)) (W : ℝ × X × Λ → Set (ℝ × X × Λ)), D ⊆ (Θ.toGaugeSystem 𝒢).zeroSet → (∀ c ∈ D, W c ∈ 𝓝 c) →
  (∀ w ∈ (Θ.toGaugeSystem 𝒢).zeroSet, ∃ g, (w.1, (Θ.toGaugeSystem 𝒢).action w.1 g w.2) ∈ D) →
  ∃ (K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet) (cen : K.chartIndexType → ℝ × X × Λ) (ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ)
    (fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ), Θ.IsThickenedModel 𝒢 R D W K cen ψ fr

def SignedZeroCountOfThickening : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R →
  ∀ D W (K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet) cen ψ fr, Θ.IsThickenedModel 𝒢 R D W K cen ψ fr →
  (∀ y w, w ∈ (Θ.toGaugeSystem 𝒢).zeroSet → y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → ‖K.localSection (K.chartIndexAt y) y‖ ^ 2 = Θ.innerProduct w.1 w.2.2 w.2.2) ∧
  (∀ i, ∀ v ∈ (K.chart i).target, (ψ i v).2 = 0 → 𝒢.fieldEquation v.1 (ψ i v).1 = 0 ∧
    (K.sliceDetFDeriv i ((K.chart i).symm v) ≠ 0 ↔ (𝒢.deformationOperator v.1 (ψ i v).1).IsInvertible) ∧
    ((𝒢.deformationOperator v.1 (ψ i v).1).IsInvertible → (SignType.sign (K.sliceDetFDeriv i ((K.chart i).symm v)) : ℤ) =
      relativeSign (R v.1) ((𝒢.deformationOperator v.1 (ψ i v).1).prod 0))) ∧
  ∀ (a : ℝ) (S : Finset X), (∀ x ∈ S, (a, x) ∈ Θ.domain ∧ 𝒢.fieldEquation a x = 0 ∧ (𝒢.deformationOperator a x).IsInvertible) →
    (∀ x ∈ S, ∀ x' ∈ S, ∀ g, x' = 𝒢.action a g x → x' = x) →
    (∀ x, (a, x) ∈ Θ.domain → 𝒢.fieldEquation a x = 0 → ∃ g, 𝒢.action a g x ∈ S) →
    K.IsRegularSlice a ∧ K.signedZeroCount a = ∑ x ∈ S, relativeSign (R a) ((𝒢.deformationOperator a x).prod 0)

end MonopoleEquations
