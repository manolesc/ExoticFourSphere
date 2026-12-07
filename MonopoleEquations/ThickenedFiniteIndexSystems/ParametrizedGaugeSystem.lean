import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

structure ParametrizedGaugeSystem (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] where
  action : ℝ → G → X → X
  configurationAction : G →* (X ≃L[ℝ] X)
  equationAction : G →* (Y ≃L[ℝ] Y)
  gaugeFixingAction : G →* (L' ≃L[ℝ] L')
  expMap : L → G
  fieldEquation : ℝ → X → Y
  gaugeFixing : ℝ → X → X →L[ℝ] L'
  domain : Set (ℝ × X)

namespace ParametrizedGaugeSystem
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)
def infinitesimalAction (t : ℝ) (x : X) : L →L[ℝ] X := fderiv ℝ (fun ξ => 𝒢.action t (𝒢.expMap ξ) x) 0
def linearizedEquation (t : ℝ) (x : X) : X →L[ℝ] Y := fderiv ℝ (𝒢.fieldEquation t) x
def deformationOperator (t : ℝ) (x : X) : X →L[ℝ] Y × L' := (𝒢.linearizedEquation t x).prod (𝒢.gaugeFixing t x)
def ActsTrivially (g : G) : Prop := (∀ t x, 𝒢.action t g x = x) ∧ 𝒢.equationAction g = 1 ∧ 𝒢.gaugeFixingAction g = 1
structure IsAdmissible : Prop where
  act_one : ∀ t x, 𝒢.action t 1 x = x
  act_mul : ∀ t g h x, 𝒢.action t (g * h) x = 𝒢.action t g (𝒢.action t h x)
  act_sub_act : ∀ t g x y, 𝒢.action t g x - 𝒢.action t g y = 𝒢.configurationAction g (x - y)
  contDiff_act_zero : ∀ g, ContDiff ℝ ∞ fun t => 𝒢.action t g 0
  exp_zero : 𝒢.expMap 0 = 1
  contDiff_act_exp : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2
  contDiff_equationAction_exp : ContDiff ℝ ∞ fun ξ => (𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y)
  isOpen_domain : IsOpen 𝒢.domain
  act_mem_domain : ∀ t x g, (t, x) ∈ 𝒢.domain → (t, 𝒢.action t g x) ∈ 𝒢.domain
  contDiffOn_equation : ContDiffOn ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) 𝒢.domain
  equation_act : ∀ t x g, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x)
  continuousOn_gaugeFixing : ContinuousOn (fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2) 𝒢.domain
  gaugeFixing_act : ∀ t x g v, (t, x) ∈ 𝒢.domain → 𝒢.gaugeFixing t (𝒢.action t g x) (𝒢.configurationAction g v) = 𝒢.gaugeFixingAction g (𝒢.gaugeFixing t x v)
  isInvertible_gaugeFixing_comp_infinitesimalAction : ∀ t x, (t, x) ∈ 𝒢.domain → (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible
  isFiniteIndex_deformationOperator : ∀ t x, (t, x) ∈ 𝒢.domain → IsFiniteIndex (𝒢.deformationOperator t x)
  actsTrivially_of_act_eq_self : ∀ t x g, (t, x) ∈ 𝒢.domain → 𝒢.action t g x = x → 𝒢.ActsTrivially g
  exists_subseq_eq_mul_exp_of_tendsto_act : ∀ (z : ℕ → ℝ × X) (g : ℕ → G) (z₀ : ℝ × X) (y : X), z₀ ∈ 𝒢.domain → Tendsto z atTop (𝓝 z₀) →
    Tendsto (fun n => 𝒢.action (z n).1 (g n) (z n).2) atTop (𝓝 y) →
    ∃ (φ : ℕ → ℕ) (g₀ : G) (ξ : ℕ → L), StrictMono φ ∧ Tendsto ξ atTop (𝓝 0) ∧
      ∀ n, g (φ n) = g₀ * 𝒢.expMap (ξ n)
def OrbitSpace : Type := Quot fun z z' : ℝ × X => z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2
instance instTopologicalSpaceOrbitSpace : TopologicalSpace 𝒢.OrbitSpace := inferInstanceAs (TopologicalSpace (Quot _))
def toOrbitSpace (z : ℝ × X) : 𝒢.OrbitSpace := Quot.mk _ z
def zeroSet : Set (ℝ × X) := {z | z ∈ 𝒢.domain ∧ 𝒢.fieldEquation z.1 z.2 = 0}
def orbitZeroSet : Set 𝒢.OrbitSpace := 𝒢.toOrbitSpace '' 𝒢.zeroSet
structure InvariantOrientation (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) : Prop where
  continuousOn : ContinuousOn R (Prod.fst '' 𝒢.domain)
  isInvertible_and_isFiniteRankLimit_sub : ∀ t x, (t, x) ∈ 𝒢.domain → (R t).IsInvertible ∧ IsFiniteRankLimit ((𝒢.deformationOperator t x).prod 0 - R t)
  relativeSign_conjugate_eq_one : ∀ t x g, (t, x) ∈ 𝒢.domain → relativeSign (R t)
    (conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace r))) (R t)) = 1
def IsKernelBasisModOrbit {r : ℕ} (t : ℝ) (x : X) (v : RealCoordinateSpace r →L[ℝ] X) : Prop :=
  Function.Injective (v.coprod (𝒢.infinitesimalAction t x)) ∧ (v.coprod (𝒢.infinitesimalAction t x)).range = (𝒢.linearizedEquation t x).ker
open Classical in
def orientationSign {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (t : ℝ) (x : X) (v : RealCoordinateSpace r →L[ℝ] X) : ℤ :=
  if ∀ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 → P ∘L 𝒢.infinitesimalAction t x = 0 → relativeSign (R t) ((𝒢.deformationOperator t x).prod P) = 1 then 1 else -1
def fibreFderiv {r : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (ψ : ℝ × RealCoordinateSpace r → A) (v : ℝ × RealCoordinateSpace r) :
    RealCoordinateSpace r →L[ℝ] A := fderiv ℝ (fun u => ψ (v.1, u)) v.2
structure IsLiftedChart {r : ℕ} (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X) : Prop where
  isOpen : IsOpen V
  contDiffOn : ContDiffOn ℝ ∞ ψ V
  mem_zeroSet : ∀ v ∈ V, (v.1, ψ v) ∈ 𝒢.zeroSet
  injOn_toOrbitSpace : InjOn (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) V
  exists_isOpen_image_eq_inter : ∀ O ⊆ V, IsOpen O → ∃ O', IsOpen O' ∧ (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) '' O = O' ∩ 𝒢.orbitZeroSet
  isBasis_fibreDeriv : ∀ v ∈ V, 𝒢.IsKernelBasisModOrbit v.1 (ψ v) (fibreFderiv ψ v)
structure IsLocalSlice (z₀ : ℝ × X) (N : Set (ℝ × X)) (ξ : ℝ × X → L) (s : ℝ × X → X) : Prop where
  isOpen : IsOpen N
  basepoint_mem : z₀ ∈ N
  subset_domain : N ⊆ 𝒢.domain
  contDiffOn_generator : ContDiffOn ℝ ∞ ξ N
  contDiffOn_slicePoint : ContDiffOn ℝ ∞ s N
  slice_decomposition : ∀ z ∈ N, (z.1, s z) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (s z - z₀.2) = 0 ∧ 𝒢.action z.1 (𝒢.expMap (ξ z)) (s z) = z.2
  generator_eq_zero_and_eq_of_gaugeFixed : ∀ z ∈ N, 𝒢.gaugeFixing z₀.1 z₀.2 (z.2 - z₀.2) = 0 → ξ z = 0 ∧ s z = z.2
  triv_of_gaugeFixed_of_act_gaugeFixed : ∀ t x g, (t, x) ∈ N → (t, 𝒢.action t g x) ∈ N → 𝒢.gaugeFixing z₀.1 z₀.2 (x - z₀.2) = 0 →
    𝒢.gaugeFixing z₀.1 z₀.2 (𝒢.action t g x - z₀.2) = 0 → 𝒢.ActsTrivially g
  isInvertible_convexComb_comp_infinitesimalAction : ∀ z ∈ N, ∀ θ ∈ Icc (0 : ℝ) 1,
    (((1 - θ) • 𝒢.gaugeFixing z₀.1 z₀.2 + θ • 𝒢.gaugeFixing z.1 z.2) ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible
end ParametrizedGaugeSystem
open ParametrizedGaugeSystem

def HasLocalSlices : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ z₀ ∈ 𝒢.domain, ∀ N₀ ∈ 𝓝 z₀, ∃ N ξ s, N ⊆ N₀ ∧ 𝒢.IsLocalSlice z₀ N ξ s
def OrbitDirectionsEquivariant : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  (ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.infinitesimalAction z.1 z.2) ∧
  (ContDiff ℝ ∞ fun ξ => (𝒢.configurationAction (𝒢.expMap ξ) : X →L[ℝ] X)) ∧
  (∀ g, ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.action z.1 g z.2) ∧
  ContinuousOn (fun z : ℝ × X => 𝒢.deformationOperator z.1 z.2) 𝒢.domain ∧ ∀ t x, (t, x) ∈ 𝒢.domain →
  (𝒢.fieldEquation t x = 0 → 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0) ∧ ∀ g,
    (𝒢.infinitesimalAction t (𝒢.action t g x)).range = ((𝒢.configurationAction g : X →L[ℝ] X) ∘L 𝒢.infinitesimalAction t x).range ∧
    𝒢.deformationOperator t (𝒢.action t g x) = conjugate (𝒢.configurationAction g) ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)) (𝒢.deformationOperator t x)
def OrbitMapOpenSeparated : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  IsOpenMap 𝒢.toOrbitSpace ∧ Continuous 𝒢.toOrbitSpace ∧
  (∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2) ∧
  T2Space (𝒢.toOrbitSpace '' 𝒢.domain) ∧ (SecondCountableTopology X → SecondCountableTopology 𝒢.OrbitSpace) ∧
  ∃ τ : 𝒢.OrbitSpace → ℝ, Continuous τ ∧ ∀ z, τ (𝒢.toOrbitSpace z) = z.1
def BasisSignWellDefined : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (r : ℕ) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r), 𝒢.InvariantOrientation r R →
  ∀ t x, (t, x) ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation t x) →
  (∃ v : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit t x v) ∧ ∀ v : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit t x v →
  (∃ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 ∧ P ∘L 𝒢.infinitesimalAction t x = 0) ∧
  (∀ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 → P ∘L 𝒢.infinitesimalAction t x = 0 → ((𝒢.deformationOperator t x).prod P).IsInvertible ∧
    𝒢.orientationSign R t x v = relativeSign (R t) ((𝒢.deformationOperator t x).prod P)) ∧
  (∀ (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (η : RealCoordinateSpace r →L[ℝ] L), A.det ≠ 0 → 𝒢.IsKernelBasisModOrbit t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) ∧
    𝒢.orientationSign R t x (v ∘L A + 𝒢.infinitesimalAction t x ∘L η) = 𝒢.orientationSign R t x v * (if 0 < A.det then 1 else -1)) ∧
  (∀ g, 𝒢.IsKernelBasisModOrbit t (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) ∧
    𝒢.orientationSign R t (𝒢.action t g x) ((𝒢.configurationAction g : X →L[ℝ] X) ∘L v) = 𝒢.orientationSign R t x v) ∧
  (∀ᶠ w : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) in 𝓝 ((t, x), v), w.1 ∈ 𝒢.zeroSet → 𝒢.IsKernelBasisModOrbit w.1.1 w.1.2 w.2 →
    Function.Surjective (𝒢.linearizedEquation w.1.1 w.1.2) ∧ 𝒢.orientationSign R w.1.1 w.1.2 w.2 = 𝒢.orientationSign R t x v)
def HasLiftedCharts : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (r : ℕ) (z₀ : ℝ × X), z₀ ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation z₀.1 z₀.2) →
  ∀ v₀ : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z₀.1 z₀.2 v₀ → 𝒢.gaugeFixing z₀.1 z₀.2 ∘L v₀ = 0 → ∀ N₀ ∈ 𝓝 z₀,
  ∃ V ψ, 𝒢.IsLiftedChart V ψ ∧ (z₀.1, 0) ∈ V ∧ ψ (z₀.1, 0) = z₀.2 ∧ fibreFderiv ψ (z₀.1, 0) = v₀ ∧
    ∀ v ∈ V, (v.1, ψ v) ∈ N₀ ∧ Function.Surjective (𝒢.linearizedEquation v.1 (ψ v))
def LiftedChartTransitionsSmooth : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (r : ℕ) (V V' : Set (ℝ × RealCoordinateSpace r)) (ψ ψ' : ℝ × RealCoordinateSpace r → X), 𝒢.IsLiftedChart V ψ →
  𝒢.IsLiftedChart V' ψ' → ∃ τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r,
    IsOpen {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} ∧
    ContDiffOn ℝ ∞ τ {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} ∧
    ∀ v ∈ V, (∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) →
      τ v ∈ V' ∧ (τ v).1 = v.1 ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v) ∧
      (fibreFderiv (fun w => (τ w).2) v).det ≠ 0 ∧
      ∃ (g₀ : G) (ξ ξ' : ℝ × RealCoordinateSpace r → L) (η : RealCoordinateSpace r →L[ℝ] L), ContDiffAt ℝ ∞ ξ v ∧ ContDiffAt ℝ ∞ ξ' v ∧
        ξ v = 0 ∧ ξ' v = 0 ∧
        (∀ᶠ w in 𝓝 v, ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξ' w) * (𝒢.expMap (ξ w))⁻¹ * g₀) (ψ w)) ∧
        fibreFderiv ψ' (τ v) ∘L fibreFderiv (fun w => (τ w).2) v =
          (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L fibreFderiv ψ v + 𝒢.infinitesimalAction v.1 (ψ' (τ v)) ∘L η
end MonopoleEquations
