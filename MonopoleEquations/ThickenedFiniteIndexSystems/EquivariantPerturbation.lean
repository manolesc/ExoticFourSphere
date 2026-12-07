import MonopoleEquations.BubbleTreeModels.FibredBundleSection
import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

def HasSmoothBumpFunction (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ β : X → ℝ, ContDiff ℝ ∞ β ∧ β 0 = 1 ∧ ∀ x, 1 ≤ ‖x‖ → β x = 0

namespace ParametrizedGaugeSystem
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

structure AdmitsCutoffPerturbation : Prop where
  hasSmoothBumpFunction : HasSmoothBumpFunction X
  isFiniteRankLimit_fderiv_equationAction : ∀ ξ y, IsFiniteRankLimit (fderiv ℝ (fun η => 𝒢.equationAction (𝒢.expMap η) y) ξ)
  exists_norm_equationAction_le : ∀ (z : ℕ → ℝ × X) (g : ℕ → G) (z₀ : ℝ × X) (C : ℝ), z₀ ∈ 𝒢.domain → Tendsto z atTop (𝓝 z₀) →
    (∀ n, ‖𝒢.action (z n).1 (g n) (z n).2‖ ≤ C) → ∃ C', ∀ n, ‖(𝒢.equationAction (g n)⁻¹ : Y →L[ℝ] Y)‖ ≤ C' ∧
      ‖(𝒢.equationAction (g n) : Y →L[ℝ] Y)‖ ≤ C'

def IsOpenInvariant (O : Set (ℝ × X)) : Prop := IsOpen O ∧ ∀ t x g, (t, x) ∈ O → (t, 𝒢.action t g x) ∈ O

def restrictDomain (O : Set (ℝ × X)) : ParametrizedGaugeSystem X Y L L' G := { 𝒢 with domain := 𝒢.domain ∩ O }

def withFieldEquation (F : ℝ → X → Y) (O : Set (ℝ × X)) : ParametrizedGaugeSystem X Y L L' G := { 𝒢 with fieldEquation := F, domain := O }

def linearPerturbationAt (t : ℝ) (σ : X → Y) (O : Set X) : ParametrizedGaugeSystem X Y L L' G :=
  { 𝒢 with action := fun _ => 𝒢.action t, fieldEquation := fun s x => 𝒢.fieldEquation t x + s • σ x, gaugeFixing := fun _ => 𝒢.gaugeFixing t,
           domain := univ ×ˢ O }

def reparametrize (β : ℝ → ℝ) : ParametrizedGaugeSystem X Y L L' G :=
  { 𝒢 with action := fun s => 𝒢.action (β s), fieldEquation := fun s => 𝒢.fieldEquation (β s), gaugeFixing := fun s => 𝒢.gaugeFixing (β s),
           domain := {z | (β z.1, z.2) ∈ 𝒢.domain} }

structure IsEquivariantPerturbation (O : Set (ℝ × X)) (σ : ℝ → X → Y) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun z : ℝ × X => σ z.1 z.2) O
  apply_action_eq : ∀ t x g, (t, x) ∈ O → σ t (𝒢.action t g x) = 𝒢.equationAction g (σ t x)
  isFiniteRankLimit_fderiv : ∀ t x, (t, x) ∈ O → IsFiniteRankLimit (fderiv ℝ (σ t) x)

def trivialThickening {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ) : ParametrizedGaugeSystem (X × RealCoordinateSpace N) Y L L' G where
  action t g x := (𝒢.action t g x.1, x.2)
  configurationAction :=
    { toFun := fun g => (𝒢.configurationAction g).prodCongr (.refl ℝ (RealCoordinateSpace N))
      map_one' := by ext x <;> (simp; rfl)
      map_mul' := fun g h => by ext x <;> (simp; rfl) }
  equationAction := 𝒢.equationAction
  gaugeFixingAction := 𝒢.gaugeFixingAction
  expMap := 𝒢.expMap
  fieldEquation t x := 𝒢.fieldEquation t x.1 - ∑ i, x.2 i • σ i t x.1
  gaugeFixing t x := 𝒢.gaugeFixing t x.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)
  domain := {z | (z.1, z.2.1) ∈ O ∧ ‖z.2.2‖ < ε}

def zeroSetOn (S : Set ℝ) : Set (ℝ × X) := {z | z ∈ 𝒢.zeroSet ∧ z.1 ∈ S}

def orbitZeroSetOn (S : Set ℝ) : Set 𝒢.OrbitSpace := 𝒢.toOrbitSpace '' 𝒢.zeroSetOn S

def IsRegularAt (t : ℝ) : Prop :=
  (𝒢.orbitZeroSetOn {t}).Finite ∧ ∀ x, (t, x) ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation t x)

open Classical in
def signedZeroCount (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) : ℤ := ∑ᶠ q ∈ 𝒢.orbitZeroSetOn {t},
  if ∀ x, (t, x) ∈ 𝒢.zeroSet → 𝒢.toOrbitSpace (t, x) = q → relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) = 1 then 1 else -1

structure HasSameGermAlongZeros (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (𝒢' : ParametrizedGaugeSystem X Y L L' G)
    (R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t' : ℝ) : Prop where
  action_eq : 𝒢.action t = 𝒢'.action t'
  configurationAction_eq : 𝒢.configurationAction = 𝒢'.configurationAction
  equationAction_eq : 𝒢.equationAction = 𝒢'.equationAction
  gaugeFixingAction_eq : 𝒢.gaugeFixingAction = 𝒢'.gaugeFixingAction
  expMap_eq : 𝒢.expMap = 𝒢'.expMap
  actsTrivially_iff : ∀ g, 𝒢.ActsTrivially g ↔ 𝒢'.ActsTrivially g
  orientation_eq : R t = R' t'
  exists_isOpen_invariant_germ_eq : ∃ O : Set X, IsOpen O ∧ (∀ x g, x ∈ O → 𝒢.action t g x ∈ O) ∧
    (∀ x ∈ O, (t, x) ∈ 𝒢.domain ∧ (t', x) ∈ 𝒢'.domain ∧ 𝒢.fieldEquation t x = 𝒢'.fieldEquation t' x ∧ 𝒢.gaugeFixing t x = 𝒢'.gaugeFixing t' x) ∧
    (∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) ∧ ∀ x, (t', x) ∈ 𝒢'.zeroSet → x ∈ O

structure IsOrientedIndexZero (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) : Prop where
  isAdmissible : 𝒢.IsAdmissible
  cutoffPerturbable : 𝒢.AdmitsCutoffPerturbation
  invariantOrientation : 𝒢.InvariantOrientation 0 R

def HasDegree (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (n : ℤ) : Prop :=
  ∃ (𝒢' : ParametrizedGaugeSystem X Y L L' G) (R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), 𝒢'.IsOrientedIndexZero R' ∧ 𝒢.HasSameGermAlongZeros R t 𝒢' R' 0 ∧
    IsCompact (𝒢'.orbitZeroSetOn (Icc 0 1)) ∧ 𝒢'.IsRegularAt 1 ∧ 𝒢'.signedZeroCount R' 1 = n

structure IsWeaklyAdmissible : Prop where
  action_one : ∀ t x, 𝒢.action t 1 x = x
  action_mul : ∀ t g h x, 𝒢.action t (g * h) x = 𝒢.action t g (𝒢.action t h x)
  action_sub_action : ∀ t g x y, 𝒢.action t g x - 𝒢.action t g y = 𝒢.configurationAction g (x - y)
  contDiff_action_zero : ∀ g, ContDiff ℝ ∞ fun t => 𝒢.action t g 0
  expMap_zero : 𝒢.expMap 0 = 1
  contDiff_action_expMap : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2
  contDiff_equationAction_expMap : ContDiff ℝ ∞ fun ξ => (𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y)
  isOpen_invariant_domain : 𝒢.IsOpenInvariant 𝒢.domain
  contDiffOn_fieldEquation : ContDiffOn ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) 𝒢.domain
  fieldEquation_action : ∀ t x g, (t, x) ∈ 𝒢.domain → 𝒢.fieldEquation t (𝒢.action t g x) = 𝒢.equationAction g (𝒢.fieldEquation t x)
  finiteDimensional_ker_and_isCompl : ∀ t x, (t, x) ∈ 𝒢.domain → FiniteDimensional ℝ (𝒢.infinitesimalAction t x).ker ∧
    IsCompl (𝒢.infinitesimalAction t x).range (𝒢.gaugeFixing t x).ker
  isFiniteIndex_deformationOperator : ∀ t x, (t, x) ∈ 𝒢.domain → IsFiniteIndex (𝒢.deformationOperator t x)

def trivialThickeningOrientation (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (N : ℕ) (t : ℝ) : (X × RealCoordinateSpace N) →L[ℝ] (Y × L') × RealCoordinateSpace N :=
  (ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0) ∘L R t).prodMap (ContinuousLinearMap.id ℝ (RealCoordinateSpace N))

structure IsAffineIsoAt {X₂ Y₂ L₂ L₂' G₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
    [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂']
    [NormedSpace ℝ L₂'] [Group G₂] (t : ℝ) (𝒢₂ : ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G₂) (t₂ : ℝ) (a : X ≃L[ℝ] X₂) (x₀ : X₂)
    (b : Y ≃L[ℝ] Y₂) (c : L' ≃L[ℝ] L₂') : Prop where
  exists_intertwining_of_source : ∀ g, ∃ g₂, (∀ x, 𝒢₂.action t₂ g₂ (a x + x₀) = a (𝒢.action t g x) + x₀) ∧ ∀ y, 𝒢₂.equationAction g₂ (b y) = b (𝒢.equationAction g y)
  exists_intertwining_of_target : ∀ g₂, ∃ g, (∀ x, 𝒢₂.action t₂ g₂ (a x + x₀) = a (𝒢.action t g x) + x₀) ∧ ∀ y, 𝒢₂.equationAction g₂ (b y) = b (𝒢.equationAction g y)
  mem_domain_iff : ∀ x, (t, x) ∈ 𝒢.domain ↔ (t₂, a x + x₀) ∈ 𝒢₂.domain
  fieldEquation_map : ∀ x, (t, x) ∈ 𝒢.domain → 𝒢₂.fieldEquation t₂ (a x + x₀) = b (𝒢.fieldEquation t x)
  gaugeFixing_map : ∀ x v, (t, x) ∈ 𝒢.domain → 𝒢₂.gaugeFixing t₂ (a x + x₀) (a v) = c (𝒢.gaugeFixing t x v)

end ParametrizedGaugeSystem
end MonopoleEquations
