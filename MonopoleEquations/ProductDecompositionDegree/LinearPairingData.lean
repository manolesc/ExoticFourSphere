import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ContinuousLinearMap

structure LinearPairingData (X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
    [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
    [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
    [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
    [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] where
  complexStructure : Xs →L[ℝ] Xs
  targetComplexStructure : Ys →L[ℝ] Ys
  spinorInner : Xs →L[ℝ] Xs →L[ℝ] ℝ
  factorInner : X₁ →L[ℝ] X₁ →L[ℝ] ℝ
  circleInner : Xb →L[ℝ] Xb →L[ℝ] ℝ
  factorPairing : L₁' →L[ℝ] L₁ →L[ℝ] ℝ
  circlePairing : Lb' →L[ℝ] Lb →L[ℝ] ℝ
  circleSelfDualDiff : Xb →L[ℝ] Yb
  codifferential : Xb →L[ℝ] Lb'
  functionDifferential : Lb →L[ℝ] Xb
  constOne : Lb
  volumeForm : Lb'
  spinorPairingGauge : Xs →L[ℝ] Xs →L[ℝ] L₁'
  spinorPairingForm : Xs →L[ℝ] Xs →L[ℝ] Lb'

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]

def unitVector : RealCoordinateSpace 1 := EuclideanSpace.single 0 1

namespace LinearPairingData
variable (D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys)
structure IsAdmissible : Prop where
  complexStructure_sq_eq_neg_one : D.complexStructure ∘L D.complexStructure = -1 ∧ D.targetComplexStructure ∘L D.targetComplexStructure = -1
  spinorInner_symm : ∀ x y, D.spinorInner x y = D.spinorInner y x
  inner_pos_of_ne_zero : (∀ x, x ≠ 0 → 0 < D.spinorInner x x) ∧ (∀ x, x ≠ 0 → 0 < D.factorInner x x) ∧ ∀ x, x ≠ 0 → 0 < D.circleInner x x
  spinorInner_complexStructure : ∀ x y, D.spinorInner (D.complexStructure x) (D.complexStructure y) = D.spinorInner x y
  pairing_codifferential_eq_inner : ∀ b f, D.circlePairing (D.codifferential b) f = D.circleInner b (D.functionDifferential f)
  plusDifferential_comp_functionDifferential : D.circleSelfDualDiff ∘L D.functionDifferential = 0
  ker_functionDifferential_eq_span_constOne : D.functionDifferential D.constOne = 0 ∧ ∀ f, D.functionDifferential f = 0 → ∃ c : ℝ, f = c • D.constOne
  pairing_volumeForm_constOne_pos : 0 < D.circlePairing D.volumeForm D.constOne
  eq_zero_of_circleSelfDualDiff_of_codifferential : ∀ b, D.circleSelfDualDiff b = 0 → D.codifferential b = 0 → b = 0
  isFiniteRankLimit_spinorPairing : ∀ x, IsFiniteRankLimit (D.spinorPairingGauge x) ∧ IsFiniteRankLimit (D.spinorPairingForm x)

def augmentedFormOperator : (Xb × ℝ) →L[ℝ] (Yb × Lb') :=
  (D.circleSelfDualDiff ∘L fst ℝ Xb ℝ).prod (D.codifferential ∘L fst ℝ Xb ℝ + (snd ℝ Xb ℝ).smulRight D.volumeForm)
def augmentedSecondOrderOperator : Lb →L[ℝ] Lb' := D.codifferential ∘L D.functionDifferential + (D.circlePairing D.volumeForm).smulRight D.volumeForm
def IsNondegenerate : Prop := D.augmentedFormOperator.IsInvertible ∧ D.augmentedSecondOrderOperator.IsInvertible

def deformationOperator (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁') (Λ : Xs →L[ℝ] Ys) (E : (X₁ × Xb) →L[ℝ] Ys) (c : ℝ) (φ : Xs) :
    (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0 :=
  let u := fst ℝ X₁ (Xb × Xs)
  let b := fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  let x := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  ((((A ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod (Λ ∘L x + E ∘L u.prod b))).prod ((c • (D.spinorInner φ ∘L x)).smulRight unitVector)).prod
    ((δ ∘L u + D.spinorPairingGauge φ ∘L x).prod (D.codifferential ∘L b + D.spinorPairingForm φ ∘L x))).prod 0

def splitDeformationOperator (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁') (Λ : Xs →L[ℝ] Ys) (φ : Xs) :
    (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0 :=
  let u := fst ℝ X₁ (Xb × Xs)
  let b := fst ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  let x := snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)
  ((((A ∘L u).prod ((D.circleSelfDualDiff ∘L b).prod (Λ ∘L x))).prod ((-(D.spinorInner φ ∘L x)).smulRight unitVector)).prod
    ((δ ∘L u).prod (D.codifferential ∘L b + (D.spinorInner (D.complexStructure φ) ∘L x).smulRight D.volumeForm))).prod 0

structure IsComplexLineKernel (Λ : Xs →L[ℝ] Ys) (φ : Xs) : Prop where
  comp_complexStructure : Λ ∘L D.complexStructure = D.targetComplexStructure ∘L Λ
  surjective : Function.Surjective Λ
  ne_zero : φ ≠ 0
  apply_eq_zero_iff : ∀ x, Λ x = 0 ↔ ∃ a b : ℝ, x = a • φ + b • D.complexStructure φ

structure InfinitesimalGaugeAction (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁') (d : L₁ →L[ℝ] X₁) (Λ : Xs →L[ℝ] Ys)
    (E : (X₁ × Xb) →L[ℝ] Ys) (c : ℝ) (φ : Xs) (ρ : (L₁ × Lb) →L[ℝ] Xs) : Prop where
  isComplexLineKernel : D.IsComplexLineKernel Λ φ
  isInvertible_prod : (A.prod δ).IsInvertible
  isInvertible_comp_differential : (δ ∘L d).IsInvertible
  comp_differential_eq_zero : A ∘L d = 0
  isFiniteRankLimit_coupling : IsFiniteRankLimit E
  coeff_neg : c < 0
  action_mem_ker : ∀ ξ f, Λ (ρ (ξ, f)) + E (d ξ, D.functionDifferential f) = 0 ∧ D.spinorInner φ (ρ (ξ, f)) = 0
  pairing_adjoint_eq_inner : ∀ u ξ, D.factorPairing (δ u) ξ = D.factorInner u (d ξ)
  pairing_spinor_eq_inner_action : ∀ x ξ f, D.factorPairing (D.spinorPairingGauge φ x) ξ + D.circlePairing (D.spinorPairingForm φ x) f = D.spinorInner x (ρ (ξ, f))
  action_constOne : ρ (0, D.constOne) = D.complexStructure φ
end LinearPairingData

structure NonlinearData (X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
    [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
    [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
    [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
    [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] extends LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys where
  fiberOperator : X₁ × Xb → Xs →L[ℝ] Ys
  groupProjection : G → G₁
  baseTranslation : G → Xb
  fiberAction : G → Xs →L[ℝ] Xs
  fiberEquationAction : G → Ys →L[ℝ] Ys
  zeroNeighborhood : Set X₁
  radialProfile : ℝ → ℝ
  profileZero : ℝ
  profileBound : ℝ

namespace NonlinearData
variable (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
  (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)

structure IsProductDecomposition : Prop where
  linearData_spec : D.toLinearPairingData.IsAdmissible
  action_eq : ∀ g z, 𝒢.action t g z = (𝒢₁.action t₁ (D.groupProjection g) z.1, z.2.1 + D.baseTranslation g, D.fiberAction g z.2.2)
  equationAction_eq : ∀ g y, 𝒢.equationAction g y = ((𝒢₁.equationAction (D.groupProjection g) y.1.1, y.1.2.1, D.fiberEquationAction g y.1.2.2), y.2)
  groupProjection_surjective : Function.Surjective D.groupProjection
  projection_expMap : ∀ ξ f, D.groupProjection (𝒢.expMap (ξ, f)) = 𝒢₁.expMap ξ ∧ D.baseTranslation (𝒢.expMap (ξ, f)) = D.functionDifferential f
  fiberAction_complex_isometric : ∀ g, D.fiberAction g ∘L D.complexStructure = D.complexStructure ∘L D.fiberAction g ∧ D.fiberEquationAction g ∘L D.targetComplexStructure = D.targetComplexStructure ∘L D.fiberEquationAction g ∧
    ∀ x y, D.spinorInner (D.fiberAction g x) (D.fiberAction g y) = D.spinorInner x y
  fiberAction_scalar_of_trivial : ∀ g, (∀ y, 𝒢₁.action t₁ (D.groupProjection g) y = y) → D.baseTranslation g = 0 →
    ∃ a b : ℝ, D.fiberAction g = a • 1 + b • D.complexStructure ∧ D.fiberEquationAction g = a • 1 + b • D.targetComplexStructure
  exists_fiberAction_eq_circle : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∃ g, D.groupProjection g = 1 ∧ D.baseTranslation g = 0 ∧ D.fiberAction g = a • 1 + b • D.complexStructure
  contDiff_fiberOperator : ContDiff ℝ ∞ D.fiberOperator
  isFiniteIndex_fiberOperator : ∀ w, IsFiniteIndex (D.fiberOperator w) ∧ index (D.fiberOperator w) = 2 ∧ D.fiberOperator w ∘L D.complexStructure = D.targetComplexStructure ∘L D.fiberOperator w ∧
    (∀ w', IsFiniteRankLimit (D.fiberOperator w - D.fiberOperator w')) ∧ ∀ x, IsFiniteRankLimit (fderiv ℝ (fun w' => D.fiberOperator w' x) w)
  zeroNeighborhood_isOpen_invariant : IsOpen D.zeroNeighborhood ∧ ∀ g y, y ∈ D.zeroNeighborhood → 𝒢₁.action t₁ g y ∈ D.zeroNeighborhood
  fieldEquation_eq : ∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → D.spinorInner z.2.2 z.2.2 < D.profileBound → 𝒢.fieldEquation t z =
    ((𝒢₁.fieldEquation t₁ z.1, D.circleSelfDualDiff z.2.1, D.fiberOperator (z.1, z.2.1) z.2.2), D.radialProfile (D.spinorInner z.2.2 z.2.2) • unitVector)
  gaugeFixing_eq : ∀ z v : X₁ × Xb × Xs, 𝒢.gaugeFixing t z v =
    (𝒢₁.gaugeFixing t₁ z.1 v.1 + D.spinorPairingGauge z.2.2 v.2.2, D.codifferential v.2.1 + D.spinorPairingForm z.2.2 v.2.2)
  gaugeFixing_adjoint : ∀ y u ξ, D.factorPairing (𝒢₁.gaugeFixing t₁ y u) ξ = D.factorInner u (𝒢₁.infinitesimalAction t₁ y ξ)
  fiber_gaugeFixing_adjoint : ∀ z x ξ f, D.factorPairing (D.spinorPairingGauge z.2.2 x) ξ + D.circlePairing (D.spinorPairingForm z.2.2 x) f = D.spinorInner x (𝒢.infinitesimalAction t z (ξ, f)).2.2
  infinitesimalAction_one_eq_complexStructure : ∀ z, (𝒢.infinitesimalAction t z (0, D.constOne)).2.2 = D.complexStructure z.2.2
  radialProfile_nondegenerate_zero : ContDiff ℝ ∞ D.radialProfile ∧ 0 < D.profileZero ∧ D.profileZero < D.profileBound ∧ D.radialProfile D.profileZero = 0 ∧ deriv D.radialProfile D.profileZero < 0 ∧
    ∀ x, x < D.profileBound → D.radialProfile x = 0 → x = D.profileZero
  mem_domain_of_injective_of_stabilizer : ∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → Function.Injective (𝒢.gaugeFixing t z ∘L 𝒢.infinitesimalAction t z) →
    (∀ g, 𝒢.action t g z = z → ∀ z', 𝒢.action t g z' = z') → (t, z) ∈ 𝒢.domain
  base_zeroSet_subset_zeroNeighborhood : ∀ y, (t₁, y) ∈ 𝒢₁.zeroSet → y ∈ D.zeroNeighborhood
  zeroSet_mem_zeroNeighborhood_domain_bounded : ∀ z, (t, z) ∈ 𝒢.zeroSet → z.1 ∈ D.zeroNeighborhood ∧ (t₁, z.1) ∈ 𝒢₁.domain ∧ D.spinorInner z.2.2 z.2.2 < D.profileBound

structure IsAdmissiblePerturbation (σ : X₁ → Y₁) (O : Set X₁) : Prop where
  isOpen : IsOpen O
  action_mem : ∀ x g, x ∈ O → 𝒢₁.action t₁ g x ∈ O
  subset_domain : ∀ x ∈ O, (t₁, x) ∈ 𝒢₁.domain ∧ x ∈ D.zeroNeighborhood
  zeroSet_subset : ∀ x, (t₁, x) ∈ 𝒢₁.zeroSet → x ∈ O
  contDiffOn : ContDiffOn ℝ ∞ σ O
  equivariant : ∀ x g, x ∈ O → σ (𝒢₁.action t₁ g x) = 𝒢₁.equationAction g (σ x)
  isFiniteRankLimit_fderiv : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)

structure IsEquivariantOperatorFamily (σ : X₁ → Y₁) (O : Set X₁) (U : Set (ℝ × X₁)) (l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys) : Prop where
  isOpenInvariant : (𝒢₁.linearPerturbationAt t₁ σ O).IsOpenInvariant U
  subset_univ_prod : U ⊆ univ ×ˢ O
  zeroSet_subset : (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet ⊆ U
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × X₁ × Xb => l p.1 p.2) {p | (p.1, p.2.1) ∈ U}
  comm_complexStructure_and_isFiniteRankLimit : ∀ s w, (s, w.1) ∈ U → l s w ∘L D.complexStructure = D.targetComplexStructure ∘L l s w ∧ IsFiniteRankLimit (l s w) ∧
    (∀ x, IsFiniteRankLimit (fderiv ℝ (fun w' => l s w' x) w)) ∧
    ∀ g, l s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g) ∘L D.fiberAction g = D.fiberEquationAction g ∘L l s w

def homotopySystem (σ : X₁ → Y₁) (U : Set (ℝ × X₁)) (l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys) :
    ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G :=
  { 𝒢 with
    action := fun _ => 𝒢.action t
    fieldEquation := fun s z => 𝒢.fieldEquation t z + ((s • σ z.1, 0, l s (z.1, z.2.1) z.2.2), 0)
    gaugeFixing := fun _ => 𝒢.gaugeFixing t
    domain := {p | (p.1, p.2.1) ∈ U ∧ p.2.2.2 ≠ 0 ∧ D.spinorInner p.2.2.2 p.2.2.2 < D.profileBound} }
end NonlinearData
end MonopoleEquations
