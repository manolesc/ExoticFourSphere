import MonopoleEquations.ProductDecompositionDegree.LinearPairingData
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

def RelativeSignConstantOnPaths : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  (∀ T : ℝ → E →L[ℝ] F, ContinuousOn T (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, (T s).IsInvertible ∧ IsFiniteRankLimit (T s - T 0)) →
    relativeSign (T 0) (T 1) = 1) ∧
  ∀ T₀ T₁ : E →L[ℝ] F, IsFiniteIndex T₀ → index T₀ = 0 → IsFiniteRankLimit (T₁ - T₀) →
    (∀ s ∈ Icc (0 : ℝ) 1, Function.Injective ((1 - s) • T₀ + s • T₁ : E →L[ℝ] F)) →
    T₀.IsInvertible ∧ T₁.IsInvertible ∧ relativeSign T₀ T₁ = 1

def ExistsInvariantCutoff : Prop := ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L],
  ∀ (L' : Type) [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'],
  ∀ (G : Type) [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), 𝒢.IsAdmissible → 𝒢.AdmitsCutoffPerturbation →
  ∀ z₀ ∈ 𝒢.zeroSet, ∀ N₀ ∈ 𝓝 z₀, ∃ (χ : ℝ × X → ℝ) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ 𝒢.domain ∧ 𝒢.zeroSet ⊆ O ∧
    ContDiffOn ℝ ∞ χ O ∧ (∀ t x g, (t, x) ∈ O → χ (t, 𝒢.action t g x) = χ (t, x)) ∧ χ z₀ = 1 ∧
    ∀ z ∈ O, (∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ N₀) ∨ ∀ᶠ z' in 𝓝 z, χ z' = 0

def ExistsComplexFiniteRankCorrection : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : E →L[ℝ] F), J ∘L J = -1 → J' ∘L J' = -1 →
  T ∘L J = J' ∘L T → IsFiniteIndex T → index T = 2 → ∃ (K : E →L[ℝ] F) (φ : E), IsFiniteRank K ∧ K ∘L J = J' ∘L K ∧
    Function.Surjective (T + K : E →L[ℝ] F) ∧ φ ≠ 0 ∧ ∀ x, (T + K) x = 0 ↔ ∃ a b : ℝ, x = a • φ + b • J φ

def KernelSpheresCompact : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (A : Type) [MetricSpace A] (K : Set A) (T : A → E →L[ℝ] F)
  (ip : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ), IsCompact K → ContinuousOn T K → (∀ p ∈ K, IsFiniteIndex (T p)) →
  (∀ x, x ≠ 0 → 0 < ip x x) → IsCompact {z : A × E | z.1 ∈ K ∧ T z.1 z.2 = 0 ∧ ip z.2 z.2 = c}

def SplitOperatorRelativeSign : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys, D.IsAdmissible → D.IsNondegenerate →
  ∀ (A A' : X₁ →L[ℝ] Y₁) (δ δ' : X₁ →L[ℝ] L₁') (Λ Λ' : Xs →L[ℝ] Ys) (φ φ' : Xs), D.IsComplexLineKernel Λ φ → D.IsComplexLineKernel Λ' φ' →
    (A.prod δ).IsInvertible → (A'.prod δ').IsInvertible → IsFiniteRankLimit (A'.prod δ' - A.prod δ) → IsFiniteRankLimit (Λ' - Λ) →
    (D.splitDeformationOperator A δ Λ φ).IsInvertible ∧ IsFiniteRankLimit (D.splitDeformationOperator A' δ' Λ' φ' - D.splitDeformationOperator A δ Λ φ) ∧
    relativeSign (D.splitDeformationOperator A δ Λ φ) (D.splitDeformationOperator A' δ' Λ' φ') =
      relativeSign ((A.prod δ).prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0)) ((A'.prod δ').prod (0 : X₁ →L[ℝ] RealCoordinateSpace 0))

def DeformationHomotopicToSplit : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ D : LinearPairingData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys, D.IsAdmissible → D.IsNondegenerate →
  ∀ (A : X₁ →L[ℝ] Y₁) (δ : X₁ →L[ℝ] L₁') d Λ E c φ ρ, D.InfinitesimalGaugeAction A δ d Λ E c φ ρ →
    (D.deformationOperator A δ Λ E c φ).IsInvertible ∧ IsFiniteRankLimit (D.deformationOperator A δ Λ E c φ - D.splitDeformationOperator A δ Λ φ) ∧
    relativeSign (D.splitDeformationOperator A δ Λ φ) (D.deformationOperator A δ Λ E c φ) = 1

def ProductStructureProperties : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  (∀ z ξ f, (𝒢.infinitesimalAction t z (ξ, f)).1 = 𝒢₁.infinitesimalAction t₁ z.1 ξ ∧ (𝒢.infinitesimalAction t z (ξ, f)).2.1 = D.functionDifferential f) ∧
  (∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → (t₁, z.1) ∈ 𝒢₁.domain → z.2.2 ≠ 0 → (t, z) ∈ 𝒢.domain) ∧
  (D.baseTranslation 1 = 0 ∧ D.fiberAction 1 = 1 ∧ D.fiberEquationAction 1 = 1 ∧ (∀ y, 𝒢₁.action t₁ (D.groupProjection 1) y = y) ∧ ∀ g h,
    D.baseTranslation (g * h) = D.baseTranslation g + D.baseTranslation h ∧ D.fiberAction (g * h) = D.fiberAction g ∘L D.fiberAction h ∧ D.fiberEquationAction (g * h) = D.fiberEquationAction g ∘L D.fiberEquationAction h ∧
    ∀ y, 𝒢₁.action t₁ (D.groupProjection (g * h)) y = 𝒢₁.action t₁ (D.groupProjection g) (𝒢₁.action t₁ (D.groupProjection h) y)) ∧
  (ContDiff ℝ ∞ fun η => D.fiberAction (𝒢.expMap η)) ∧ (ContDiff ℝ ∞ fun η => D.fiberEquationAction (𝒢.expMap η)) ∧
  (∀ η y, IsFiniteRankLimit (fderiv ℝ (fun η' => D.fiberEquationAction (𝒢.expMap η') y) η)) ∧
  ((∃ y ∈ D.zeroNeighborhood, (t₁, y) ∈ 𝒢₁.domain) → ∀ g, D.circleSelfDualDiff (D.baseTranslation g) = 0)

def ProductInvertibleCoulombGauge : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  (∃ y ∈ D.zeroNeighborhood, (t₁, y) ∈ 𝒢₁.domain) → D.toLinearPairingData.IsNondegenerate ∧
  ∃ χ : Xb →L[ℝ] Lb, (∀ b, D.codifferential (b - D.functionDifferential (χ b)) = 0) ∧ ∀ b, D.circleSelfDualDiff b = 0 → b = D.functionDifferential (χ b)

def ExistsCutoffEquivariantOperator : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ σ O, D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O → ∀ z₀ ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet, ∀ N₀ ∈ 𝓝 z₀, ∀ l₀ : Xs →L[ℝ] Ys,
  IsFiniteRank l₀ → l₀ ∘L D.complexStructure = D.targetComplexStructure ∘L l₀ → ∃ U l, D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l ∧ l z₀.1 (z₀.2, 0) = l₀ ∧
    ∀ s w, (s, w.1) ∈ U → l s w ≠ 0 → ∃ g, (s, 𝒢₁.action t₁ g w.1) ∈ N₀

def ExistsCutoffOperatorFiniteOrbits : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ σ O, D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O → ∀ (n : ℕ) (y : Fin n → X₁),
  (∀ j, ((1 : ℝ), y j) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet) → (∀ i j g, y j = 𝒢₁.action t₁ g (y i) → i = j) →
  ∃ U l, ∃ φ : Fin n → Xs, D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l ∧ (∀ w, ((0 : ℝ), w.1) ∈ U → l 0 w = 0) ∧
    ∀ j, D.toLinearPairingData.IsComplexLineKernel (D.fiberOperator (y j, 0) + l 1 (y j, 0)) (φ j) ∧ D.spinorInner (φ j) (φ j) = D.profileZero

def HomotopySystemOriented : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ σ O U l, D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O → D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l →
  (D.homotopySystem 𝒢 t σ U l).IsOrientedIndexZero (fun _ => R t) ∧
  (O.Nonempty → (∀ w, ((0 : ℝ), w.1) ∈ U → l 0 w = 0) → 𝒢.HasSameGermAlongZeros R t (D.homotopySystem 𝒢 t σ U l) (fun _ => R t) 0) ∧
  ∀ s z, (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet ↔ (s, z.1) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet ∧ D.circleSelfDualDiff z.2.1 = 0 ∧
    (D.fiberOperator (z.1, z.2.1) + l s (z.1, z.2.1)) z.2.2 = 0 ∧ D.spinorInner z.2.2 z.2.2 = D.profileZero

def HomotopyZeroSetCompact : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ σ O U l, D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O → D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l →
  IsCompact ((𝒢₁.linearPerturbationAt t₁ σ O).orbitZeroSetOn (Icc 0 1)) → IsCompact ((D.homotopySystem 𝒢 t σ U l).orbitZeroSetOn (Icc 0 1))

def HomotopyDeformationAtRegularEnd : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ σ O U l, D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O → D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l → ∀ y φ,
  ((1 : ℝ), y) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet → Function.Surjective ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) →
  D.toLinearPairingData.IsComplexLineKernel (D.fiberOperator (y, 0) + l 1 (y, 0)) φ → D.spinorInner φ φ = D.profileZero → ∃ E c ρ,
    D.toLinearPairingData.InfinitesimalGaugeAction ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (𝒢₁.gaugeFixing t₁ y) (𝒢₁.infinitesimalAction t₁ y) (D.fiberOperator (y, 0) + l 1 (y, 0)) E c φ ρ ∧
    ((D.homotopySystem 𝒢 t σ U l).deformationOperator 1 (y, 0, φ)).prod 0 =
      D.toLinearPairingData.deformationOperator ((𝒢₁.linearPerturbationAt t₁ σ O).linearizedEquation 1 y) (𝒢₁.gaugeFixing t₁ y) (D.fiberOperator (y, 0) + l 1 (y, 0)) E c φ

def DegreeProductFormula : Prop :=
  ∀ (X₁ : Type) [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁],
  ∀ (Y₁ : Type) [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁],
  ∀ (L₁ : Type) [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁],
  ∀ (L₁' : Type) [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁'],
  ∀ (Xb : Type) [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb],
  ∀ (Yb : Type) [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb],
  ∀ (Lb : Type) [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb],
  ∀ (Lb' : Type) [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb'],
  ∀ (Xs : Type) [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs],
  ∀ (Ys : Type) [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys],
  ∀ (G₁ G : Type) [Group G₁] [Group G] (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G)
    (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G) (t : ℝ)
    (R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0)
    (R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0),
    ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢₁ R₁ → ParametrizedGaugeSystem.IsOrientedIndexZero 𝒢 R → NonlinearData.IsProductDecomposition D 𝒢₁ t₁ 𝒢 t →
  ∀ n, 𝒢₁.HasDegree R₁ t₁ n → 𝒢.HasDegree R t n ∨ 𝒢.HasDegree R t (-n)

section
variable {X Y L L' X₂ Y₂ L₂ L₂' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [Group G]
def conjugateHom (a : X ≃L[ℝ] X₂) (ρ : G →* (X ≃L[ℝ] X)) : G →* (X₂ ≃L[ℝ] X₂) where
  toFun g := (a.symm.trans (ρ g)).trans a
  map_one' := by
    ext x; show a (ρ 1 (a.symm x)) = x; rw [map_one]; exact a.apply_symm_apply x
  map_mul' g h := by
    ext x; show a (ρ (g * h) (a.symm x)) = a (ρ g (a.symm (a (ρ h (a.symm x)))))
    rw [map_mul, a.symm_apply_apply]; rfl

def ParametrizedGaugeSystem.transport (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂') :
    ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G where
  action t g x := a (𝒢.action t g (a.symm x))
  configurationAction := conjugateHom a 𝒢.configurationAction
  equationAction := conjugateHom b 𝒢.equationAction
  gaugeFixingAction := conjugateHom c 𝒢.gaugeFixingAction
  expMap ξ := 𝒢.expMap (l.symm ξ)
  fieldEquation t x := b (𝒢.fieldEquation t (a.symm x))
  gaugeFixing t x := conjugate a c (𝒢.gaugeFixing t (a.symm x))
  domain := {z | (z.1, a.symm z.2) ∈ 𝒢.domain}
end

def TransportPreservesOrientedDegree : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L],
  ∀ (L' : Type) [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'],
  ∀ (X₂ : Type) [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂],
  ∀ (Y₂ : Type) [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂],
  ∀ (L₂ : Type) [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂],
  ∀ (L₂' : Type) [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [CompleteSpace L₂'],
  ∀ (G : Type) [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) (a : X ≃L[ℝ] X₂) (b : Y ≃L[ℝ] Y₂) (l : L ≃L[ℝ] L₂) (c : L' ≃L[ℝ] L₂')
  (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0), 𝒢.IsOrientedIndexZero R →
  (𝒢.transport a b l c).IsOrientedIndexZero (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) ∧
  (∀ t x ξ, (𝒢.transport a b l c).infinitesimalAction t (a x) (l ξ) = a (𝒢.infinitesimalAction t x ξ)) ∧
  ∀ t n, (𝒢.transport a b l c).HasDegree (fun t => conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) t n ↔
    𝒢.HasDegree R t n
end MonopoleEquations
