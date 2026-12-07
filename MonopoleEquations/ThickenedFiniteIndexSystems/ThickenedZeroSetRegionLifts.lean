import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningData
variable {SX SY SL SA ST SSect SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}
  (Θ : ThickeningData SX SY SA SSect SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (σ : ℝ → SX → SY) (κ : ℝ → SX → RealCoordinateSpace q)
  (ix : Fin q → Fin N) (k : ℕ) (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ)

def IsRegularRegionPoint (t : ℝ) (u : SX) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop :=
  (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ O₀ ∧ Θ.IsExtendedZero 𝒮 σ κ ix t u ξ ∧ Θ.innerProduct t ξ ξ < ε ^ 2

def IsRegularRegion (J : Set ℝ) (r : ℕ) : Prop := ∀ t u ξ, Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t u ξ → t ∈ J ∧ 𝒮.IsIrreducible t u ∧
  Function.Surjective (Θ.kernelOperator t u) ∧ InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) + 2 * N = r ∧ Θ.IsExtendedTransverse 𝒮 σ κ ix t u ξ

def IsOrthonormalKernelFrame {r : ℕ} (t : ℝ) (u : SX) (χ : Fin r → SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop :=
  (∀ a, Θ.kernelOperator t u (χ a) = 0) ∧ (∀ a b, Θ.innerProduct t (χ a) (χ b) = if a = b then 1 else 0) ∧
    ∀ ξ, Θ.kernelOperator t u ξ = 0 → ξ ∈ Submodule.span ℝ (range χ)

def extendedGaugeAction (g : SA) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : SSect × RealCoordinateSpace N × RealCoordinateSpace N := (Θ.sectionRep g ξ.1, ξ.2)

structure IsRegionLift {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y) (u : K.chartIndexType → Y → SX)
    (ξ : K.chartIndexType → Y → SSect × RealCoordinateSpace N × RealCoordinateSpace N) (χ : K.chartIndexType → Y → Fin r → SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Prop where
  mem_region_and_isFrame : ∀ i, ∀ y ∈ (K.chart i).source, Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε (K.time y) (u i y) (ξ i y) ∧
    Θ.IsOrthonormalKernelFrame (K.time y) (u i y) (χ i y) ∧ ∀ a, K.localSection i y a = Θ.innerProduct (K.time y) (ξ i y) (χ i y a)
  exists_gauge_related : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, ∃ g ∈ 𝒮.gaugeGroup, u i y = 𝒮.gaugeAction (K.time y) g (u j y) ∧
    ξ i y = Θ.extendedGaugeAction g (ξ j y) ∧ ∀ a, χ i y a = ∑ c, (K.transition i j y).entry a c • Θ.extendedGaugeAction g (χ j y c)
  continuousWithinAt_chart : ∀ i, ∀ y ∈ (K.chart i).source, 𝒮.configScale.TendstoInAllNorms (𝓝[(K.chart i).source] y) (u i) (u i y) ∧
    ContinuousWithinAt (fun y' => (ξ i y').2) (K.chart i).source y ∧ ∀ a,
      Θ.sectionScale.TendstoInAllNorms (𝓝[(K.chart i).source] y) (fun y' => (χ i y' a).1) (χ i y a).1 ∧
      ContinuousWithinAt (fun y' => (χ i y' a).2) (K.chart i).source y
  exists_tendsto_of_tendsto_region : ∀ (l : Filter (K.chartIndexType × Y)) (g : K.chartIndexType × Y → SA) (t₀ : ℝ) (u₀ : SX) (ξ₀ : SSect × RealCoordinateSpace N × RealCoordinateSpace N),
    (∀ᶠ p in l, p.2 ∈ (K.chart p.1).source ∧ g p ∈ 𝒮.gaugeGroup) → Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t₀ u₀ ξ₀ →
    Tendsto (fun p => K.time p.2) l (𝓝 t₀) →
    Tendsto (fun p => 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction (K.time p.2) (g p) (u p.1 p.2))) l (𝓝 (𝒮.configScale.toCompletedLevel (k + 1) u₀)) →
    Tendsto (fun p => Θ.toExtendedLevel k (Θ.extendedGaugeAction (g p) (ξ p.1 p.2))) l (𝓝 (Θ.toExtendedLevel k ξ₀)) → ∃ y, Tendsto Prod.snd l (𝓝 y)
end ThickeningData
open ThickeningData

def ThickenedZeroSetDescription : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect]
  [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 →
  ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)),
  ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T → ∀ ix : Fin q → Fin N, IsOpen J → ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₀ →
  ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₁ → O₀ ⊆ O₁ → 0 < ε → ThickeningData.IsRegularRegion Θ 𝒮 σ κ ix k O₀ ε J r →
  let 𝒢' := ParametrizedGaugeSystem.perturbAndAugment 𝒢 (ThickeningData.completedPerturbation 𝒮 k σ) (InnerProductScale.smoothExtensionInto 𝒮.configScale (k + 1) κ) O₁;
  let T' := EquivariantKernelBundle.augment T (ThickeningData.constraintProjection Θ k ix);
  𝒢'.IsAdmissible ∧ 𝒢'.AdmitsCutoffPerturbation ∧ T'.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢' r ∧
  (∀ t u ξ, (t, 𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ) ∈ (T'.toGaugeSystem 𝒢').zeroSet ↔ Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t u ξ) ∧
  (∀ w ∈ (T'.toGaugeSystem 𝒢').zeroSet, ∃ γ u ξ, (T'.toGaugeSystem 𝒢').action w.1 γ w.2 = (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)) ∧
  (∀ t x, (t, x) ∈ O₀ → (t, x) ∈ 𝒢'.zeroSet → (t, x) ∈ T'.domain ∧ (t, x, (0 : Θ.ExtendedLevel k)) ∈ (T'.toGaugeSystem 𝒢').domain) ∧
  (∀ t γ u ξ u' ξ', (T'.toGaugeSystem 𝒢').action t γ (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ) = (𝒮.configScale.toCompletedLevel (k + 1) u', Θ.toExtendedLevel k ξ') →
    ∃ g ∈ 𝒮.gaugeGroup, val γ = 𝒮.algebraScale.toCompletedLevel (k + 2) g ∧ u' = 𝒮.gaugeAction t g u ∧ ξ' = Θ.extendedGaugeAction g ξ) ∧
  ∀ t u (φ : RealCoordinateSpace r →L[ℝ] Θ.ExtendedLevel k), T'.IsOrthonormalKernelFrame t (𝒮.configScale.toCompletedLevel (k + 1) u) φ → ∃ χ : Fin r → SSect × RealCoordinateSpace N × RealCoordinateSpace N,
    (∀ a, Θ.toExtendedLevel k (χ a) = φ (EuclideanSpace.single a 1)) ∧ Θ.IsOrthonormalKernelFrame t u χ

def FramedChartsHaveSmoothLifts : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect]
  [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 →
  ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)),
  ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T → ∀ ix : Fin q → Fin N, IsOpen J → ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₀ →
  ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₁ → O₀ ⊆ O₁ → 0 < ε → ThickeningData.IsRegularRegion Θ 𝒮 σ κ ix k O₀ ε J r →
  let 𝒢' := ParametrizedGaugeSystem.perturbAndAugment 𝒢 (ThickeningData.completedPerturbation 𝒮 k σ) (InnerProductScale.smoothExtensionInto 𝒮.configScale (k + 1) κ) O₁;
  let T' := EquivariantKernelBundle.augment T (ThickeningData.constraintProjection Θ k ix);
  ∀ (t₀ : ℝ) (c : SX) (ξ₀ : SSect × RealCoordinateSpace N × RealCoordinateSpace N), Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t₀ c ξ₀ →
  ∃ W ∈ 𝓝 (t₀, 𝒮.configScale.toCompletedLevel (k + 1) c, Θ.toExtendedLevel k ξ₀), ∀ (n : ℕ) (V : Set (ℝ × RealCoordinateSpace n)) ψ (fr : ℝ × RealCoordinateSpace n → RealCoordinateSpace r →L[ℝ] Θ.ExtendedLevel k),
    T'.IsFramedChart 𝒢' (t₀, 𝒮.configScale.toCompletedLevel (k + 1) c, Θ.toExtendedLevel k ξ₀) W V ψ fr →
    ∃ (γ : ℝ × RealCoordinateSpace n → G) (u : ℝ × RealCoordinateSpace n → SX) (ξ : ℝ × RealCoordinateSpace n → SSect × RealCoordinateSpace N × RealCoordinateSpace N)
      (χ : ℝ × RealCoordinateSpace n → Fin r → SSect × RealCoordinateSpace N × RealCoordinateSpace N),
      (∀ v ∈ V, (T'.toGaugeSystem 𝒢').action v.1 (γ v) (ψ v) = (𝒮.configScale.toCompletedLevel (k + 1) (u v), Θ.toExtendedLevel k (ξ v)) ∧
        (∀ a, T'.extensionAction (γ v) (fr v (EuclideanSpace.single a 1)) = Θ.toExtendedLevel k (χ v a)) ∧
        Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε v.1 (u v) (ξ v) ∧ Θ.IsOrthonormalKernelFrame v.1 (u v) (χ v) ∧ 𝒮.sliceOperator v.1 c (u v - c) = 0) ∧
      ContDiffOn ℝ ∞ (fun v => (𝒮.configScale.toCompletedLevel (k + 1) (u v), Θ.toExtendedLevel k (ξ v), fun a => Θ.toExtendedLevel k (χ v a))) V

def ThickenedModelExists : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect]
  [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 →
  ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)),
  ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T → ∀ ix : Fin q → Fin N, IsOpen J → ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₀ →
  ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₁ → O₀ ⊆ O₁ → 0 < ε → ThickeningData.IsRegularRegion Θ 𝒮 σ κ ix k O₀ ε J r →
  let 𝒢' := ParametrizedGaugeSystem.perturbAndAugment 𝒢 (ThickeningData.completedPerturbation 𝒮 k σ) (InnerProductScale.smoothExtensionInto 𝒮.configScale (k + 1) κ) O₁;
  let T' := EquivariantKernelBundle.augment T (ThickeningData.constraintProjection Θ k ix);
  ∀ R, 𝒢'.InvariantOrientation 0 R → 0 < r →
  T2Space (T'.toGaugeSystem 𝒢').orbitZeroSet ∧ SecondCountableTopology (T'.toGaugeSystem 𝒢').orbitZeroSet ∧
  ∃ (K : FibredBundleSection r (T'.toGaugeSystem 𝒢').orbitZeroSet) (D : _) (W : _) (cen : _) (ψ : _) (fr : _), T'.IsThickenedModel 𝒢' R D W K cen ψ fr ∧
    ∃ u ξ χ, Θ.IsRegionLift 𝒮 σ κ ix k O₀ ε K u ξ χ

def ZeroSetHasBoundedLocalCharts : Prop := ∀ (SX SY SL SA ST : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY]
  [Module ℝ SY] [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST]
  [Module ℝ ST] (𝒮 : ScaledGaugeSystem SX SY SL SA ST), ScaledGaugeSystem.IsAdmissible 𝒮 → ∀ k : ℕ, 7 ≤ k → ∀ (J : Set ℝ) (G : Type)
  [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G)
  (val : G → 𝒮.algebraScale.CompletedLevel (k + 2)), ScaledGaugeSystem.IsLevelCompletion 𝒮 k J 𝒢 val → ∀ (q : ℕ) (σ : ℝ → SX → SY)
  (κ : ℝ → SX → RealCoordinateSpace q), ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ → ∀ (SSect SP : Type) [AddCommGroup SSect] [Module ℝ SSect]
  [AddCommGroup SP] [Module ℝ SP] (N : ℕ) (Θ : ThickeningData SX SY SA SSect SP N), ThickeningData.IsAdmissible Θ 𝒮 →
  ∀ (O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
  (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)),
  ThickeningData.IsCompletion Θ 𝒮 k 𝒢 val O₀ ε r T → ∀ ix : Fin q → Fin N, IsOpen J → ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₀ →
  ParametrizedGaugeSystem.IsOpenInvariant 𝒢 O₁ → O₀ ⊆ O₁ → 0 < ε → ThickeningData.IsRegularRegion Θ 𝒮 σ κ ix k O₀ ε J r →
  let 𝒢' := ParametrizedGaugeSystem.perturbAndAugment 𝒢 (ThickeningData.completedPerturbation 𝒮 k σ) (InnerProductScale.smoothExtensionInto 𝒮.configScale (k + 1) κ) O₁;
  let T' := EquivariantKernelBundle.augment T (ThickeningData.constraintProjection Θ k ix);
  ∀ (t₀ : ℝ) (u₀ : SX) (ξ₀ : SSect × RealCoordinateSpace N × RealCoordinateSpace N), Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t₀ u₀ ξ₀ →
  (q : ℤ) ≤ index (𝒢.deformationOperator t₀ 0) + r ∧ ∀ n : ℕ, index (𝒢.deformationOperator t₀ 0) + r - q = n →
  ∃ (D : Set (RealCoordinateSpace (1 + n))) (t : RealCoordinateSpace (1 + n) → ℝ) (u : RealCoordinateSpace (1 + n) → SX) (ξ : RealCoordinateSpace (1 + n) → SSect × RealCoordinateSpace N × RealCoordinateSpace N)
    (χ : RealCoordinateSpace (1 + n) → Fin r → SSect × RealCoordinateSpace N × RealCoordinateSpace N),
    (∀ ζ ∈ D, Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε (t ζ) (u ζ) (ξ ζ) ∧ Θ.IsOrthonormalKernelFrame (t ζ) (u ζ) (χ ζ)) ∧ Bornology.IsBounded D ∧
    (∃ C, LipschitzOnWith C
      (fun ζ => (t ζ, 𝒮.configScale.toCompletedLevel (k + 1) (u ζ), Θ.toExtendedLevel k (ξ ζ), fun a => Θ.toExtendedLevel k (χ ζ a))) D) ∧
    ∃ W ∈ 𝓝 (t₀, 𝒮.configScale.toCompletedLevel (k + 1) u₀, Θ.toExtendedLevel k ξ₀), ∀ t' u' ξ', Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t' u' ξ' →
      (t', 𝒮.configScale.toCompletedLevel (k + 1) u', Θ.toExtendedLevel k ξ') ∈ W →
      ∃ ζ ∈ D, ∃ g ∈ 𝒮.gaugeGroup, t ζ = t' ∧ u ζ = 𝒮.gaugeAction t' g u' ∧ ξ ζ = Θ.extendedGaugeAction g ξ'
end MonopoleEquations
