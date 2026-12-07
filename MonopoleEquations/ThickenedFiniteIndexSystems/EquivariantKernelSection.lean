import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.BubbleTreeModels.SliceDegree
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantKernelBundle
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)
structure IsEquivariantKernelSection (O : Set (ℝ × X)) (τ : ℝ → X → Λ) : Prop where
  isOpenInvariant : 𝒢.IsOpenInvariant O
  subset_domain : O ⊆ Θ.domain
  contDiffOn : ContDiffOn ℝ ∞ (fun z : ℝ × X => τ z.1 z.2) O
  map_action : ∀ t x g, (t, x) ∈ O → τ t (𝒢.action t g x) = Θ.extensionAction g (τ t x)
  kernelOperator_apply_eq_zero : ∀ t x, (t, x) ∈ O → Θ.kernelOperator t x (τ t x) = 0
def perturbBySection (O : Set (ℝ × X)) (τ : ℝ → X → Λ) : ParametrizedGaugeSystem X Y L L' G :=
  𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x + -Θ.perturbation t x (τ t x)) O
def IsCutoffSectionCoordinates {r : ℕ} (K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet) (ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ) (fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ)
    (τ : ℝ → X → Λ) (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ) (σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r) : Prop :=
  ∀ i, ∀ v ∈ (K.chart i).target, σ i ((K.chart i).symm v) =
    -(χ ((K.chart i).symm v) • Θ.frameCoordinates v.1 (fr i v) (τ v.1 (ψ i v).1))
end EquivariantKernelBundle
open ParametrizedGaugeSystem EquivariantKernelBundle

def KernelSectionCalculus : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ O : Set (ℝ × X),
  (∀ τ, Θ.IsEquivariantKernelSection 𝒢 O τ → 𝒢.IsEquivariantPerturbation O (fun t x => Θ.perturbation t x (τ t x)) ∧ 𝒢.IsEquivariantPerturbation O (fun t x => -Θ.perturbation t x (τ t x)) ∧
    (∀ t x, (t, x) ∈ O → IsFiniteRankLimit (fderiv ℝ (τ t) x)) ∧
    ∀ O', 𝒢.IsOpenInvariant O' → O' ⊆ O → Θ.IsEquivariantKernelSection 𝒢 O' τ) ∧
  ∀ (M : ℕ) (τ : Fin M → ℝ → X → Λ) (l : RealCoordinateSpace M), 𝒢.IsOpenInvariant O → O ⊆ Θ.domain → (∀ i, Θ.IsEquivariantKernelSection 𝒢 O (τ i)) →
    Θ.IsEquivariantKernelSection 𝒢 O fun t x => ∑ i, l i • τ i t x

def ExistsKernelSectionThrough : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  𝒢.AdmitsCutoffPerturbation → ∀ z₀ ∈ 𝒢.zeroSet ∩ Θ.domain, ∀ ξ₀, Θ.kernelOperator z₀.1 z₀.2 ξ₀ = 0 →
  ∃ (τ : ℝ → X → Λ) (O : Set (ℝ × X)), Θ.IsEquivariantKernelSection 𝒢 O τ ∧ 𝒢.zeroSet ∩ Θ.domain ⊆ O ∧ τ z₀.1 z₀.2 = ξ₀

def KernelSectionsSpanCokernel : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  𝒢.AdmitsCutoffPerturbation → ∀ a : ℝ, IsCompact (𝒢.orbitZeroSetOn {a}) →
  (∀ x, (a, x) ∈ 𝒢.zeroSet → (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) →
  ∃ (M : ℕ) (τ : Fin M → ℝ → X → Λ) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ Θ.domain ∧ 𝒢.zeroSetOn {a} ⊆ O ∧
    (∀ i, Θ.IsEquivariantKernelSection 𝒢 O (τ i)) ∧ ∀ x, (a, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (l : RealCoordinateSpace M),
      𝒢.linearizedEquation a x v - ∑ i, l i • Θ.perturbation a x (τ i a x) = y

def SmallPerturbationRegularWithCompactZeros : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, 𝒢.InvariantOrientation 0 R → ∀ (a : ℝ) (M : ℕ) (σ : Fin M → ℝ → X → Y) (O : Set (ℝ × X)),
  IsCompact (𝒢.orbitZeroSetOn {a}) → 𝒢.IsOpenInvariant O → O ⊆ 𝒢.domain → 𝒢.zeroSetOn {a} ⊆ O → (∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) →
  (∀ x, (a, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (l : RealCoordinateSpace M), 𝒢.linearizedEquation a x v - ∑ i, l i • σ i a x = y) →
  ∃ (O' : Set X) (ε₀ : ℝ) (C : Set (X × RealCoordinateSpace M)), IsOpen O' ∧ (∀ x g, x ∈ O' → 𝒢.action a g x ∈ O') ∧
    (∀ x ∈ O', (a, x) ∈ O) ∧ (∀ x, (a, x) ∈ 𝒢.zeroSet → x ∈ O') ∧ 0 < ε₀ ∧ IsCompact C ∧
    (∀ w ∈ C, w.1 ∈ O' ∧ 𝒢.fieldEquation a w.1 = ∑ i, w.2 i • σ i a w.1) ∧
    (∀ x ∈ O', ∀ l : RealCoordinateSpace M, ‖l‖ ≤ ε₀ → 𝒢.fieldEquation a x = ∑ i, l i • σ i a x → ∃ g, (𝒢.action a g x, l) ∈ C) ∧
    ∀ ε > 0, ∃ l : RealCoordinateSpace M, ‖l‖ < ε ∧
      IsCompact ((𝒢.linearPerturbationAt a (fun x => -∑ i, l i • σ i a x) O').orbitZeroSetOn (Icc 0 1)) ∧
      (𝒢.linearPerturbationAt a (fun x => -∑ i, l i • σ i a x) O').IsRegularAt 1

def ThickenedModelZerosCorrespond : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, ParametrizedGaugeSystem.InvariantOrientation 𝒢 0 R → ∀ D W (K : FibredBundleSection r (EquivariantKernelBundle.toGaugeSystem Θ 𝒢).orbitZeroSet) cen ψ fr, EquivariantKernelBundle.IsThickenedModel Θ 𝒢 R D W K cen ψ fr →
  T2Space (Θ.toGaugeSystem 𝒢).orbitZeroSet ∧ ∀ a : ℝ,
  (∀ y, y ∈ K.sliceZeros a ↔ ∃ x, (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧ y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, 0)) ∧
  (∀ x, (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet → (a, x) ∈ 𝒢.zeroSet) ∧
  ((∀ x, (a, x) ∈ 𝒢.zeroSet → (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) → IsCompact (K.sliceZeros a) → IsCompact (𝒢.orbitZeroSetOn {a}))

def ThickenedModelDerivDetSign : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, ParametrizedGaugeSystem.InvariantOrientation 𝒢 0 R → ∀ D W (K : FibredBundleSection r (EquivariantKernelBundle.toGaugeSystem Θ 𝒢).orbitZeroSet) cen ψ fr, EquivariantKernelBundle.IsThickenedModel Θ 𝒢 R D W K cen ψ fr →
  ∀ O τ, Θ.IsEquivariantKernelSection 𝒢 O τ → ∀ i, ∀ v ∈ (K.chart i).target, (v.1, (ψ i v).1) ∈ O →
  (ψ i v).2 = τ v.1 (ψ i v).1 →
  (Θ.perturbBySection 𝒢 O τ).fieldEquation v.1 (ψ i v).1 = 0 ∧
  ((fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
      Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) v.2).det ≠ 0 ↔
    ((Θ.perturbBySection 𝒢 O τ).deformationOperator v.1 (ψ i v).1).IsInvertible) ∧
  (((Θ.perturbBySection 𝒢 O τ).deformationOperator v.1 (ψ i v).1).IsInvertible →
    (SignType.sign (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
      Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) v.2).det : ℤ) =
      relativeSign (R v.1) (((Θ.perturbBySection 𝒢 O τ).deformationOperator v.1 (ψ i v).1).prod 0))

def CutoffSectionCompactSupport : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, ParametrizedGaugeSystem.InvariantOrientation 𝒢 0 R → ∀ D W (K : FibredBundleSection r (EquivariantKernelBundle.toGaugeSystem Θ 𝒢).orbitZeroSet) cen ψ fr, EquivariantKernelBundle.IsThickenedModel Θ 𝒢 R D W K cen ψ fr →
  ∀ O τ (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ), Θ.IsEquivariantKernelSection 𝒢 O τ → (K.IsSmoothFamily fun _ => χ) →
  IsCompact (tsupport χ) → (∀ y ∈ tsupport χ, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → (w.1, w.2.1) ∈ O) →
  ∃ σ, K.IsCompactSupportSection σ ∧ Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ ∧ ∀ y w, w ∈ (Θ.toGaugeSystem 𝒢).zeroSet → y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w →
    (K.localSection (K.chartIndexAt y) y + σ (K.chartIndexAt y) y = 0 ↔ w.2.2 = χ y • τ w.1 w.2.1) ∧
    (y ∈ tsupport χ → ‖σ (K.chartIndexAt y) y‖ ^ 2 = χ y ^ 2 * Θ.innerProduct w.1 (τ w.1 w.2.1) (τ w.1 w.2.1))

def SignedZeroCountsAgree : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, ParametrizedGaugeSystem.InvariantOrientation 𝒢 0 R → ∀ D W (K : FibredBundleSection r (EquivariantKernelBundle.toGaugeSystem Θ 𝒢).orbitZeroSet) cen ψ fr, EquivariantKernelBundle.IsThickenedModel Θ 𝒢 R D W K cen ψ fr →
  𝒢.AdmitsCutoffPerturbation → ∀ O τ (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ) σ (h : K.IsCompactSupportSection σ) (a : ℝ) (O' : Set X),
  Θ.IsEquivariantKernelSection 𝒢 O τ → Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ → IsOpen O' → (∀ x g, x ∈ O' → 𝒢.action a g x ∈ O') →
  (∀ x ∈ O', (a, x) ∈ O) →
  (∀ y ∈ (K.perturb σ h).sliceZeros a, (∀ᶠ y' in 𝓝 y, χ y' = 1) ∧
    ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w.2.1 ∈ O') →
  (∀ x ∈ O', 𝒢.fieldEquation a x = Θ.perturbation a x (τ a x) → (a, x, τ a x) ∈ (Θ.toGaugeSystem 𝒢).domain ∧
    ∀ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τ a x) → χ y = 1) →
  (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').IsRegularAt 1 →
  (K.perturb σ h).IsRegularSlice a ∧
    (K.perturb σ h).signedZeroCount a = (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').signedZeroCount (fun _ => R a) 1

def ThickenedModelDegreeEq : Prop := ∀ (X Y L L' G : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G), ParametrizedGaugeSystem.IsAdmissible 𝒢 →
  ∀ (Λ H : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ), EquivariantKernelBundle.IsSmoothEquivariantSurjectiveFiniteKernel Θ 𝒢 r →
  ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0, ParametrizedGaugeSystem.InvariantOrientation 𝒢 0 R → ∀ D W (K : FibredBundleSection r (EquivariantKernelBundle.toGaugeSystem Θ 𝒢).orbitZeroSet) cen ψ fr, EquivariantKernelBundle.IsThickenedModel Θ 𝒢 R D W K cen ψ fr →
  𝒢.AdmitsCutoffPerturbation → ∀ a : ℝ, (∀ x, (a, x) ∈ 𝒢.zeroSet → (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) →
  ∀ n, K.HasDegree a n → 𝒢.HasDegree R a n
end MonopoleEquations
