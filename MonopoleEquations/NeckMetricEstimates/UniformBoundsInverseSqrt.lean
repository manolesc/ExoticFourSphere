import MonopoleEquations.NeckMetricEstimates.LocalFrameSystem
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

def HasUniformDerivBounds {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A) : Prop :=
  (∀ i, ∀ x ∈ S i, IsSmoothNear (g i) x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C * w i

def UniformDerivBoundsClosedUnderAlgebra : Prop := ∀ {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (k : ℕ) (S : ι → Set E) (w w' : ι → ℝ),
  (∀ (c : ι → A), (∃ C, ∀ i, ‖c i‖ ≤ C * w i) → (∀ i, 0 ≤ w i) → HasUniformDerivBounds k S w fun i _ => c i) ∧
  (∀ (c : ι → A) (L : ι → (E →L[ℝ] A)), (∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) →
    (∀ i, 0 ≤ w i) → HasUniformDerivBounds k S w fun i x => c i + L i x) ∧
  (∀ (g : ι → E → A) (k' : ℕ) (S' : ι → Set E), HasUniformDerivBounds k S w g → k' ≤ k → (∀ i, S' i ⊆ S i) →
    (∃ C, 0 ≤ C ∧ ∀ i, (S' i).Nonempty → w i ≤ C * w' i) → HasUniformDerivBounds k' S' w' g) ∧
  (∀ g g' : ι → E → A, HasUniformDerivBounds k S w g → (∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) → HasUniformDerivBounds k S w g') ∧
  (∀ (g : ι → E → A) {κ : Type} (p : κ → ι), HasUniformDerivBounds k S w g → HasUniformDerivBounds k (S ∘ p) (w ∘ p) (g ∘ p)) ∧
  (∀ (g : ι → E → A) (S' : ι → Set E), (∀ i, 0 ≤ w i) → HasUniformDerivBounds k S w g → HasUniformDerivBounds k S' w g →
    HasUniformDerivBounds k (fun i => S i ∪ S' i) w g) ∧
  (∀ (g : ι → E → A) (p : ι → Prop), (∀ i, 0 ≤ w i) →
    HasUniformDerivBounds k (fun i : {i // p i} => S i) (fun i => w i) (fun i => g i) →
    HasUniformDerivBounds k (fun i : {i // ¬ p i} => S i) (fun i => w i) (fun i => g i) → HasUniformDerivBounds k S w g) ∧
  (∀ g g' : ι → E → A, HasUniformDerivBounds k S w g → HasUniformDerivBounds k S w g' → HasUniformDerivBounds k S w (fun i x => g i x + g' i x) ∧
    HasUniformDerivBounds k S w (fun i x => g i x - g' i x)) ∧
  (∀ (n : ℕ) (g : Fin n → ι → E → A), (∀ i, 0 ≤ w i) → (∀ a, HasUniformDerivBounds k S w (g a)) → HasUniformDerivBounds k S w fun i x => ∑ a, g a i x) ∧
  (∀ (g : ι → E → A) (L : A →L[ℝ] B), HasUniformDerivBounds k S w g → HasUniformDerivBounds k S w fun i x => L (g i x)) ∧
  (∀ (g : ι → E → A) (c : ι → ℝ), HasUniformDerivBounds k S w g → HasUniformDerivBounds k S (fun i => |c i| * w i) fun i x => c i • g i x) ∧
  (∀ (g : ι → E → A) (h : ι → E → B), HasUniformDerivBounds k S w g → HasUniformDerivBounds k S w h → HasUniformDerivBounds k S w fun i x => (g i x, h i x)) ∧
  (∀ (g : ι → E → A) (h : ι → E → B) (L : A →L[ℝ] B →L[ℝ] D), HasUniformDerivBounds k S w g → HasUniformDerivBounds k S w' h →
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x)) ∧
  (∀ g : ι → E → A, HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i))

def UniformDerivBoundsClosedUnderComp : Prop := ∀ {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ) (S : ι → Set E) (w : ι → ℝ),
  (∀ (S' : ι → Set A) (F : ι → A → B) (h : ι → E → A), HasUniformDerivBounds (k + 1) S' w F → (∀ i, MapsTo (h i) (S i) (S' i)) →
    (∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) → HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i)) →
    HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i) ∧
  ([FiniteDimensional ℝ A] → ∀ (K : Set A) (F : A → B) (g g' : ι → E → A), IsCompact K →
    (∀ y ∈ K, IsSmoothNear F y) → HasUniformDerivBounds k S 1 g → (∀ i, MapsTo (g i) (S i) K) →
    HasUniformDerivBounds k S 1 (fun i => F ∘ g i) ∧
    (HasUniformDerivBounds k S 1 g' → (∀ i, MapsTo (g' i) (S i) K) → HasUniformDerivBounds k S w (fun i x => g i x - g' i x) →
      HasUniformDerivBounds k S w fun i x => F (g i x) - F (g' i x))) ∧
  (∀ F : ℝ → B, ContDiff ℝ ∞ F → HasCompactSupport (deriv F) →
    HasUniformDerivBounds k (fun _ : ι => (univ : Set ℝ)) 1 fun _ => F)

def UniformDerivBoundsSpecialFunctions : Prop := ∀ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (S : ι → Set E)
    (w : ι → ℝ) (c : ℝ), 0 < c →
  (∀ g : ι → E → ℝ, HasUniformDerivBounds k S 1 g → (∀ i, ∀ x ∈ S i, c ≤ g i x) →
    HasUniformDerivBounds k S 1 (fun i x => Real.log (g i x)) ∧ HasUniformDerivBounds k S 1 (fun i x => (g i x)⁻¹) ∧
    HasUniformDerivBounds k S 1 (fun i x => √(g i x)) ∧ ∀ p : ℝ, HasUniformDerivBounds k S 1 fun i x => g i x ^ p) ∧
  (∀ g : ι → E → ℝ, HasUniformDerivBounds k S 1 g → HasUniformDerivBounds k S 1 (fun i x => Real.exp (g i x))) ∧
  (∀ g : ι → E → ℂ, HasUniformDerivBounds k S 1 g → HasUniformDerivBounds k S 1 (fun i x => Complex.exp (g i x)) ∧
    ((∀ i, ∀ x ∈ S i, c ≤ ‖g i x‖) → HasUniformDerivBounds k S 1 (fun i x => (g i x)⁻¹) ∧
      HasUniformDerivBounds k S 1 fun i x => Real.log ‖g i x‖)) ∧
  (∀ g : ι → E → ℝ, HasUniformDerivBounds k S 1 g → HasUniformDerivBounds k S w g → (∀ i, ∀ x ∈ S i, c ≤ 1 + g i x) →
    HasUniformDerivBounds k S w fun i x => Real.log (1 + g i x)) ∧
  (∀ g : ι → E → ℂ, HasUniformDerivBounds k S 1 g → HasUniformDerivBounds k S w g → (∀ i, ∀ x ∈ S i, c ≤ ‖1 + g i x‖) →
    HasUniformDerivBounds k S w (fun i x => Real.log ‖1 + g i x‖) ∧ HasUniformDerivBounds k S w fun i x => (1 + g i x)⁻¹ - 1) ∧
  (∀ (a : ι → ℝ) (h : ι → E → ℂ), (∀ i, 0 ≤ a i) → HasUniformDerivBounds k S 1 h → (∀ i, ∀ x ∈ S i, (h i x).re ≤ -c) →
    HasUniformDerivBounds k S (fun i => Real.exp (-(c * a i / 2))) fun i x => Complex.exp (a i * h i x)) ∧
  (∀ (a b : ι → ℝ) (h : ι → E → ℂ), (∀ i, 0 ≤ a i) → (∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) →
    HasUniformDerivBounds k S (fun i => 1 + a i) (fun i => fderiv ℝ (h i)) → (∀ i, ∀ x ∈ S i, (h i x).re ≤ b i) →
    HasUniformDerivBounds k S (fun i => (1 + a i) ^ k * Real.exp (b i)) fun i x => Complex.exp (h i x))

def positiveDefiniteOperators : Set (RealFourSpace →L[ℝ] RealFourSpace) := {S | ∀ v, v ≠ 0 → 0 < ⟪S v, v⟫}
def IsSmoothInverseSqrt (f : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace)) : Prop := ContDiffOn ℝ ∞ f positiveDefiniteOperators ∧
  ∀ S ∈ posDefOperators, f S ∈ posDefOperators ∧ f S * S * f S = 1
def inverseSqrt : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace) := Classical.epsilon IsSmoothInverseSqrt

structure InverseSqrtProperties : Prop where
  isOpen_posSymmPart : IsOpen positiveDefiniteOperators
  invSqrt_spec : IsSmoothInverseSqrt inverseSqrt
  inverseSqrt_eq_of_mul_mul_eq_one : ∀ S ∈ posDefOperators, ∀ T ∈ posDefOperators, T * S * T = 1 → inverseSqrt S = T
  isInvertible_invSqrt_of_mem : ∀ S ∈ posDefOperators, (inverseSqrt S).IsInvertible ∧ 0 < (inverseSqrt S).det ∧ (inverseSqrt S).det ^ 2 * S.det = 1 ∧
    (inverseSqrt S).inverse = inverseSqrt S * S ∧ ∀ v w, ⟪S (inverseSqrt S v), inverseSqrt S w⟫ = ⟪v, w⟫
  invSqrt_comm_of_comm : ∀ S ∈ posDefOperators, (∀ v, S (complexStructure v) = complexStructure (S v)) → ∀ v, inverseSqrt S (complexStructure v) = complexStructure (inverseSqrt S v)
  inverseSqrt_smul : ∀ S ∈ posDefOperators, ∀ c : ℝ, 0 < c → c • S ∈ posDefOperators ∧ inverseSqrt (c • S) = (√c)⁻¹ • inverseSqrt S
  invSqrt_diagonal : ∀ d : Fin 4 → ℝ, (∀ i, 0 < d i) → ∀ S : RealFourSpace →L[ℝ] RealFourSpace, (∀ v i, S v i = d i * v i) →
    S ∈ posDefOperators ∧ ∀ v i, inverseSqrt S v i = (√(d i))⁻¹ * v i

def UniformBoundsInvLogDetInvSqrt : Prop := ∀ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (S : ι → Set E)
    (w : ι → ℝ) (c : ℝ) (H H' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)), 0 < c → HasUniformDerivBounds k S 1 H →
  ((∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H i x v‖) → HasUniformDerivBounds k S 1 (fun i x => (H i x).inverse) ∧
    HasUniformDerivBounds k S 1 (fun i x => Real.log |(H i x).det|) ∧
    (HasUniformDerivBounds k S 1 H' → (∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖H' i x v‖) → HasUniformDerivBounds k S w (fun i x => H i x - H' i x) →
      HasUniformDerivBounds k S w (fun i x => (H i x).inverse - (H' i x).inverse) ∧
      HasUniformDerivBounds k S w fun i x => Real.log |(H i x).det| - Real.log |(H' i x).det|)) ∧
  ((∀ i, ∀ x ∈ S i, H i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H i x v, v⟫) → HasUniformDerivBounds k S 1 (fun i x => inverseSqrt (H i x)) ∧
    (∃ c' > 0, ∀ i, ∀ x ∈ S i, ∀ v, c' * ‖v‖ ≤ ‖inverseSqrt (H i x) v‖) ∧
    (HasUniformDerivBounds k S 1 H' → (∀ i, ∀ x ∈ S i, H' i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H' i x v, v⟫) →
      HasUniformDerivBounds k S w (fun i x => H i x - H' i x) → HasUniformDerivBounds k S w fun i x => inverseSqrt (H i x) - inverseSqrt (H' i x)))

def FrameBoundsOfUniformBounds : Prop := ∀ {ι : Type} (k : ℕ) (S : ι → Set RealFourSpace),
  (∀ (e : ι → Frame) (c : ℝ), 0 < c → HasUniformDerivBounds k S 1 e → (∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖e i x v‖) →
    (∃ C, 1 ≤ C ∧ ∀ i, FrameBoundedOn (e i) (S i) k C) ∧ (∀ i, IsOpen (S i) → (e i).IsSmoothOn (S i)) ∧
    HasUniformDerivBounds k S 1 (fun i x => Real.log ((e i).volumeDensity x)) ∧
    ∃ C, 0 < C ∧ ∀ i, ∀ x ∈ S i, C⁻¹ ≤ (e i).volumeDensity x ∧ (e i).volumeDensity x ≤ C) ∧
  (∀ f : ι → RealFourSpace → ℝ, HasUniformDerivBounds k S 1 f → ∃ C, 1 ≤ C ∧ ∀ i, IteratedFDerivBoundedOn (f i) (S i) k C) ∧
  (∀ (e : Frame) (T : Set RealFourSpace) (C C' : ℝ), C ≤ C' → FrameBoundedOn e T k C → FrameBoundedOn e T k C') ∧
  (∀ (f : RealFourSpace → ℝ) (T : Set RealFourSpace) (C C' : ℝ), C ≤ C' → IteratedFDerivBoundedOn f T k C → IteratedFDerivBoundedOn f T k C') ∧
  ∀ (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace), ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ ‖fderiv ℝ f x‖ * ‖e x‖

def FrameConditionStableUnderTwoJetPerturbation : Prop := ∀ {ι : Type} (x : ι → RealFourSpace) (w ε : ι → ℝ) (e e' : ι → Frame) (f f' : ι → RealFourSpace → ℝ) (c : ℝ),
  0 < c → HasUniformDerivBounds 2 (fun i => {x i}) 1 e → HasUniformDerivBounds 2 (fun i => {x i}) 1 e' →
  (∀ i v, c * ‖v‖ ≤ ‖e i (x i) v‖ ∧ c * ‖v‖ ≤ ‖e' i (x i) v‖) →
  HasUniformDerivBounds 2 (fun i => {x i}) 1 f → HasUniformDerivBounds 2 (fun i => {x i}) 1 f' →
  HasUniformDerivBounds 2 (fun i => {x i}) w (fun i y => e i y - e' i y) → HasUniformDerivBounds 2 (fun i => {x i}) w (fun i y => f i y - f' i y) →
  (∀ i, (e i).IsApproxParallelComplexStructureAt (f i) (ε i) (x i)) → ∃ C, 0 ≤ C ∧ ∀ i, (e' i).IsApproxParallelComplexStructureAt (f' i) (ε i + C * w i) (x i)

end MonopoleEquations
