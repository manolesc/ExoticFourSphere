import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FibredBundleSection
variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)
structure IsCompactSupportSection (σ : K.chartIndexType → Y → StandardInnerSpace r) : Prop where
  isSmoothFamily : K.IsSmoothFamily σ
  eq_transition_apply : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, σ i y = K.transition i j y (σ j y)
  exists_isCompact_forall_eq_zero : ∃ C, IsCompact C ∧ ∀ i, ∀ y ∈ (K.chart i).source, y ∉ C → σ i y = 0
def perturb (σ : K.chartIndexType → Y → StandardInnerSpace r) (h : K.IsCompactSupportSection σ) : FibredBundleSection r Y :=
  { K with
    localSection := fun i y => K.localSection i y + σ i y
    contDiffOn_localSection := fun i => (K.contDiffOn_localSection i).add (h.isSmoothFamily i)
    localSection_eq_transition_apply := fun i j y hy => by rw [map_add, ← K.localSection_eq_transition_apply i j y hy, ← h.eq_transition_apply i j y hy] }
def HasDegree (a : ℝ) (n : ℤ) : Prop :=
  IsCompact (K.sliceZeros a) ∧ ∃ σ, ∃ h : K.IsCompactSupportSection σ, (K.perturb σ h).IsRegularSlice a ∧ (K.perturb σ h).signedZeroCount a = n
end FibredBundleSection

def SliceDegreeWellDefined : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] (K : FibredBundleSection r Y) (a : ℝ),
  (IsCompact (K.sliceZeros a) → ∃ n, K.HasDegree a n) ∧ (∀ m n, K.HasDegree a m → K.HasDegree a n → m = n) ∧
  (K.IsRegularSlice a → K.HasDegree a (K.signedZeroCount a)) ∧
  (IsCompact (K.sliceZeros a) → ∀ O, IsOpen O → K.sliceZeros a ⊆ O → ∀ δ > 0, ∃ σ, ∃ h : K.IsCompactSupportSection σ,
    (K.perturb σ h).IsRegularSlice a ∧ ∀ i, ∀ y ∈ (K.chart i).source, ‖σ i y‖ ≤ δ ∧ (y ∉ O → σ i y = 0))

def DegreeEqAtEndTimesOfEndConditions : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  (K : FibredBundleSection r Y) (α : Type) (E : α → Type) [∀ a, NormedAddCommGroup (E a)]
  [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)] (R : ∀ a, OrthogonalRep r (E a))
  (ι : ∀ a, K.chartIndexType → Y → E a) (ε : ℝ) (Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)), EndConditions K α E R ι ε Λ →
  ∃ n, K.HasDegree 0 n ∧ K.HasDegree 1 n

end MonopoleEquations
