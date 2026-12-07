import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

structure FibredBundleSection (r : ℕ) (Y : Type) [TopologicalSpace Y] where
  chartIndexType : Type
  chart : chartIndexType → OpenPartialHomeomorph Y (ℝ × StandardInnerSpace r)
  exists_mem_chart_source : ∀ y, ∃ i, y ∈ (chart i).source
  time : Y → ℝ
  chart_fst_eq_time : ∀ i, ∀ y ∈ (chart i).source, (chart i y).1 = time y
  contDiffOn_chart_trans : ∀ i j, ContDiffOn ℝ ∞ (chart i ∘ (chart j).symm) ((chart j).target ∩ (chart j).symm ⁻¹' (chart i).source)
  transition : chartIndexType → chartIndexType → Y → StandardInnerSpaceEnd r
  transition_mem_unitary : ∀ i j, ∀ y ∈ (chart i).source ∩ (chart j).source, transition i j y ∈ unitary (StandardInnerSpaceEnd r)
  contDiffOn_transition : ∀ i j, ContDiffOn ℝ ∞ (transition i j ∘ (chart j).symm) ((chart j).target ∩ (chart j).symm ⁻¹' (chart i).source)
  transition_mul_transition : ∀ i j l, ∀ y ∈ (chart i).source ∩ (chart j).source ∩ (chart l).source, transition i j y * transition j l y = transition i l y
  orientation_compatible : ∀ i j, ∀ y ∈ (chart i).source ∩ (chart j).source,
    0 < (fderiv ℝ (chart i ∘ (chart j).symm) (chart j y)).det * (transition i j y).det
  localSection : chartIndexType → Y → StandardInnerSpace r
  contDiffOn_localSection : ∀ i, ContDiffOn ℝ ∞ (localSection i ∘ (chart i).symm) (chart i).target
  localSection_eq_transition_apply : ∀ i j, ∀ y ∈ (chart i).source ∩ (chart j).source, localSection i y = transition i j y (localSection j y)

namespace FibredBundleSection
variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)
def chartIndexAt (y : Y) : K.chartIndexType := (K.exists_mem_chart_source y).choose
def sliceDetFDeriv (i : K.chartIndexType) (y : Y) : ℝ :=
  (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (K.time y, u))) (K.chart i y).2).det
def sliceZeros (a : ℝ) : Set Y := {y | K.time y = a ∧ K.localSection (K.chartIndexAt y) y = 0}
def IsRegularSlice (a : ℝ) : Prop := (K.sliceZeros a).Finite ∧ ∀ y ∈ K.sliceZeros a, K.sliceDetFDeriv (K.chartIndexAt y) y ≠ 0
def signedZeroCount (a : ℝ) : ℤ := ∑ᶠ y ∈ K.sliceZeros a, (SignType.sign (K.sliceDetFDeriv (K.chartIndexAt y) y) : ℤ)
def IsAssociatedSection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)
    (f : K.chartIndexType → Y → E) : Prop :=
  ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, f i y = R.toFun (K.transition i j y) (f j y)
def IsSmoothFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : K.chartIndexType → Y → E) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f i ∘ (K.chart i).symm) (K.chart i).target

structure Multisection where
  branchCount : ℕ
  branchCount_pos : 0 < branchCount
  values : K.chartIndexType → Y → Multiset (StandardInnerSpace r)
  values_eq_map_transition : ∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, values i y = (values j y).map (K.transition i j y)
  exists_smooth_branches : ∀ i, ∀ x₀ ∈ (K.chart i).target, ∃ (U : Set (ℝ × StandardInnerSpace r)) (b : Fin branchCount → ℝ × StandardInnerSpace r → StandardInnerSpace r),
    IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (K.chart i).target ∧ (∀ j, ContDiffOn ℝ ∞ (b j) U) ∧
    ∀ x ∈ U, values i ((K.chart i).symm x) = (Finset.univ.val.map fun j => b j x)
def Multisection.perturbedZeros {K : FibredBundleSection r Y} (M : K.Multisection) : Set Y :=
  {y | K.time y ∈ Icc (0 : ℝ) 1 ∧ ∃ v ∈ M.values (K.chartIndexAt y) y, K.localSection (K.chartIndexAt y) y + v = 0}
end FibredBundleSection

def ChartIndependentSignAndContinuity : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] (K : FibredBundleSection r Y),
  Continuous K.time ∧ Continuous (fun y => ‖K.localSection (K.chartIndexAt y) y‖) ∧
  (∀ i, ∀ y ∈ (K.chart i).source, K.transition i i y = 1 ∧ ‖K.localSection i y‖ = ‖K.localSection (K.chartIndexAt y) y‖) ∧
  (∀ i j, ∀ y ∈ (K.chart i).source ∩ (K.chart j).source, K.localSection i y = 0 →
    SignType.sign (K.sliceDetFDeriv i y) = SignType.sign (K.sliceDetFDeriv j y)) ∧
  ∀ M : K.Multisection, IsClosed M.perturbedZeros

def BranchJetsMatchUpToPermutation : Prop := ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (U : Set E) (b b' : Fin m → E → F), IsOpen U →
  (∀ j, ContDiffOn ℝ 1 (b j) U) → (∀ j, ContDiffOn ℝ 1 (b' j) U) →
  (∀ x ∈ U, (Finset.univ.val.map fun j => b j x) = (Finset.univ.val.map fun j => b' j x)) →
  ∀ x ∈ U, ∃ π : Equiv.Perm (Fin m), ∀ j, b j x = b' (π j) x ∧ fderiv ℝ (b j) x = fderiv ℝ (b' (π j)) x

def ExistsSmoothPartitionOfUnity : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] (K : FibredBundleSection r Y) (C : Set Y)
  (W : Y → Set Y), IsCompact C → (∀ y ∈ C, W y ∈ 𝓝 y) →
  ∃ (n : ℕ) (p : Fin n → Y) (χ : Fin n → Y → ℝ), (∀ a, p a ∈ C ∧ IsCompact (tsupport (χ a)) ∧
    tsupport (χ a) ⊆ W (p a) ∧ (∀ y, 0 ≤ χ a y) ∧ K.IsSmoothFamily fun _ => χ a) ∧
    (∀ y, ∑ a, χ a y ≤ 1) ∧ ∀ᶠ y in 𝓝ˢ C, ∑ a, χ a y = 1

def SignedCountEqOfMultisection (r : ℕ) (Y : Type) [TopologicalSpace Y] (K : FibredBundleSection r Y) : Prop :=
  ∀ M : K.Multisection, IsCompact M.perturbedZeros → (∀ i y, K.time y = 0 ∨ K.time y = 1 → ∀ v ∈ M.values i y, v = 0) →
    K.IsRegularSlice 0 → K.IsRegularSlice 1 → K.signedZeroCount 0 = K.signedZeroCount 1

def LocalDegreeIntegralFormula : Prop := ∀ (r : ℕ) (U : Set (StandardInnerSpace r)) (G : StandardInnerSpace r → StandardInnerSpace r) (x₀ : StandardInnerSpace r), IsOpen U → x₀ ∈ U →
  ContDiffOn ℝ ∞ G U → G x₀ = 0 → (fderiv ℝ G x₀).det ≠ 0 →
  ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, closedBall x₀ ρ ⊆ U ∧ ∃ c > 0, (∀ x ∈ closedBall x₀ ρ, G x = 0 → x = x₀) ∧
    ∀ τ : StandardInnerSpace r → ℝ, Continuous τ → Function.support τ ⊆ ball 0 c →
      ∫ x in ball x₀ ρ, τ (G x) * (fderiv ℝ G x).det =
        (SignType.sign (fderiv ℝ G x₀).det : ℝ) * ∫ v, τ v

def BranchedDegreeInvarianceTrivialBundle : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] (K : FibredBundleSection r Y),
  (∀ i j y, K.transition i j y = 1) → SignedCountEqOfMultisection r Y K

def BranchedDegreeInvariance : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] (K : FibredBundleSection r Y), SignedCountEqOfMultisection r Y K

def SmoothApproximationOfSections : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] (K : FibredBundleSection r Y) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : OrthogonalRep r E) (f : K.chartIndexType → Y → E), K.IsAssociatedSection R f →
  (∀ i, ContinuousOn (f i) (K.chart i).source) →
  ∃ (g : K.chartIndexType → Y → E) (δ : Y → ℝ), K.IsAssociatedSection R g ∧ K.IsSmoothFamily g ∧ Tendsto δ (cocompact Y) (𝓝 0) ∧
    ∀ i, ∀ y ∈ (K.chart i).source, ‖g i y - f i y‖ ≤ δ y

def ExistsWeightedPullbackMultisection : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] (K : FibredBundleSection r Y) (J : Type) [Fintype J]
  (E : J → Type) [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  (R : ∀ j, OrthogonalRep r (E j)) (M : ∀ j, EquivariantMultisection (R j)) (g : ∀ j, K.chartIndexType → Y → E j) (w : J → Y → ℝ),
  (∀ j, K.IsAssociatedSection (R j) (g j)) → (∀ j, K.IsSmoothFamily (g j)) → (∀ j, K.IsSmoothFamily fun _ => w j) →
  ∃ N : K.Multisection, ∀ i y u, u ∈ N.values i y ↔
    ∃ v : J → StandardInnerSpace r, (∀ j, v j ∈ (M j).values (g j i y)) ∧ u = ∑ j, w j y • v j

structure EndConditions {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y) (α : Type) (E : α → Type)
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)] (R : ∀ a, OrthogonalRep r (E a))
    (ι : ∀ a, K.chartIndexType → Y → E a) (ε : ℝ) (Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)) : Prop where
  isAssociatedSection : ∀ a, K.IsAssociatedSection (R a) (ι a)
  continuousOn : ∀ a i, ContinuousOn (ι a i) (K.chart i).source
  threshold_pos : 0 < ε
  exists_tendsto_limit : ∀ 𝒰 : Ultrafilter (K.chartIndexType × Y), Tendsto Prod.snd (𝒰 : Filter (K.chartIndexType × Y)) (cocompact Y) →
    (∀ᶠ p in (𝒰 : Filter (K.chartIndexType × Y)), p.2 ∈ (K.chart p.1).source ∧ K.time p.2 ∈ Icc (0 : ℝ) 1 ∧
      ‖K.localSection p.1 p.2‖ ≤ ε) →
    ∃ l ∈ Λ, Tendsto (fun p : K.chartIndexType × Y => (K.time p.2, K.localSection p.1 p.2, fun a => ι a p.1 p.2))
      (𝒰 : Filter (K.chartIndexType × Y)) (𝓝 l)
  limit_hasDiscreteStabilizer : ∀ l ∈ Λ, l.2.1 = 0 → l.1 ≠ 0 ∧ l.1 ≠ 1 ∧ ∃ a, (R a).HasDiscreteStabilizer (l.2.2 a)
  exists_lowerDimensional_parametrization : ∃ (N : Type) (_ : Countable N) (d : N → ℕ) (A : ∀ n, Set (StandardInnerSpace (d n)))
    (cs : ∀ n, StandardInnerSpace (d n) → StandardInnerSpace r) (c : ∀ n, StandardInnerSpace (d n) → ∀ a, E a),
    (∀ n, d n < r ∧ (∀ x ∈ A n, ∃ L, ∃ U ∈ 𝓝[A n] x, LipschitzOnWith L (cs n) U) ∧
      ∀ a, ∀ x ∈ A n, ∃ L, ∃ U ∈ 𝓝[A n] x, LipschitzOnWith L (fun z => c n z a) U) ∧
    ∀ l ∈ Λ, ∃ n, ∃ x ∈ A n, ∃ g ∈ unitary (StandardInnerSpaceEnd r),
      l.2.1 = g (cs n x) ∧ ∀ a, l.2.2 a = (R a).toFun g (c n x a)

def SignedCountInvariance : Prop := ∀ (r : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  (K : FibredBundleSection r Y) (α : Type) (E : α → Type) [∀ a, NormedAddCommGroup (E a)]
  [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)] (R : ∀ a, OrthogonalRep r (E a))
  (ι : ∀ a, K.chartIndexType → Y → E a) (ε : ℝ) (Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)), EndConditions K α E R ι ε Λ →
  K.IsRegularSlice 0 → K.IsRegularSlice 1 → K.signedZeroCount 0 = K.signedZeroCount 1

end MonopoleEquations
