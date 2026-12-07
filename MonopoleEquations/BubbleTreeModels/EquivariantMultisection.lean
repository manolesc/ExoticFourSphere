import Mathlib
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

abbrev StandardInnerSpace (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev StandardInnerSpaceEnd (r : ℕ) := StandardInnerSpace r →L[ℝ] StandardInnerSpace r

structure OrthogonalRep (r : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  toFun : StandardInnerSpaceEnd r → (E →L[ℝ] E)
  contDiff : ContDiff ℝ ∞ toFun
  map_one : toFun 1 = 1
  map_mul : ∀ g h, toFun (g * h) = toFun g * toFun h
  norm_map_of_mem_unitary : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e, ‖toFun g e‖ = ‖e‖

namespace OrthogonalRep
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)
def HasDiscreteStabilizer (e : E) : Prop := ∀ ξ : StandardInnerSpaceEnd r, star ξ = -ξ → fderiv ℝ R.toFun 1 ξ e = 0 → ξ = 0
end OrthogonalRep

structure EquivariantMultisection {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E) where
  numBranches : ℕ
  numBranches_pos : 0 < numBranches
  values : E → Multiset (StandardInnerSpace r)
  values_map_eq_map_values : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e, values (R.toFun g e) = (values e).map g
  exists_smooth_local_branches : ∀ e₀, ∃ (U : Set E) (b : Fin numBranches → E → StandardInnerSpace r), IsOpen U ∧ e₀ ∈ U ∧
    (∀ j, ContDiffOn ℝ ∞ (b j) U) ∧ ∀ e ∈ U, values e = (Finset.univ.val.map fun j => b j e)
  norm_le_one_of_mem_values : ∀ e, ∀ v ∈ values e, ‖v‖ ≤ 1

def ExistsSmoothSlice : Prop := ∀ (r : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : OrthogonalRep r E) (e₀ : E), R.HasDiscreteStabilizer e₀ →
  ∃ (δ : ℝ) (Γ : Finset (StandardInnerSpaceEnd r)) (S : Set E), 0 < δ ∧ e₀ ∈ S ∧ S ⊆ ball e₀ δ ∧
    (∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀) ∧
    (∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ S, R.toFun g e ∈ S ↔ g ∈ Γ) ∧
    IsOpen {e | ∃ g ∈ unitary (StandardInnerSpaceEnd r), ∃ x ∈ S, e = R.toFun g x} ∧
    (∀ c, 0 < c → c < δ → IsCompact (S ∩ closedBall e₀ c)) ∧
    ∀ g₁ ∈ unitary (StandardInnerSpaceEnd r), ∀ x₁ ∈ S, ∃ (U : Set E) (k : E → StandardInnerSpaceEnd r), IsOpen U ∧ R.toFun g₁ x₁ ∈ U ∧
      ContDiffOn ℝ ∞ k U ∧ k (R.toFun g₁ x₁) = g₁ ∧
      ∀ e ∈ U, k e ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun (star (k e)) e ∈ S

def ExistsSpanningMultisections : Prop := ∀ (r : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : OrthogonalRep r E) (e₀ : E), R.HasDiscreteStabilizer e₀ →
  ∃ (n : ℕ) (M : Fin n → EquivariantMultisection R) (O : Set E), IsOpen O ∧ e₀ ∈ O ∧
    (∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ O, R.toFun g e ∈ O) ∧
    ∀ e ∈ O, ∀ v : Fin n → StandardInnerSpace r, (∀ i, v i ∈ (M i).values e) → Submodule.span ℝ (range v) = ⊤

def VolumeVanishingParametersEqZero : Prop := ∀ (d r : ℕ) (I : Type) [Fintype I] (A : Set (StandardInnerSpace d)) (s : StandardInnerSpace d → StandardInnerSpace r)
  (v : I → StandardInnerSpace d → StandardInnerSpace r), d < r → (∀ a ∈ A, ∃ K, ∃ U ∈ 𝓝[A] a, LipschitzOnWith K s U ∧
    ∀ i, LipschitzOnWith K (v i) U) →
  volume {w : EuclideanSpace ℝ I | ∃ a ∈ A, Submodule.span ℝ (range fun i => v i a) = ⊤ ∧
    s a + ∑ i, w i • v i a = 0} = 0

def DeterminantIsNullLagrangian : Prop := ∀ (n : ℕ) (U : Set (StandardInnerSpace n)) (F : StandardInnerSpace n → StandardInnerSpace n) (f : StandardInnerSpace n → ℝ) (i : Fin n),
  IsOpen U → ContDiffOn ℝ ∞ F U → ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
  ∫ x in tsupport f, (fderiv ℝ (fun y => F y + (f y - F y i) • EuclideanSpace.single i (1 : ℝ)) x).det = 0

abbrev MomentSpaceOfOrder (r L j : ℕ) := EuclideanSpace ℝ (Fin j → Fin r × Fin L)
abbrev FrameSamples (r L : ℕ) := EuclideanSpace ℝ (Fin r × Fin L)
def FrameSamples.tensorPower {r L : ℕ} (j : ℕ) (X : FrameSamples r L) : MomentSpaceOfOrder r L j := WithLp.toLp 2 fun I => ∏ i, X (I i)
def StandardInnerSpaceEnd.entry {r : ℕ} (g : StandardInnerSpaceEnd r) (a b : Fin r) : ℝ := g (EuclideanSpace.single b 1) a
def FrameSamples.act {r L : ℕ} (g : StandardInnerSpaceEnd r) (X : FrameSamples r L) : FrameSamples r L :=
  WithLp.toLp 2 fun p => ∑ b, g.entry p.1 b * X (b, p.2)
abbrev MomentSpaceUpToOrder (r L J : ℕ) := EuclideanSpace ℝ (Σ j : Fin (J + 1), (Fin j → Fin r × Fin L))
def FrameSamples.moments {r L : ℕ} (J : ℕ) (X : FrameSamples r L) : MomentSpaceUpToOrder r L J := WithLp.toLp 2 fun I => ∏ i, X (I.2 i)
def MomentSpaceUpToOrder.act {r L J : ℕ} (g : StandardInnerSpaceEnd r) : MomentSpaceUpToOrder r L J →L[ℝ] MomentSpaceUpToOrder r L J := LinearMap.toContinuousLinearMap
  { toFun := fun m => WithLp.toLp 2 fun I =>
      ∑ b : Fin I.1 → Fin r, (∏ i, g.entry (I.2 i).1 (b i)) * m ⟨I.1, fun i => (b i, (I.2 i).2)⟩
    map_add' := fun x y => by ext I; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by ext I; simp [Finset.mul_sum, mul_left_comm] }

def ExistsMomentRepresentation : Prop := ∀ r L J : ℕ, ∃ R : OrthogonalRep r (MomentSpaceUpToOrder r L J), (∀ g, R.toFun g = MomentSpaceUpToOrder.act g) ∧
  ∀ g X, FrameSamples.moments J (FrameSamples.act g X) = R.toFun g (FrameSamples.moments (L := L) J X)

def NoOneParameterOrbits {r L : ℕ} (N : Set (FrameSamples r L)) : Prop :=
  ∀ X ∈ N, ∀ ξ : StandardInnerSpaceEnd r, star ξ = -ξ → (∀ t : ℝ, FrameSamples.act (NormedSpace.exp (t • ξ)) X ∈ N) → ξ = 0

def ClosedBallsNoOneParameterOrbits : Prop := ∀ (r L : ℕ) (F : Finset (FrameSamples r L)),
  (∀ X ∈ F, ∀ c : Fin r → ℝ, (∀ l, ∑ a, c a * X (a, l) = 0) → c = 0) →
  ∃ δ > 0, NoOneParameterOrbits (⋃ X ∈ F, closedBall X δ)

def MomentsHaveDiscreteStabilizer : Prop := ∀ (r L : ℕ) (N : Set (FrameSamples r L)) (Θ : Type) [MeasurableSpace Θ] (μ : Measure Θ)
  (w : Θ → ℝ) (X : Θ → FrameSamples r L), IsCompact N → NoOneParameterOrbits N → Integrable w μ → (∀ θ, 0 ≤ w θ) →
  0 < ∫ θ, w θ ∂μ → AEStronglyMeasurable X μ → (∀ θ, w θ ≠ 0 → X θ ∈ N) →
  ∃ J, ∀ R : OrthogonalRep r (MomentSpaceUpToOrder r L J), (∀ g, R.toFun g = MomentSpaceUpToOrder.act g) →
    R.HasDiscreteStabilizer (∫ θ, w θ • FrameSamples.moments J (X θ) ∂μ)

end MonopoleEquations
