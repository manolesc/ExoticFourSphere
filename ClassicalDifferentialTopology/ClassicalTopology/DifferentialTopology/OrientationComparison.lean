import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumberSymmetry

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ContinuousTangentOrientation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (o o' : ContinuousTangentOrientation n M)

lemma eventually_eq_iff (x : M) : ∀ᶠ y in 𝓝 x, (o.1 y = o'.1 y ↔ o.1 x = o'.1 x) := by
  filter_upwards [o.2 x, o'.2 x] with y hy hy'
  obtain ⟨h1, e1⟩ := hy
  obtain ⟨h2, e2⟩ := hy'
  constructor
  · intro h
    rw [h] at e1
    exact (Orientation.map (Fin n) _).injective (e1.symm.trans e2)
  · intro h
    rw [h] at e1
    exact (Orientation.map (Fin n) _).injective (e1.trans e2.symm)

theorem isClopen_setOf_eq : IsClopen {x : M | o.1 x = o'.1 x} := by
  constructor
  · refine ⟨isOpen_iff_mem_nhds.2 fun x (hx : ¬ o.1 x = o'.1 x) => ?_⟩
    filter_upwards [eventually_eq_iff o o' x] with y hy
    exact fun h => hx (hy.1 h)
  · refine isOpen_iff_mem_nhds.2 fun x (hx : o.1 x = o'.1 x) => ?_
    filter_upwards [eventually_eq_iff o o' x] with y hy
    exact hy.2 hx

theorem eq_on_of_isPreconnected {S : Set M} (hS : IsPreconnected S) {x₀ : M} (hx₀ : x₀ ∈ S) (h : o.1 x₀ = o'.1 x₀) :
    ∀ y ∈ S, o.1 y = o'.1 y := by
  intro y hy
  exact hS.subset_isClopen (isClopen_setOf_eq o o') ⟨x₀, hx₀, h⟩ hy

lemma apply_eq_or_eq_neg (x : M) : o.1 x = o'.1 x ∨ o.1 x = -o'.1 x :=
  Orientation.eq_or_eq_neg _ _ (by rw [Fintype.card_fin, finrank_tangentSpace])

theorem eq_on_or_eq_neg_on_of_isPreconnected {S : Set M} (hS : IsPreconnected S) :
    (∀ y ∈ S, o.1 y = o'.1 y) ∨ (∀ y ∈ S, o.1 y = -o'.1 y) := by
  by_cases h : ∃ x₀ ∈ S, o.1 x₀ = o'.1 x₀
  · obtain ⟨x₀, hx₀, h0⟩ := h
    exact Or.inl (eq_on_of_isPreconnected o o' hS hx₀ h0)
  · refine Or.inr fun y hy => (apply_eq_or_eq_neg o o' y).resolve_left ?_
    intro hy'
    exact h ⟨y, hy, hy'⟩

theorem exists_unit_basisSign_eq {S : Set M} (hS : IsPreconnected S) :
    ∃ u : ℤˣ, ∀ y ∈ S, ∀ (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)), basisSign b (o.1 y) = (u : ℤ) * basisSign b (o'.1 y) := by
  rcases eq_on_or_eq_neg_on_of_isPreconnected o o' hS with h | h
  · exact ⟨1, fun y hy b => by rw [h y hy, Units.val_one, one_mul]⟩
  · exact ⟨-1, fun y hy b => by rw [h y hy, basisSign_neg, Units.val_neg, Units.val_one, neg_one_mul]⟩

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ContinuousTangentOrientation
