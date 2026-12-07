import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.Complex.Circle

open Set

namespace FourManifoldQuotient

structure Holonomy (X : Type) [TopologicalSpace X] (G : Type) [Group G] where
  toFun : ∀ {a b : X}, Path a b → G
  eq_of_homotopic : ∀ {a b : X} {γ δ : Path a b}, γ.Homotopic δ → toFun γ = toFun δ
  map_trans : ∀ {a b c : X} (γ : Path a b) (δ : Path b c), toFun (γ.trans δ) = toFun γ * toFun δ

namespace Holonomy
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

def comap (H : Holonomy X G) (f : C(Y, X)) : Holonomy Y G where
  toFun γ := H.toFun (γ.map f.continuous)
  eq_of_homotopic hh := H.eq_of_homotopic (hh.map f)
  map_trans γ δ := by rw [Path.map_trans, H.map_trans]

def gaugeTransform (H : Holonomy X G) (g : X → G) : Holonomy X G where
  toFun {a b} γ := g a * H.toFun γ * (g b)⁻¹
  eq_of_homotopic hh := by rw [H.eq_of_homotopic hh]
  map_trans γ δ := by rw [H.map_trans]; simp [mul_assoc]

def ValuedIn (H : Holonomy X G) (S : Set G) (U V : Set X) : Prop :=
  ∀ ⦃a b : X⦄ (γ : Path a b), a ∈ U → b ∈ U → (∀ t, γ t ∈ V) → H.toFun γ ∈ S

end Holonomy

def ExistsUniversalHolonomy : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
    ∃ H : Holonomy X (FundamentalGroup X x),
      (∀ g, ∃ γ : Path x x, H.toFun γ = g) ∧
      (∀ γ δ : Path x x, H.toFun γ = H.toFun δ → γ.Homotopic δ)

def SubgroupHolonomyOfLocalHomeomorphCover : Prop :=
  ∀ (X G : Type) [TopologicalSpace X] [LocallyPathConnectedSpace X] [Group G] (H : Holonomy X G)
    (K : Subgroup G) (U : Set X) (ι : Type) (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    (c : ∀ i, C(Y i, X)), Dense U → (∀ i, IsLocalHomeomorph (c i)) →
    (∀ x, ∃ i y, c i y = x) → (∀ i, (H.comap (c i)).ValuedIn K (c i ⁻¹' U) univ) →
    H.ValuedIn K U univ

end FourManifoldQuotient
