import FourManifoldQuotient.CellHolonomy.Holonomy
import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses

open scoped Manifold ContDiff
open Set Metric

namespace FourManifoldQuotient

def CodimTwoHolonomyExtension : Prop :=
  ∀ (B G : Type) [TopologicalSpace B] [Group G] (H : Holonomy (B × ↥(ball (0 : ℂ) 1)) G)
    (K : Set G) (U : Set (B × ↥(ball (0 : ℂ) 1))), (∀ p ∈ U, (p.2 : ℂ) ≠ 0) →
    H.ValuedIn K U {p | (p.2 : ℂ) ≠ 0} → H.ValuedIn K U univ

def MeridianGenerates {Y : Type} [TopologicalSpace Y] (b : CircleProdCircle × ℂ → Y) : Prop :=
  PathConnectedSpace ↥(zeroSectionTorus b)ᶜ ∧ ∃ (t : CircleProdCircle) (x : ↥(zeroSectionTorus b)ᶜ) (μ : Path x x),
    (∀ s, (μ s).1 = b (t, (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) ∧
    ∀ (G : Type) [Group G] (H : Holonomy ↥(zeroSectionTorus b)ᶜ G) (γ : Path x x), H.toFun γ ∈ Subgroup.zpowers (H.toFun μ)

def FillingSimplyConnected : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyPathConnectedSpace Y] (b : CircleProdCircle × ℂ → Y),
    IsTorusTubeEmbedding b → MeridianGenerates b →
    SimplyConnectedSpace Y ∧ ∀ x : ↥(zeroSectionTorus b)ᶜ, IsCyclic (FundamentalGroup ↥(zeroSectionTorus b)ᶜ x)

end FourManifoldQuotient
