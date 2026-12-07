import FourManifoldQuotient.FourManifolds.ClosedFourManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open scoped Manifold ContDiff Topology
open Set Metric

namespace FourManifoldQuotient

abbrev ComplexTwoSpace : Type := ℂ × ℂ
noncomputable abbrev modelComplexTwoSpace := 𝓘(ℝ, ComplexTwoSpace)

def IsSmoothLocalDiffeomorphAt (φ : ComplexTwoSpace → ComplexTwoSpace) (u : ComplexTwoSpace) : Prop := IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ φ u

def IsLocallyDiffeomorphGraph {ι : Type} (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) : Prop :=
  ∀ a b, R a b → ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ a.2 ∧ φ a.2 = b.2 ∧ ∀ᶠ u in 𝓝 a.2, R (a.1, u) (b.1, φ u)

structure IsEtaleEquivalence {ι : Type} (U : ι → Set ComplexTwoSpace) (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  mem_of_rel : ∀ a b, R a b → a.2 ∈ U a.1 ∧ b.2 ∈ U b.1
  refl_of_mem : ∀ i, ∀ u ∈ U i, R (i, u) (i, u)
  symm : ∀ a b, R a b → R b a
  trans : ∀ a b c, R a b → R b c → R a c
  isLocallyDiffeomorphGraph : IsLocallyDiffeomorphGraph R
  locally_free : ∀ i, ∀ u ∈ U i, ∃ W ∈ 𝓝 u, ∀ v ∈ W, ∀ v' ∈ W, R (i, v) (i, v') → v = v'
  eventually_not_rel_of_not_rel : ∀ i j, ∀ u ∈ U i, ∀ v ∈ U j, ¬ R (i, u) (j, v) →
    ∃ W ∈ 𝓝 u, ∃ W' ∈ 𝓝 v, ∀ u' ∈ W, ∀ v' ∈ W', ¬ R (i, u') (j, v')

def IdentityRel {ι : Type} (U : ι → Set ComplexTwoSpace) (a b : ι × ComplexTwoSpace) : Prop := a.2 ∈ U a.1 ∧ a = b

def FoldedRel {ι : Type} (R Φ : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) (a b : ι × ComplexTwoSpace) : Prop :=
  R a b ∨ ∃ a' b', R a a' ∧ Φ a' b' ∧ R b' b

structure IsFoldingInvolution {ι : Type} (U : ι → Set ComplexTwoSpace) (R Φ : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) (h : ι × ComplexTwoSpace → ℝ) :
    Prop where
  continuousOn_height : ∀ i, ContinuousOn (fun u => h (i, u)) (U i)
  neg_one_lt_height : ∀ i, ∀ u ∈ U i, -1 < h (i, u)
  height_eq_of_rel : ∀ a b, R a b → h a = h b
  mem_height_of_fold : ∀ a b, Φ a b → a.2 ∈ U a.1 ∧ b.2 ∈ U b.1 ∧ h a < 1 ∧ h b = - h a
  isLocallyDiffeomorphGraph : IsLocallyDiffeomorphGraph Φ
  exists_fold_of_height_lt_one : ∀ i, ∀ u ∈ U i, h (i, u) < 1 → ∃ a' b, R (i, u) a' ∧ Φ a' b
  rel_of_fold_of_rel : ∀ a a' b b', Φ a b → Φ a' b' → R a a' → R b b'
  exists_fold_symm : ∀ a b, Φ a b → ∃ b' a', R b b' ∧ Φ b' a' ∧ R a' a
  not_rel_of_fold : ∀ a b, Φ a b → ¬ R a b

def EtalePreservedByFolding : Prop :=
  (∀ (ι : Type) (U : ι → Set ComplexTwoSpace), (∀ i, IsOpen (U i)) → IsEtaleEquivalence U (IdentityRel U)) ∧
  ∀ (ι : Type) (U : ι → Set ComplexTwoSpace) (R Φ : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) (h : ι × ComplexTwoSpace → ℝ),
    IsEtaleEquivalence U R → IsFoldingInvolution U R Φ h → IsEtaleEquivalence U (FoldedRel R Φ)

structure IsQuotientPresentation {ι : Type} (U : ι → Set ComplexTwoSpace) (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] (e : ι → ComplexTwoSpace → Y) : Prop where
  isLocalDiffeomorphAt : ∀ i, ∀ u ∈ U i, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ (e i) u
  eq_iff_rel : ∀ i j, ∀ u ∈ U i, ∀ v ∈ U j, e i u = e j v ↔ R (i, u) (j, v)
  exists_eq : ∀ y, ∃ i, ∃ u ∈ U i, e i u = y

def ExistsClosedManifoldQuotient : Prop :=
  ∀ (ι : Type) [Finite ι] (U : ι → Set ComplexTwoSpace) (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop), IsEtaleEquivalence U R →
    (∃ i, (U i).Nonempty) →
    (∃ C : ι → Set ComplexTwoSpace, (∀ i, IsCompact (C i) ∧ C i ⊆ U i) ∧
      ∀ i, ∀ u ∈ U i, ∃ j, ∃ v ∈ C j, R (i, u) (j, v)) →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace RealFourSpace Y) (_ : ClosedFourManifold Y)
      (_ : SecondCountableTopology Y) (e : ι → ComplexTwoSpace → Y), IsQuotientPresentation U R e

def LocalDiffeomorphCriteria : Prop :=
  (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (φ : E → F) (u : E),
    (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ φ v) → Function.Bijective (fderiv ℝ φ u) →
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ u) ∧
  (∀ (φ ψ : ComplexTwoSpace → ComplexTwoSpace) (u : ComplexTwoSpace), (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ φ v ∧ ψ (φ v) = v) →
    (∀ᶠ v in 𝓝 (φ u), ContDiffAt ℝ ∞ ψ v) → IsSmoothLocalDiffeomorphAt φ u) ∧
  ∀ (k : ℂ → ℂ) (L : NNReal), ContDiff ℝ ∞ k → LipschitzWith L k →
    ∃ g : ComplexTwoSpace → ℂ, (∀ z w : ℂ, ‖z‖ * L < 1 → g (z, w + z * k w) = w ∧
      g (z, w) + z * k (g (z, w)) = w ∧ ContDiffAt ℝ ∞ g (z, w))

structure TubularInvolution (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] where
  involution : X → X
  tube : CircleProdCircle × ℂ → X
  involution_involution : ∀ x, involution (involution x) = x
  contMDiff_involution : ContMDiff (𝓡 4) (𝓡 4) ∞ involution
  involution_eq_self_iff : ∀ x, involution x = x ↔ ∃ t, tube (t, 0) = x
  involution_tube_eq_tube_neg : ∀ t z, ‖z‖ < 1 → involution (tube (t, z)) = tube (t, -z)
  tube_injOn : InjOn tube (univ ×ˢ ball 0 1)
  tube_isLocalDiffeomorphAt : ∀ t z, ‖z‖ < 1 → IsLocalDiffeomorphAt modelWithCornersTorusComplex (𝓡 4) ∞ tube (t, z)

noncomputable def phase (z : ℂ) : Circle := Circle.exp (Complex.arg z)

noncomputable def fillingGluingMap (A : Matrix (Fin 2) (Fin 2) ℤ) (p : CircleProdCircle × ℂ) : CircleProdCircle × ℂ :=
  ((p.1.1, p.1.2 ^ A 0 0 * phase p.2 ^ A 0 1), (‖p.2‖ : ℂ) * (p.1.2 ^ A 1 0 * phase p.2 ^ A 1 1 : Circle))

structure QuotientFilling {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (Sg : Type) [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg] where
  quotientMap : X → Sg
  solidTorusMap : CircleProdCircle × ℂ → Sg
  quotientMap_isLocalDiffeomorphAt : ∀ x, c.involution x ≠ x → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ quotientMap x
  quotientMap_eq_iff : ∀ x y, c.involution x ≠ x → c.involution y ≠ y → (quotientMap x = quotientMap y ↔ y = x ∨ y = c.involution x)
  solidTorusMap_injOn : InjOn solidTorusMap (univ ×ˢ ball 0 1)
  solidTorusMap_isLocalDiffeomorphAt : ∀ t v, ‖v‖ < 1 → IsLocalDiffeomorphAt modelWithCornersTorusComplex (𝓡 4) ∞ solidTorusMap (t, v)
  quotientMap_ne_solidTorusMap_zero : ∀ x t, c.involution x ≠ x → quotientMap x ≠ solidTorusMap (t, 0)
  exists_eq_quotientMap_or_solidTorusMap_zero : ∀ y, (∃ x, c.involution x ≠ x ∧ quotientMap x = y) ∨ ∃ t, solidTorusMap (t, 0) = y
  solidTorusMap_eq_quotientMap_tube : ∀ t v t' z, v ≠ 0 → ‖v‖ < 1 → fillingGluingMap A (t, v) = (t', z ^ 2) → solidTorusMap (t, v) = quotientMap (c.tube (t', z))

def QuotientFillingExists : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (c : TubularInvolution X)
    (A : Matrix (Fin 2) (Fin 2) ℤ), (A.det = 1 ∨ A.det = -1) →
    ∃ (Sg : Type) (_ : TopologicalSpace Sg) (_ : ChartedSpace RealFourSpace Sg) (_ : ClosedFourManifold Sg)
      (_ : SecondCountableTopology Sg), Nonempty (QuotientFilling c A Sg)

end FourManifoldQuotient
