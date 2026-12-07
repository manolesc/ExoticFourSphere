import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeFlowProduct
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.EmbeddedCompactDomain
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntegerMatrixReindex

open scoped Manifold Topology ContDiff
open Set Function Filter Matrix
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.IntegerMatrix

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

def CriticalPointOfIndex (i : ℕ) : Type u := {z : C.total // ∃ hz : z ∈ T.criticalSet, T.index z hz = i}

instance instFiniteCriticalPointOfIndex (i : ℕ) : Finite (T.CriticalPointOfIndex i) :=
  (T.finite_criticalSet.subset (fun z (hz : ∃ hz : z ∈ T.criticalSet, T.index z hz = i) => hz.1)).to_subtype

instance instFintypeCriticalPointOfIndex (i : ℕ) : Fintype (T.CriticalPointOfIndex i) := Fintype.ofFinite _

instance instDecidableEqCriticalPointOfIndex (i : ℕ) : DecidableEq (T.CriticalPointOfIndex i) := Classical.typeDecidableEq _

variable {T}

namespace CriticalPointOfIndex

variable {i : ℕ} (z : T.CriticalPointOfIndex i)

lemma mem_criticalSet : (z.1 : C.total) ∈ T.criticalSet := z.2.1
lemma index_eq : T.index z.1 z.mem_criticalSet = i := z.2.2
lemma mem_manifoldInterior : (z.1 : C.total) ∈ (𝓡∂ (n + 1)).interior C.total := T.criticalSet_subset_interior z.mem_criticalSet
def toInterior : ManifoldInterior n C.total := ⟨z.1, z.mem_manifoldInterior⟩
@[simp] lemma coe_toInterior : (z.toInterior : C.total) = z.1 := rfl

end CriticalPointOfIndex

def criticalPointOfIndexEquiv {T T₁ : C.NondegenerateHeightFunction} (hcrit : T₁.criticalSet = T.criticalSet)
    (hidx : ∀ z (hz : z ∈ T₁.criticalSet), T₁.index z hz = T.index z (hcrit ▸ hz)) (i : ℕ) :
    T.CriticalPointOfIndex i ≃ T₁.CriticalPointOfIndex i :=
  Equiv.subtypeEquivRight fun z => by
    constructor
    · rintro ⟨hz, e⟩
      exact ⟨hcrit ▸ hz, by rw [hidx]; exact e⟩
    · rintro ⟨hz, e⟩
      exact ⟨hcrit ▸ hz, by rw [← hidx]; exact e⟩

@[simp] lemma criticalPointOfIndexEquiv_coe {T T₁ : C.NondegenerateHeightFunction} (hcrit : T₁.criticalSet = T.criticalSet)
    (hidx : ∀ z (hz : z ∈ T₁.criticalSet), T₁.index z hz = T.index z (hcrit ▸ hz)) {i : ℕ} (z : T.CriticalPointOfIndex i) :
    ((criticalPointOfIndexEquiv hcrit hidx i z).1 : C.total) = z.1 := rfl

end NondegenerateHeightFunction

open NondegenerateHeightFunction

structure LowestIndexLayer (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun) (lam0 : ℕ) where
  interiorSetup : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  setup_fun_eq : interiorSetup.heightFunction = T.toFun ∘ Subtype.val
  setup_field_eq : interiorSetup.vectorField = ξ.vectorField
  level : ℝ
  [isRegularValue_level : RegularValuePreimage.IsRegularValue n interiorSetup.heightFunction level]
  level_separates_lowest_index : ∀ z (hz : z ∈ T.criticalSet), lam0 ≤ T.index z hz ∧ (T.index z hz = lam0 → T.toFun z < level) ∧
    (T.index z hz ≠ lam0 → level < T.toFun z)
  value_lt_value_of_index_lt : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z'
  nonempty_critOfLowestIndex : Nonempty (T.CriticalPointOfIndex lam0)
  unstableSphereDim : ℕ
  lowestIndex_add_unstableSphereDim_succ_eq_finrank : lam0 + (unstableSphereDim + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  lowestIndex_succ_add_unstableSphereDim_eq_finrank : (lam0 + 1) + unstableSphereDim = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  unstableSphereDim_add_lowestIndex : unstableSphereDim + lam0 = n
  criticalPointBelowLevel : ∀ p : T.CriticalPointOfIndex lam0, interiorSetup.CriticalPointBelowLevel p.toInterior level
  lowerIndexChart : ∀ p : T.CriticalPointOfIndex lam0, interiorSetup.AdaptedChart p.toInterior lam0
  lowerOuterRadius : T.CriticalPointOfIndex lam0 → ℝ
  lowerInnerRadius : T.CriticalPointOfIndex lam0 → ℝ
  unstableSphereRadii : ∀ p, (lowerIndexChart p).UnstableSphereRadii level (lowerOuterRadius p) (lowerInnerRadius p)
  criticalPointAboveLevel : ∀ q : T.CriticalPointOfIndex (lam0 + 1), interiorSetup.CriticalPointAboveLevel q.toInterior level
  upperIndexChart : ∀ q : T.CriticalPointOfIndex (lam0 + 1), interiorSetup.AdaptedChart q.toInterior (lam0 + 1)
  upperOuterRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  upperInnerRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  stableSphereRadii : ∀ q, (upperIndexChart q).StableSphereRadii level (upperOuterRadius q) (upperInnerRadius q)
  isTransverse_unstableSphere : ∀ p q, IsTransverse (𝓡 unstableSphereDim) (𝓡 lam0) (𝓡 n) ((criticalPointBelowLevel p).unstableSphere (lowerIndexChart p) lowestIndex_add_unstableSphereDim_succ_eq_finrank (unstableSphereRadii p))
    ((criticalPointAboveLevel q).stableSphere (upperIndexChart q) lowestIndex_succ_add_unstableSphereDim_eq_finrank (stableSphereRadii q))
  unstableSphereOrientation : T.CriticalPointOfIndex lam0 → ContinuousTangentOrientation unstableSphereDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin (unstableSphereDim + 1))) 1)
  stableSphereOrientation : T.CriticalPointOfIndex (lam0 + 1) → ContinuousTangentOrientation lam0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1)
  levelOrientation : ContinuousTangentOrientation n ↥(interiorSetup.heightFunction ⁻¹' {level})

attribute [instance] LowestIndexLayer.isRegularValue_level

namespace LowestIndexLayer

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0)

def intersectionMatrix : Matrix (T.CriticalPointOfIndex lam0) (T.CriticalPointOfIndex (lam0 + 1)) ℤ := fun p q =>
  intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation ((D.criticalPointBelowLevel p).unstableSphere (D.lowerIndexChart p) D.lowestIndex_add_unstableSphereDim_succ_eq_finrank (D.unstableSphereRadii p))
    ((D.criticalPointAboveLevel q).stableSphere (D.upperIndexChart q) D.lowestIndex_succ_add_unstableSphereDim_eq_finrank (D.stableSphereRadii q)) D.unstableSphereDim_add_lowestIndex

end LowestIndexLayer

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
