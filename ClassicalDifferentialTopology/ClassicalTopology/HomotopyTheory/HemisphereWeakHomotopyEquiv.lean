import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereDecomposition
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Metric
open scoped unitInterval Topology ContinuousMap

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {X : Type*} [TopologicalSpace X] {K E : Set X}

def preimageValHomeomorph (h : E ⊆ K) : ↥(Subtype.val ⁻¹' E : Set ↥K) ≃ₜ ↥E where
  toFun z := ⟨z.1.1, z.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] lemma preimageValHomeomorph_apply_coe (h : E ⊆ K) (z : ↥(Subtype.val ⁻¹' E : Set ↥K)) :
    (preimageValHomeomorph h z : X) = z.1.1 := rfl

@[simp] lemma preimageValHomeomorph_symm_apply_coe_coe (h : E ⊆ K) (x : ↥E) :
    (((preimageValHomeomorph h).symm x : ↥K) : X) = x.1 := rfl

def preimageValHomeomorphInter (K E : Set X) : ↥(Subtype.val ⁻¹' E : Set ↥K) ≃ₜ ↥(K ∩ E) where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] lemma preimageValHomeomorphInter_apply_coe (K E : Set X)
    (z : ↥(Subtype.val ⁻¹' E : Set ↥K)) : (preimageValHomeomorphInter K E z : X) = z.1.1 := rfl

@[simp] lemma preimageValHomeomorphInter_symm_apply_coe_coe (K E : Set X) (x : ↥(K ∩ E)) :
    (((preimageValHomeomorphInter K E).symm x : ↥K) : X) = x.1 := rfl

end

section

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem _root_.Homeomorph.toHomotopyEquiv_toFun (e : X ≃ₜ Y) :
    e.toHomotopyEquiv.toFun = (e : C(X, Y)) := rfl

theorem _root_.Homeomorph.isWeakHomotopyEquiv (e : X ≃ₜ Y) : IsWeakHomotopyEquiv (e : C(X, Y)) :=
  e.toHomotopyEquiv.isWeakHomotopyEquiv

end

namespace Hemisphere

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology (unitSphere)

variable {n : ℕ} {ε : ℝ}

instance instContractibleSpaceClosedUnitBall (k : ℕ) :
    ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩

theorem contractibleSpace_closedHemisphere (hε : ε = 1 ∨ ε = -1) : ContractibleSpace ↥(closedHemisphere n ε) :=
  (closedHemisphereHomeomorphClosedBall hε).contractibleSpace

instance instContractibleSpaceClosedUpper : ContractibleSpace ↥(closedUpper n) := contractibleSpace_closedHemisphere (Or.inl rfl)
instance instContractibleSpaceClosedLower : ContractibleSpace ↥(closedLower n) := contractibleSpace_closedHemisphere (Or.inr rfl)

section

def equatorToClosedHemispherePunctured (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε) :
    C(↥(Subtype.val ⁻¹' equator n : Set ↥(closedHemisphere n ε)),
      ↥(Subtype.val ⁻¹' (closedHemisphere n ε \ {p}) : Set ↥(closedHemisphere n ε))) where
  toFun z := ⟨z.1, z.1.2, fun h => ne_of_mem_equator hp z.2 h⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] lemma equatorToClosedHemispherePunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (z : ↥(Subtype.val ⁻¹' equator n : Set ↥(closedHemisphere n ε))) :
    (equatorToClosedHemispherePunctured p hp z : ↥(closedHemisphere n ε)) = z.1 := rfl

theorem isWeakHomotopyEquiv_of_inclusion_equator_closedHemispherePunctured (hε : ε = 1 ∨ ε = -1)
    (p : unitSphere (n + 1)) (hp : p ∈ openHemisphere n ε)
    (f : C(↥(Subtype.val ⁻¹' equator n : Set ↥(closedHemisphere n ε)),
      ↥(Subtype.val ⁻¹' (closedHemisphere n ε \ {p}) : Set ↥(closedHemisphere n ε))))
    (hf : ∀ z, ((f z : ↥(closedHemisphere n ε)) : unitSphere (n + 1)) = z.1.1) : IsWeakHomotopyEquiv f := by
  let e₁ := preimageValHomeomorph (X := unitSphere (n + 1)) (equator_subset_closedHemisphere (n := n) ε)
  let e₂ := preimageValHomeomorph (X := unitSphere (n + 1)) (diff_subset (s := closedHemisphere n ε) (t := {p}))
  have hcomp : f = ((e₂.symm : C(_, _)).comp (equatorHomotopyEquivPunctured hε p hp).toFun).comp
      (e₁ : C(_, _)) := by
    apply ContinuousMap.ext; intro z
    apply Subtype.ext; apply Subtype.ext
    exact hf z
  rw [hcomp]
  exact (e₂.symm.isWeakHomotopyEquiv.comp (equatorHomotopyEquivPunctured hε p hp).isWeakHomotopyEquiv).comp
    e₁.isWeakHomotopyEquiv

end

def equatorToClosedUpperPunctured (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    C(↥(Subtype.val ⁻¹' equator n : Set ↥(closedUpper n)),
      ↥(Subtype.val ⁻¹' (closedUpper n \ {p}) : Set ↥(closedUpper n))) :=
  equatorToClosedHemispherePunctured p hp

@[simp] lemma equatorToClosedUpperPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (z : ↥(Subtype.val ⁻¹' equator n : Set ↥(closedUpper n))) :
    (equatorToClosedUpperPunctured p hp z : ↥(closedUpper n)) = z.1 := rfl

theorem isWeakHomotopyEquiv_of_inclusion_equator_closedUpperPunctured (p : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (f : C(↥(Subtype.val ⁻¹' equator n : Set ↥(closedUpper n)),
      ↥(Subtype.val ⁻¹' (closedUpper n \ {p}) : Set ↥(closedUpper n))))
    (hf : ∀ z, ((f z : ↥(closedUpper n)) : unitSphere (n + 1)) = z.1.1) : IsWeakHomotopyEquiv f :=
  isWeakHomotopyEquiv_of_inclusion_equator_closedHemispherePunctured (Or.inl rfl) p hp f hf

theorem lowerCapHomotopyEquivPunctured_toFun (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) :
    (lowerCapHomotopyEquivPunctured p hp).toFun = lowerCapInclusionPunctured p hp := rfl

@[simp] lemma lowerCapInclusionPunctured_apply_coe (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) (x : closedLower n) :
    (lowerCapInclusionPunctured p hp x : unitSphere (n + 1)) = x.1 := rfl

theorem upperCapHomotopyEquivPunctured_toFun (q : unitSphere (n + 1)) (hq : q ∈ openLower n) :
    (upperCapHomotopyEquivPunctured q hq).toFun = upperCapInclusionPunctured q hq := rfl

@[simp] lemma upperCapInclusionPunctured_apply_coe (q : unitSphere (n + 1)) (hq : q ∈ openLower n) (x : closedUpper n) :
    (upperCapInclusionPunctured q hq x : unitSphere (n + 1)) = x.1 := rfl

end Hemisphere

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
