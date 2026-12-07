import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeToSphereMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyHom
set_option backward.isDefEq.respectTransparency false

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (n : ℕ)

def cubeReflectionOfFinset (s : Finset (Fin n)) : C(I^ Fin n, I^ Fin n) where
  toFun y j := if j ∈ s then σ (y j) else y j
  continuous_toFun := continuous_pi fun j => by
    by_cases h : j ∈ s
    · simp only [h, if_true]; exact unitInterval.continuous_symm.comp (continuous_apply j)
    · simp only [h, if_false]; exact continuous_apply j

@[simp] lemma cubeReflectionOfFinset_apply (s : Finset (Fin n)) (y : I^ Fin n) (j : Fin n) :
    cubeReflectionOfFinset n s y j = if j ∈ s then σ (y j) else y j := rfl

def cubeReflectionAt (j : Fin n) : C(I^ Fin n, I^ Fin n) where
  toFun y i := if i = j then σ (y j) else y i
  continuous_toFun := continuous_pi fun i => by
    by_cases h : i = j
    · simp only [h, if_true]; exact unitInterval.continuous_symm.comp (continuous_apply j)
    · simp only [h, if_false]; exact continuous_apply i

@[simp] lemma cubeReflectionAt_apply (j : Fin n) (y : I^ Fin n) (i : Fin n) :
    cubeReflectionAt n j y i = if i = j then σ (y j) else y i := rfl

lemma cubeReflectionOfFinset_singleton (j : Fin n) : cubeReflectionOfFinset n {j} = cubeReflectionAt n j := by
  ext y i
  simp only [cubeReflectionOfFinset_apply, Finset.mem_singleton, cubeReflectionAt_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma cubeReflectionOfFinset_empty : cubeReflectionOfFinset n ∅ = ContinuousMap.id _ := by
  ext y i; simp

lemma cubeReflectionOfFinset_insert {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s) :
    cubeReflectionOfFinset n (insert j s) = (cubeReflectionAt n j).comp (cubeReflectionOfFinset n s) := by
  ext y i
  simp only [cubeReflectionOfFinset_apply, Finset.mem_insert, ContinuousMap.comp_apply, cubeReflectionAt_apply]
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [hi]

lemma cubeReflectionOfFinset_mem_boundary_iff (y : I^ Fin n) (s : Finset (Fin n)) :
    cubeReflectionOfFinset n s y ∈ Cube.boundary (Fin n) ↔ y ∈ Cube.boundary (Fin n) := by
  simp only [Cube.boundary, mem_setOf_eq, cubeReflectionOfFinset_apply]
  refine exists_congr fun j => ?_
  by_cases h : j ∈ s
  · simp only [h, if_true, unitInterval.symm_eq_zero, unitInterval.symm_eq_one]; exact or_comm
  · simp only [h, if_false]

lemma mapsTo_cubeReflectionOfFinset_boundary (s : Finset (Fin n)) :
    MapsTo (cubeReflectionOfFinset n s) (Cube.boundary (Fin n)) (Cube.boundary (Fin n)) :=
  fun y hy => (cubeReflectionOfFinset_mem_boundary_iff n y s).mpr hy

lemma mapsTo_cubeReflectionAt_boundary (j : Fin n) : MapsTo (cubeReflectionAt n j) (Cube.boundary (Fin n)) (Cube.boundary (Fin n)) := by
  rw [← cubeReflectionOfFinset_singleton]; exact mapsTo_cubeReflectionOfFinset_boundary n {j}

def negCoordsOn (s : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ := fun j => if j ∈ s then -x j else x j

@[simp] lemma negCoordsOn_apply (s : Finset (Fin n)) (x : Fin n → ℝ) (j : Fin n) :
    negCoordsOn n s x j = if j ∈ s then -x j else x j := rfl

@[simp] lemma cubeHomeomorphClosedBall_cubeReflectionOfFinset (s : Finset (Fin n)) (y : I^ Fin n) :
    (cubeHomeomorphClosedBall n (cubeReflectionOfFinset n s y) : Fin n → ℝ) = negCoordsOn n s (cubeHomeomorphClosedBall n y) := by
  funext j
  simp only [cubeHomeomorphClosedBall_apply_coe, cubeReflectionOfFinset_apply, negCoordsOn_apply]
  split_ifs with h
  · rw [unitInterval.coe_symm_eq]; ring
  · rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma homotopyGroupToRelativeHomology_inv {Y : Type} [TopologicalSpace Y] {y : Y} (m : ℕ) (a : π_ (m + 1) Y y) :
    homotopyGroupToRelativeHomology C R (m + 1) a⁻¹ = -homotopyGroupToRelativeHomology C R (m + 1) a := by
  rw [eq_neg_iff_add_eq_zero, ← homotopyGroupToRelativeHomology_mul, inv_mul_cancel, HomotopyGroup.one_def, homotopyGroupToRelativeHomology_mk,
    loopRelativeHomologyClass_const]

theorem cubeFundamentalClass_comp_cubeReflectionAt (m : ℕ) (j : Fin (m + 1)) :
    cubeFundamentalClass C R (m + 1) ≫ relativeSingularHomologyMapOfMapsTo C R (cubeReflectionAt (m + 1) j) (mapsTo_cubeReflectionAt_boundary (m + 1) j) (m + 1) =
      -cubeFundamentalClass C R (m + 1) := by
  let p : Ω^ (Fin (m + 1)) (unitSphere (m + 1)) (unitSphere.northPole (m + 1)) := cubeToSphereGenLoop m
  have h₁ : homotopyGroupToRelativeHomology C R (m + 1) (⟦GenLoop.symmAt j p⟧ : π_ (m + 1) _ _) = -homotopyGroupToRelativeHomology C R (m + 1) ⟦p⟧ := by
    rw [← HomotopyGroup.inv_spec, homotopyGroupToRelativeHomology_inv]
  rw [homotopyGroupToRelativeHomology_mk, homotopyGroupToRelativeHomology_mk, loopRelativeHomologyClass_def, loopRelativeHomologyClass_def] at h₁
  have h₂ : loopRelativeHomologyMap C R (m + 1) (GenLoop.symmAt j p) (m + 1) =
      relativeSingularHomologyMapOfMapsTo C R (cubeReflectionAt (m + 1) j) (mapsTo_cubeReflectionAt_boundary (m + 1) j) (m + 1) ≫
        loopRelativeHomologyMap C R (m + 1) p (m + 1) := by
    rw [loopRelativeHomologyMap, loopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
    · refine relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ _ (m + 1)
      · apply TopCat.ext; intro a; apply Subtype.ext; rfl
      · apply TopCat.ext; intro t; rfl
    · rfl
  rw [h₂] at h₁
  haveI := isIso_loopRelativeHomologyMap_cubeToSphere m C R (m + 1)
  rw [← cancel_mono (loopRelativeHomologyMap C R (m + 1) p (m + 1)), Category.assoc, h₁, Preadditive.neg_comp]

theorem relativeSingularHomologyMapOfMapsTo_cubeReflectionAt (m : ℕ) (j : Fin (m + 1)) :
    relativeSingularHomologyMapOfMapsTo C R (cubeReflectionAt (m + 1) j) (mapsTo_cubeReflectionAt_boundary (m + 1) j) (m + 1) = -𝟙 _ := by
  rw [← cancel_epi (cubeFundamentalClass C R (m + 1)), cubeFundamentalClass_comp_cubeReflectionAt, Preadditive.comp_neg, Category.comp_id]

lemma relativeSingularHomologyMapOfMapsTo_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    {f g : C(X, Y)} (h : f = g) (hf : MapsTo f A B) (hg : MapsTo g A B) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R f hf k = relativeSingularHomologyMapOfMapsTo C R g hg k := by
  subst h; rfl

lemma relativeSingularHomologyMapOfMapsTo_id {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R (ContinuousMap.id X) (mapsTo_id A) k = 𝟙 _ := by
  rw [relativeSingularHomologyMapOfMapsTo, ← relativeSingularHomologyMap_id C R (subspaceInclusion (TopCat.of X) A) rfl k]
  exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k

lemma relativeSingularHomologyMapOfMapsTo_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {D : Set Z} (f : C(X, Y)) (hf : MapsTo f A B) (g : C(Y, Z)) (hg : MapsTo g B D) (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo C R (g.comp f) (hg.comp hf) k =
      relativeSingularHomologyMapOfMapsTo C R f hf k ≫ relativeSingularHomologyMapOfMapsTo C R g hg k := by
  rw [relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  · rfl

theorem relativeSingularHomologyMapOfMapsTo_cubeReflectionOfFinset (n : ℕ) (s : Finset (Fin n)) :
    relativeSingularHomologyMapOfMapsTo C R (cubeReflectionOfFinset n s) (mapsTo_cubeReflectionOfFinset_boundary n s) n = ((-1 : ℤ) ^ s.card) • 𝟙 _ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_smul,
      relativeSingularHomologyMapOfMapsTo_congr C R (cubeReflectionOfFinset_empty n) _ (mapsTo_id _) n, relativeSingularHomologyMapOfMapsTo_id]
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, pow_succ, mul_comm, ← smul_smul,
      relativeSingularHomologyMapOfMapsTo_congr C R (cubeReflectionOfFinset_insert n hj) _ ((mapsTo_cubeReflectionAt_boundary n j).comp (mapsTo_cubeReflectionOfFinset_boundary n s)) n,
      relativeSingularHomologyMapOfMapsTo_comp C R (cubeReflectionOfFinset n s) (mapsTo_cubeReflectionOfFinset_boundary n s) (cubeReflectionAt n j) (mapsTo_cubeReflectionAt_boundary n j) n,
      ih, Preadditive.zsmul_comp, Category.id_comp]
    cases n with
    | zero => exact j.elim0
    | succ m => rw [relativeSingularHomologyMapOfMapsTo_cubeReflectionAt, smul_neg, neg_one_smul]

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
