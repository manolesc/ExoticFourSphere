import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubePinchMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyToHomology
set_option backward.isDefEq.respectTransparency false

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (N : ℕ) (i : Fin N) (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {Y : Type} [TopologicalSpace Y] {A' : Set Y}

theorem cubeFundamentalClass_comp_relativeMap_eq_add_of_halves (T f g : C(I^ Fin N, Y)) (hT : MapsTo T (boundaryUnionMiddleSlice N i) A')
    (hf : MapsTo f (Cube.boundary (Fin N)) A') (hg : MapsTo g (Cube.boundary (Fin N)) A')
    (hTl : T.comp (leftHalfEmbedding N i) = f) (hTr : T.comp (rightHalfEmbedding N i) = g) :
    cubeFundamentalClass C R N ≫ relativeSingularHomologyMapOfMapsTo C R T (fun _ hy => hT (boundary_subset_boundaryUnionMiddleSlice N i hy)) N =
      cubeFundamentalClass C R N ≫ relativeSingularHomologyMapOfMapsTo C R f hf N + cubeFundamentalClass C R N ≫ relativeSingularHomologyMapOfMapsTo C R g hg N := by
  have hc : relativeSingularHomologyMapOfMapsTo C R T (fun _ hy => hT (boundary_subset_boundaryUnionMiddleSlice N i hy)) N =
      pairInclusionHomologyMap N i C R N ≫ relativeSingularHomologyMapOfMapsTo C R T hT N := by
    rw [pairInclusionHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
    · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ N
    · rfl
  have hl : leftHalfEmbeddingHomologyMap N i C R N ≫ relativeSingularHomologyMapOfMapsTo C R T hT N = relativeSingularHomologyMapOfMapsTo C R f hf N := by
    rw [leftHalfEmbeddingHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
    · refine relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ _ N
      · apply TopCat.ext; intro a; apply Subtype.ext
        exact (DFunLike.congr_fun hTl a.1 :)
      · apply TopCat.ext; intro y; exact (DFunLike.congr_fun hTl y :)
    · rfl
  have hr : rightHalfEmbeddingHomologyMap N i C R N ≫ relativeSingularHomologyMapOfMapsTo C R T hT N = relativeSingularHomologyMapOfMapsTo C R g hg N := by
    rw [rightHalfEmbeddingHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
    · refine relativeSingularHomologyMap_congr C R _ _ ?_ ?_ _ _ N
      · apply TopCat.ext; intro a; apply Subtype.ext
        exact (DFunLike.congr_fun hTr a.1 :)
      · apply TopCat.ext; intro y; exact (DFunLike.congr_fun hTr y :)
    · rfl
  rw [hc, ← Category.assoc, cubeFundamentalClass_comp_pairInclusionHomologyMap_eq_add, Preadditive.add_comp, Category.assoc, Category.assoc, hl, hr]

end

section

variable {N : ℕ} (i : Fin N) {Y : Type} [TopologicalSpace Y] {y₀ : Y}

lemma update_projIcc_two_mul_eq_leftCollapse (y : I^ Fin N) :
    Function.update y i (Set.projIcc 0 1 zero_le_one (2 * (y i : ℝ))) = leftCollapse N i y := rfl

lemma update_projIcc_two_mul_sub_one_eq_rightCollapse (y : I^ Fin N) :
    Function.update y i (Set.projIcc 0 1 zero_le_one (2 * (y i : ℝ) - 1)) = rightCollapse N i y := rfl

lemma rightHalfEmbedding_le_half_iff (y : I^ Fin N) : ((rightHalfEmbedding N i y i : I) : ℝ) ≤ 1 / 2 ↔ (y i : ℝ) = 0 := by
  rw [rightHalfEmbedding_apply_self]
  constructor
  · intro h; exact le_antisymm (by linarith) (y i).2.1
  · intro h; rw [h]; norm_num

lemma leftHalfEmbedding_le_half (y : I^ Fin N) : ((leftHalfEmbedding N i y i : I) : ℝ) ≤ 1 / 2 := by
  rw [leftHalfEmbedding_apply_self]; linarith [(y i).2.2]

lemma transAt_comp_leftHalfEmbedding (q p : Ω^ (Fin N) Y y₀) :
    (GenLoop.transAt i q p : C(I^ Fin N, Y)).comp (leftHalfEmbedding N i) = (q : C(I^ Fin N, Y)) := by
  ext y
  change GenLoop.transAt i q p (leftHalfEmbedding N i y) = q y
  rw [GenLoop.transAt_apply, if_pos (leftHalfEmbedding_le_half i y), update_projIcc_two_mul_eq_leftCollapse, leftCollapse_leftHalfEmbedding]

lemma transAt_comp_rightHalfEmbedding (q p : Ω^ (Fin N) Y y₀) :
    (GenLoop.transAt i q p : C(I^ Fin N, Y)).comp (rightHalfEmbedding N i) = (p : C(I^ Fin N, Y)) := by
  ext y
  change GenLoop.transAt i q p (rightHalfEmbedding N i y) = p y
  rw [GenLoop.transAt_apply]
  split_ifs with h
  · rw [update_projIcc_two_mul_eq_leftCollapse, leftCollapse_rightHalfEmbedding, GenLoop.boundary q _ (update_mem_boundary N i y (Or.inr rfl)),
      GenLoop.boundary p _ ⟨i, Or.inl (Subtype.ext ((rightHalfEmbedding_le_half_iff i y).mp h))⟩]
  · rw [update_projIcc_two_mul_sub_one_eq_rightCollapse, rightCollapse_rightHalfEmbedding]

lemma transAt_mapsTo_boundaryUnionMiddleSlice (q p : Ω^ (Fin N) Y y₀) :
    MapsTo (GenLoop.transAt i q p : C(I^ Fin N, Y)) (boundaryUnionMiddleSlice N i) {y₀} := by
  rintro y (hy | hw)
  · exact mem_singleton_iff.mpr (GenLoop.boundary _ y hy)
  · rw [mem_singleton_iff]
    change GenLoop.transAt i q p y = y₀
    have hw' : ((y i : I) : ℝ) = 2⁻¹ := hw
    rw [GenLoop.transAt_apply, if_pos (by rw [hw']; norm_num)]
    refine GenLoop.boundary q _ ⟨i, Or.inr ?_⟩
    rw [Function.update_self, hw']
    exact Set.projIcc_of_right_le zero_le_one (by norm_num)

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {Y : Type} [TopologicalSpace Y] {y : Y} (n : ℕ)

theorem loopRelativeHomologyClass_transAt (i : Fin (n + 1)) (q p : Ω^ (Fin (n + 1)) Y y) :
    loopRelativeHomologyClass C R (n + 1) (GenLoop.transAt i q p) = loopRelativeHomologyClass C R (n + 1) q + loopRelativeHomologyClass C R (n + 1) p := by
  rw [loopRelativeHomologyClass_def, loopRelativeHomologyClass_def, loopRelativeHomologyClass_def, loopRelativeHomologyMap, loopRelativeHomologyMap, loopRelativeHomologyMap]
  exact cubeFundamentalClass_comp_relativeMap_eq_add_of_halves (n + 1) i C R _ _ _ (transAt_mapsTo_boundaryUnionMiddleSlice i q p)
    (genLoop_mapsTo_boundary_singleton q) (genLoop_mapsTo_boundary_singleton p) (transAt_comp_leftHalfEmbedding i q p) (transAt_comp_rightHalfEmbedding i q p)

theorem homotopyGroupToRelativeHomology_mul (a b : π_ (n + 1) Y y) :
    homotopyGroupToRelativeHomology C R (n + 1) (a * b) = homotopyGroupToRelativeHomology C R (n + 1) a + homotopyGroupToRelativeHomology C R (n + 1) b := by
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  have h := HomotopyGroup.mul_spec (x := y) (i := (0 : Fin (n + 1))) (p := p) (q := q)
  dsimp only at h
  rw [h, homotopyGroupToRelativeHomology_mk, homotopyGroupToRelativeHomology_mk, homotopyGroupToRelativeHomology_mk, loopRelativeHomologyClass_transAt]
  exact add_comm _ _

theorem homotopyGroupToHomology_mul (a b : π_ (n + 1) Y y) :
    homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) (a * b) =
      homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) a + homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) b := by
  rw [homotopyGroupToHomology_eq_toRelativeHomology_comp, homotopyGroupToHomology_eq_toRelativeHomology_comp, homotopyGroupToHomology_eq_toRelativeHomology_comp, homotopyGroupToRelativeHomology_mul,
    Preadditive.add_comp]

theorem homotopyGroupToHomology_one : homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) (1 : π_ (n + 1) Y y) = 0 := by
  rw [HomotopyGroup.one_def]; exact homotopyGroupToHomology_const C R (n + 1) (Nat.succ_pos n)

def homotopyGroupToHomologyHom : π_ (n + 1) Y y →* Multiplicative (R ⟶ singularHomology C R (TopCat.of Y) (n + 1)) where
  toFun a := Multiplicative.ofAdd (homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) a)
  map_one' := by rw [homotopyGroupToHomology_one]; rfl
  map_mul' a b := by rw [homotopyGroupToHomology_mul]; rfl

@[simp] lemma homotopyGroupToHomologyHom_apply (a : π_ (n + 1) Y y) :
    homotopyGroupToHomologyHom C R n a = Multiplicative.ofAdd (homotopyGroupToHomology C R (n + 1) (Nat.succ_pos n) a) := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {X : Type} [TopologicalSpace X] {A : Set X} {x : X} (hx : x ∈ A) (n : ℕ)

lemma relativeTransAt_comp_leftHalfEmbedding (i : Fin (n + 1)) (g f : RelativeGenLoop (n + 1) X A x) :
    (RelativeGenLoop.transAt hx i g f : C(I^ Fin (n + 2), X)).comp (leftHalfEmbedding (n + 2) i.castSucc) =
      (g : C(I^ Fin (n + 2), X)) := by
  ext y
  change RelativeGenLoop.transAt hx i g f (leftHalfEmbedding (n + 2) i.castSucc y) = g y
  rw [RelativeGenLoop.transAt_apply, if_pos (leftHalfEmbedding_le_half i.castSucc y), update_projIcc_two_mul_eq_leftCollapse, leftCollapse_leftHalfEmbedding]

lemma cubeInit_update_castSucc_mem_boundary (i : Fin (n + 1)) (y : I^ Fin (n + 2)) {v : I} (hv : v = 0 ∨ v = 1) :
    Cube.init (Function.update y i.castSucc v) ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨i, by rw [Cube.init_apply, Function.update_self]; exact hv⟩

lemma relativeTransAt_comp_rightHalfEmbedding (i : Fin (n + 1)) (g f : RelativeGenLoop (n + 1) X A x) :
    (RelativeGenLoop.transAt hx i g f : C(I^ Fin (n + 2), X)).comp (rightHalfEmbedding (n + 2) i.castSucc) =
      (f : C(I^ Fin (n + 2), X)) := by
  ext y
  change RelativeGenLoop.transAt hx i g f (rightHalfEmbedding (n + 2) i.castSucc y) = f y
  rw [RelativeGenLoop.transAt_apply]
  split_ifs with h
  · rw [update_projIcc_two_mul_eq_leftCollapse, leftCollapse_rightHalfEmbedding, RelativeGenLoop.apply_eq_of_init_mem g (cubeInit_update_castSucc_mem_boundary n i y (Or.inr rfl))]
    have hy0 : y i.castSucc = 0 := Subtype.ext ((rightHalfEmbedding_le_half_iff i.castSucc y).mp h)
    have : y = Function.update y i.castSucc 0 := by rw [← hy0, Function.update_eq_self]
    rw [this]
    exact (RelativeGenLoop.apply_eq_of_init_mem f (cubeInit_update_castSucc_mem_boundary n i y (Or.inl rfl))).symm
  · rw [update_projIcc_two_mul_sub_one_eq_rightCollapse, rightCollapse_rightHalfEmbedding]

lemma relativeTransAt_mapsTo_boundaryUnionMiddleSlice (i : Fin (n + 1)) (g f : RelativeGenLoop (n + 1) X A x) :
    MapsTo (RelativeGenLoop.transAt hx i g f : C(I^ Fin (n + 2), X)) (boundaryUnionMiddleSlice (n + 2) i.castSucc) A := by
  rintro y (hy | hw)
  · exact relativeGenLoop_mapsTo_boundary hx (n + 1) _ hy
  · change RelativeGenLoop.transAt hx i g f y ∈ A
    have hw' : ((y i.castSucc : I) : ℝ) = 2⁻¹ := hw
    rw [RelativeGenLoop.transAt_apply, if_pos (by rw [hw']; norm_num)]
    rw [RelativeGenLoop.apply_eq_of_init_mem g]
    · exact hx
    · refine ⟨i, Or.inr ?_⟩
      rw [Cube.init_apply, Function.update_self, hw']
      exact Set.projIcc_of_right_le zero_le_one (by norm_num)

theorem relativeLoopHomologyClass_transAt (i : Fin (n + 1)) (g f : RelativeGenLoop (n + 1) X A x) :
    relativeLoopHomologyClass C R hx (n + 1) (RelativeGenLoop.transAt hx i g f) =
      relativeLoopHomologyClass C R hx (n + 1) g + relativeLoopHomologyClass C R hx (n + 1) f := by
  rw [relativeLoopHomologyClass_eq_comp, relativeLoopHomologyClass_eq_comp, relativeLoopHomologyClass_eq_comp, relativeGenLoopRelativeHomologyMap, relativeGenLoopRelativeHomologyMap,
    relativeGenLoopRelativeHomologyMap]
  exact cubeFundamentalClass_comp_relativeMap_eq_add_of_halves (n + 2) i.castSucc C R _ _ _ (relativeTransAt_mapsTo_boundaryUnionMiddleSlice hx n i g f)
    (relativeGenLoop_mapsTo_boundary hx (n + 1) g) (relativeGenLoop_mapsTo_boundary hx (n + 1) f) (relativeTransAt_comp_leftHalfEmbedding hx n i g f)
    (relativeTransAt_comp_rightHalfEmbedding hx n i g f)

theorem relativeHomotopyToHomology_mul (a b : RelativeHomotopyGroup (n + 1) X A x hx) :
    relativeHomotopyToHomology C R hx (n + 1) (a * b) = relativeHomotopyToHomology C R hx (n + 1) a + relativeHomotopyToHomology C R hx (n + 1) b := by
  obtain ⟨f, rfl⟩ := RelativeHomotopyGroup.mk_surjective a
  obtain ⟨g, rfl⟩ := RelativeHomotopyGroup.mk_surjective b
  rw [RelativeHomotopyGroup.mk_mul 0, relativeHomotopyToHomology_mk, relativeHomotopyToHomology_mk, relativeHomotopyToHomology_mk,
    relativeLoopHomologyClass_transAt]
  exact add_comm _ _

theorem relativeHomotopyToHomology_one : relativeHomotopyToHomology C R hx (n + 1) (1 : RelativeHomotopyGroup (n + 1) X A x hx) = 0 := by
  rw [RelativeHomotopyGroup.one_def]; exact relativeHomotopyToHomology_const C R hx (n + 1)

end

section

variable {Y : Type} [TopologicalSpace Y] {y : Y} {X : Type} [TopologicalSpace X] {A : Set X} {x : X}
  (hx : x ∈ A) (n : ℕ)

theorem homotopyGroupToIntegralHomology_mul (a b : π_ (n + 1) Y y) :
    homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) (a * b) =
      homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) a + homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) b := by
  simp only [homotopyGroupToIntegralHomology, homotopyGroupToHomology_mul, ModuleCat.hom_add, LinearMap.add_apply]

theorem homotopyGroupToIntegralHomology_one : homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) (1 : π_ (n + 1) Y y) = 0 := by
  simp only [homotopyGroupToIntegralHomology, homotopyGroupToHomology_one]; rfl

def homotopyGroupToIntegralHomologyAddHom : Additive (π_ (n + 1) Y y) →+ singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Y) (n + 1) where
  toFun a := homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) a.toMul
  map_zero' := homotopyGroupToIntegralHomology_one n
  map_add' a b := homotopyGroupToIntegralHomology_mul n a.toMul b.toMul

theorem relativeHomotopyToIntegralHomology_mul (a b : RelativeHomotopyGroup (n + 1) X A x hx) :
    relativeHomotopyToIntegralHomology hx (n + 1) (a * b) = relativeHomotopyToIntegralHomology hx (n + 1) a + relativeHomotopyToIntegralHomology hx (n + 1) b := by
  simp only [relativeHomotopyToIntegralHomology, relativeHomotopyToHomology_mul, ModuleCat.hom_add, LinearMap.add_apply]

theorem relativeHomotopyToIntegralHomology_one : relativeHomotopyToIntegralHomology hx (n + 1) (1 : RelativeHomotopyGroup (n + 1) X A x hx) = 0 := by
  simp only [relativeHomotopyToIntegralHomology, relativeHomotopyToHomology_one]; rfl

def relativeHomotopyToIntegralHomologyAddHom : Additive (RelativeHomotopyGroup (n + 1) X A x hx) →+
    relativeSingularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (subspaceInclusion (TopCat.of X) A) (n + 2) where
  toFun a := relativeHomotopyToIntegralHomology hx (n + 1) a.toMul
  map_zero' := relativeHomotopyToIntegralHomology_one hx n
  map_add' a b := relativeHomotopyToIntegralHomology_mul hx n a.toMul b.toMul

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
