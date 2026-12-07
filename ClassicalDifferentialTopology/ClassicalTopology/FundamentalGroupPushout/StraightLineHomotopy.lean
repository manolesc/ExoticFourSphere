import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Path

noncomputable section

open unitInterval Set

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

def segmentPath (s t : I) : Path s t where
  toFun := Set.Icc.convexComb s t
  continuous_toFun := Set.Icc.continuous_convexComb s t
  source' := Set.Icc.convexComb_zero s t
  target' := Set.Icc.convexComb_one s t

lemma segmentPath_apply (s t x : I) : segmentPath s t x = Set.Icc.convexComb s t x := rfl

lemma segmentPath_mem_uIcc (s t x : I) : segmentPath s t x ∈ uIcc s t := by
  rw [segmentPath_apply, ← Path.range_subpathAux s t]
  exact mem_range_self x

lemma subpath_eq_map_segmentPath {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b) (s t : I) :
    γ.subpath s t = (segmentPath s t).map γ.continuous := rfl

def lineHomotopy {a b : I} (α β : Path a b) : α.Homotopy β where
  toFun p := Set.Icc.convexComb (α p.2) (β p.2) p.1
  continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
    (f := fun p : I × I => (α p.2, β p.2, p.1)) (by fun_prop)
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by
    rcases hx with rfl | rfl
    · simp [Set.Icc.convexComb_eq]
    · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap] at *
      simp [Set.Icc.convexComb_eq]

lemma lineHomotopy_apply {a b : I} (α β : Path a b) (p : I × I) :
    lineHomotopy α β p = Set.Icc.convexComb (α p.2) (β p.2) p.1 := rfl

lemma lineHomotopy_mem_uIcc {a b : I} (α β : Path a b) (p : I × I) :
    lineHomotopy α β p ∈ uIcc (α p.2) (β p.2) := by
  rw [lineHomotopy_apply, ← Path.range_subpathAux]
  exact mem_range_self _

lemma lineHomotopy_mem_uIcc_of_forall_mem {a b : I} (α β : Path a b) {s u : I} (hα : ∀ x, α x ∈ uIcc s u)
    (hβ : ∀ x, β x ∈ uIcc s u) (p : I × I) : lineHomotopy α β p ∈ uIcc s u :=
  uIcc_subset_uIcc (hα p.2) (hβ p.2) (lineHomotopy_mem_uIcc α β p)

def lineHomotopySquare {a b : I × I} (α β : Path a b) : α.Homotopy β where
  toFun p := (Set.Icc.convexComb (α p.2).1 (β p.2).1 p.1, Set.Icc.convexComb (α p.2).2 (β p.2).2 p.1)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Set.Icc.continuous_convexComb_prod.comp
        (f := fun p : I × I => ((α p.2).1, (β p.2).1, p.1)) (by fun_prop)
    · exact Set.Icc.continuous_convexComb_prod.comp
        (f := fun p : I × I => ((α p.2).2, (β p.2).2, p.1)) (by fun_prop)
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by
    rcases hx with rfl | rfl
    · simp [Set.Icc.convexComb_eq]
    · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap] at *
      simp [Set.Icc.convexComb_eq]

lemma lineHomotopySquare_apply {a b : I × I} (α β : Path a b) (p : I × I) :
    lineHomotopySquare α β p =
      (Set.Icc.convexComb (α p.2).1 (β p.2).1 p.1, Set.Icc.convexComb (α p.2).2 (β p.2).2 p.1) :=
  rfl

lemma lineHomotopySquare_mem_of_forall_mem {a b : I × I} (α β : Path a b) {s u s' u' : I}
    (hα : ∀ x, α x ∈ uIcc s u ×ˢ uIcc s' u') (hβ : ∀ x, β x ∈ uIcc s u ×ˢ uIcc s' u')
    (p : I × I) : lineHomotopySquare α β p ∈ uIcc s u ×ˢ uIcc s' u' := by
  rw [lineHomotopySquare_apply, mem_prod]
  constructor
  · refine uIcc_subset_uIcc (hα p.2).1 (hβ p.2).1 ?_
    rw [← Path.range_subpathAux]; exact mem_range_self _
  · refine uIcc_subset_uIcc (hα p.2).2 (hβ p.2).2 ?_
    rw [← Path.range_subpathAux]; exact mem_range_self _

def horizontalSegment (s t t' : I) : Path ((s, t) : I × I) (s, t') :=
  (segmentPath t t').map (f := fun x => (s, x)) (by fun_prop)

def verticalSegment (s s' t : I) : Path ((s, t) : I × I) (s', t) :=
  (segmentPath s s').map (f := fun x => (x, t)) (by fun_prop)

@[simp] lemma horizontalSegment_apply (s t t' x : I) : horizontalSegment s t t' x = (s, segmentPath t t' x) := rfl
@[simp] lemma verticalSegment_apply (s s' t x : I) : verticalSegment s s' t x = (segmentPath s s' x, t) := rfl

lemma Path.Homotopy.map_apply_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ : X} {p q : Path x₀ x₁} (F : p.Homotopy q) (f : C(X, Y)) (y : I × I) :
    F.map f y = f (F y) := rfl

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
