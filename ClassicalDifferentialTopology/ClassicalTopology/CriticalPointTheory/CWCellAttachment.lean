import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DistinctCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentAtCriticalLevel
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.SublevelSetDeformation
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Equiv

open scoped Topology Manifold ContDiff
open Set Filter Metric Function Module
open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow (sublevelSet mem_sublevelSet exists_sublevelSetHomeomorph_of_not_isCriticalPoint)

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace CWComplex

instance instCWComplexUnivPEmpty : Topology.CWComplex (univ : Set PEmpty.{u + 1}) :=
  Topology.CWComplex.mkFinite (univ : Set PEmpty.{u + 1}) (fun _ => PEmpty.{u + 1})
    (fun _ i => i.elim) (Eventually.of_forall fun _ => inferInstanceAs (IsEmpty PEmpty))
    (fun _ => inferInstanceAs (Finite PEmpty)) (fun _ i => i.elim) (fun _ i => i.elim)
    (fun _ i => i.elim) (fun x => x.2.elim) (fun _ i => i.elim) (by ext x; exact x.elim)

instance instRelCWComplexFiniteUnivPEmpty : Topology.RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) :=
  Topology.CWComplex.finite_mkFinite (univ : Set PEmpty.{u + 1}) (fun _ => PEmpty.{u + 1})
    (fun _ i => i.elim) (Eventually.of_forall fun _ => inferInstanceAs (IsEmpty PEmpty))
    (fun _ => inferInstanceAs (Finite PEmpty)) (fun _ i => i.elim) (fun _ i => i.elim)
    (fun _ i => i.elim) (fun x => x.2.elim) (fun _ i => i.elim) (by ext x; exact x.elim)

structure CellAttachingData (Z : Type u) [TopologicalSpace Z] (A e : Set Z) (n : ℕ) : Type u where
  isClosed_base : IsClosed A
  isClosed_cell : IsClosed e
  base_union_cell_eq_univ : A ∪ e = univ
  cellHomeomorph : e ≃ₜ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  mem_base_iff_mem_sphere : ∀ x : e, (x : Z) ∈ A ↔
    (cellHomeomorph x : EuclideanSpace ℝ (Fin n)) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1

def Homeomorph.preimageValOfSubset {X : Type*} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T) :
    ↥(Subtype.val ⁻¹' S : Set ↥T) ≃ₜ ↥S where
  toFun z := ⟨z.1.1, z.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

def cellAttachmentOfUnion {X : Type u} [TopologicalSpace X] {B e : Set X} {n : ℕ}
    (hB : IsClosed B) (he : IsClosed e) (χ : ↥e ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hχ : ∀ x : ↥e, (x : X) ∈ B ↔
      (χ x : EuclideanSpace ℝ (Fin n)) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    CellAttachingData ↥(B ∪ e) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' e) n where
  isClosed_base := hB.preimage continuous_subtype_val
  isClosed_cell := he.preimage continuous_subtype_val
  base_union_cell_eq_univ := eq_univ_of_forall fun z => z.2
  cellHomeomorph := (Homeomorph.preimageValOfSubset subset_union_right).trans χ
  mem_base_iff_mem_sphere z := hχ ⟨z.1.1, z.2⟩

end CWComplex

open CWComplex

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
lemma sublevelSet_eq_empty_of_forall_not_lt (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (hreg : ∀ q, IsCriticalPoint I f q → f q ≠ a) (hno : ∀ q, IsCriticalPoint I f q → ¬ f q < a) :
    sublevelSet f a = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨m, -, hm⟩ :=
    isCompact_univ.exists_isMinOn (⟨x₀, mem_univ x₀⟩ : (univ : Set M).Nonempty)
      hf.continuous.continuousOn
  have hcrit : IsCriticalPoint I f m := isCriticalPoint_of_isMinOn (hf.of_le ENat.LEInfty.out) hm
  have h1 : f m ≤ a := (hm (mem_univ x₀)).trans hx₀
  exact hno m hcrit (lt_of_le_of_ne h1 (hreg m hcrit))

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
