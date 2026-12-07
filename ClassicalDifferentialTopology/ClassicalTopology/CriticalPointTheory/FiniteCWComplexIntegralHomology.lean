import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.FiniteCWHomotopyType
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularSingularComparison
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import ClassicalDifferentialTopology.HomologyAndMappingTori.IntegralHomology
import Mathlib.Algebra.Category.ModuleCat.Biproducts

open scoped Topology Manifold ContDiff
open Set CategoryTheory CategoryTheory.Limits Topology TopologicalSpace RelCWComplex

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem skeleton_eq_univ_of_isEmpty_cell {d : ℕ} (h : ∀ m : ℕ, d ≤ m → IsEmpty (RelCWComplex.cell (univ : Set X) m)) :
    cellularSkeleton X d = univ := by
  refine Subset.antisymm (subset_univ _) fun x _ => ?_
  obtain ⟨m, j, hj⟩ := exists_mem_openCell X x
  by_cases hm : m < d
  · exact (openCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hm)) hj
  · exact ((h m (not_lt.mp hm)).false j).elim

theorem finite_int_biproduct (ι : Type) [Finite ι] :
    Module.Finite ℤ ((⨁ fun _ : ι => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) : ModuleCat.{0} ℤ) : Type) := by
  haveI := Fintype.ofFinite ι
  exact Module.Finite.of_injective
    (ModuleCat.biproductIsoPi (fun _ : ι => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ))).toLinearEquiv.toLinearMap
    (ModuleCat.biproductIsoPi _).toLinearEquiv.injective

lemma finite_int_homology_shortComplex (S : ShortComplex (ModuleCat.{0} ℤ)) [Module.Finite ℤ S.X₂] :
    Module.Finite ℤ S.homology := by
  haveI : Module.Finite ℤ S.cycles :=
    Module.Finite.of_injective S.iCycles.hom ((ModuleCat.mono_iff_injective S.iCycles).mp inferInstance)
  exact Module.Finite.of_surjective S.homologyπ.hom
    ((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance)

variable [RelCWComplex.Finite (univ : Set X)]

theorem finite_singularHomology_int_of_finite_cwComplex (k : ℕ) :
    Module.Finite ℤ (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X) k) := by
  obtain ⟨d, hd⟩ := exists_skeleton_eq_univ X
  rcases k with _ | n
  · let S := CellularFiltration.cellularShortComplexZero (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ ℤ) (X := TopCat.of X)
      (G := cellularSkeleton X) (hmono := skeleton_subset_skeleton_succ X)
    have eX₂ : S.X₂ ≅ ⨁ fun _ : RelCWComplex.cell (univ : Set X) 0 => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) :=
      layerHomologyIsoFreeOnCells X 0 (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ)
    haveI := finite_int_biproduct (RelCWComplex.cell (univ : Set X) 0)
    haveI : Module.Finite ℤ S.X₂ :=
      Module.Finite.of_injective eX₂.toLinearEquiv.toLinearMap eX₂.toLinearEquiv.injective
    haveI := finite_int_homology_shortComplex S
    exact Module.Finite.equiv
      (cellularHomologyIsoSingularHomologyZero X (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) hd).toLinearEquiv
  · let S := CellularFiltration.cellularShortComplex (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ ℤ) (X := TopCat.of X)
      (G := cellularSkeleton X) (hmono := skeleton_subset_skeleton_succ X) n
    have eX₂ : S.X₂ ≅ ⨁ fun _ : RelCWComplex.cell (univ : Set X) (n + 1) => (ModuleCat.of ℤ ℤ : ModuleCat.{0} ℤ) :=
      cellularShortComplexMiddleIso X (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n
    haveI := finite_int_biproduct (RelCWComplex.cell (univ : Set X) (n + 1))
    haveI : Module.Finite ℤ S.X₂ :=
      Module.Finite.of_injective eX₂.toLinearEquiv.toLinearMap eX₂.toLinearEquiv.injective
    haveI := finite_int_homology_shortComplex S
    exact Module.Finite.equiv
      (cellularHomologyIsoSingularHomology X (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) hd n).toLinearEquiv

theorem isZero_singularHomology_of_isEmpty_cell {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C)
    {d : ℕ} (h : ∀ m : ℕ, d ≤ m → IsEmpty (RelCWComplex.cell (univ : Set X) m)) (k : ℕ) (hk : d ≤ k) :
    IsZero (singularHomology C R (TopCat.of X) k) :=
  isZero_singularHomology_of_skeleton_eq_univ X C R (skeleton_eq_univ_of_isEmpty_cell X h) k hk

end

lemma subsingleton_of_isZero (A : ModuleCat.{0} ℤ) (h : IsZero A) : Subsingleton A := by
  refine ⟨fun a b => ?_⟩
  have h1 : (𝟙 A : A ⟶ A) = 0 := h.eq_of_src _ _
  have ha : a = 0 := by simpa using congrArg (fun f : A ⟶ A => f.hom a) h1
  have hb : b = 0 := by simpa using congrArg (fun f : A ⟶ A => f.hom b) h1
  rw [ha, hb]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

include I in
theorem exists_homotopyEquiv_finite_cwComplex_of_dim :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CWComplex (univ : Set K))
      (_ : RelCWComplex.Finite (univ : Set K)),
      Nonempty (ContinuousMap.HomotopyEquiv M K) ∧
        ∀ k : ℕ, Module.finrank ℝ E < k → IsEmpty (RelCWComplex.cell (univ : Set K) k) := by
  obtain ⟨f, hf, hM, hinj, K, _, _, _, hfin, hKe, hcard⟩ := exists_nondegenerate_finiteCW_homotopyEquiv I (M := M)
  refine ⟨K, ‹_›, ‹_›, ‹_›, hfin, hKe, fun k hk => ?_⟩
  have hempty : {p | IsCriticalPoint I f p ∧ negativeIndex (secondDeriv I f p) = k} = ∅ := by
    ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hidx
    have : negativeIndex (secondDeriv I f p) ≤ Module.finrank ℝ E := negativeIndex_le_finrank (E := E) _
    omega
  have h0 : Nat.card (RelCWComplex.cell (univ : Set K) k) = 0 := by
    rw [hcard k, hempty, ncard_empty]
  haveI : _root_.Finite (RelCWComplex.cell (univ : Set K) k) := RelCWComplex.FiniteType.finite_cell k
  rcases Nat.card_eq_zero.1 h0 with h | h
  · exact h
  · exact absurd h (not_infinite_iff_finite.2 ‹_›)

include I in
theorem finite_singularHomology_int (k : ℕ) : Module.Finite ℤ (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of M) k) := by
  obtain ⟨K, _, _, _, _, ⟨e⟩, -⟩ := exists_homotopyEquiv_finite_cwComplex_of_dim I (M := M)
  haveI := finite_singularHomology_int_of_finite_cwComplex K k
  exact Module.Finite.equiv
    (singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k).toLinearEquiv.symm

include I in
theorem subsingleton_singularHomology_int_of_finrank_lt (k : ℕ) (hk : Module.finrank ℝ E < k) :
    Subsingleton (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of M) k) := by
  obtain ⟨K, _, _, _, _, ⟨e⟩, hN⟩ := exists_homotopyEquiv_finite_cwComplex_of_dim I (M := M)
  have hK : IsZero (singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of K) k) :=
    isZero_singularHomology_of_isEmpty_cell K (ModuleCat.of ℤ ℤ) (d := Module.finrank ℝ E + 1)
      (fun m hm => hN m (by omega)) k (by omega)
  exact subsingleton_of_isZero _ (hK.of_iso (singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) e k))

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
