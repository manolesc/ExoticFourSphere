import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpace
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CylinderRetractionOfCells
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv

open scoped unitInterval Topology
open Set Topology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {X : Type u} [TopologicalSpace X]

abbrev Collapse (A : Set X) : Type u := AdjunctionSpace A (ContinuousMap.const (↥A) ())

namespace Collapse

variable (A : Set X)

def proj : C(X, Collapse A) := AdjunctionSpace.inr A _

def basepoint : Collapse A := AdjunctionSpace.inl A (ContinuousMap.const (↥A) ()) ()

@[simp] lemma proj_apply (x : X) : proj A x = AdjunctionSpace.inr A (ContinuousMap.const (↥A) ()) x := rfl

lemma proj_eq_basepoint_of_mem {a : X} (ha : a ∈ A) : proj A a = basepoint A := AdjunctionSpace.inr_of_mem A _ ha

theorem exists_homotopyEquiv_proj_of_homotopyExtension (hA : ContractibleSpace A)
    (hep : ∀ H : C(↥A × I, X), (∀ a : A, H (a, 0) = a) →
      ∃ E : C(X × I, X), (∀ x, E (x, 0) = x) ∧ ∀ (a : A) (t : I), E (a, t) = H (a, t)) :
    ∃ e : X ≃ₕ Collapse A, e.toFun = proj A := by
  obtain ⟨a₀, ⟨G⟩⟩ := id_nullhomotopic (↥A)
  obtain ⟨E, hE0, hEA⟩ := hep ⟨fun p => (G (p.2, p.1) : X),
    continuous_subtype_val.comp (G.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
    (fun a => by simp)
  have hEA' : ∀ (a : A) (t : I), E (a, t) ∈ A := fun a t => by
    rw [hEA]; exact (G (t, a)).2
  have hE1 : ∀ a : A, E (a, 1) = a₀ := fun a => by rw [hEA]; simp
  let F₁ : C(X, X) := ⟨fun x => E (x, 1), E.continuous.comp (by fun_prop)⟩
  let g : C(Collapse A, X) := AdjunctionSpace.lift A _ (ContinuousMap.const Unit (a₀ : X)) F₁
    (fun s => hE1 s)
  have hgpt : g (basepoint A) = a₀ := rfl
  let φt : I × (Unit ⊕ X) → Collapse A := fun p =>
    Sum.elim (fun _ : I × Unit => basepoint A) (fun q : I × X => proj A (E (q.2, q.1)))
      (Homeomorph.prodSumDistrib p)
  have hφc : Continuous φt :=
    (continuous_const.sumElim ((proj A).continuous.comp (E.continuous.comp
      (continuous_snd.prodMk continuous_fst)))).comp (Homeomorph.prodSumDistrib).continuous
  have hφ_inl : ∀ t u, φt (t, Sum.inl u) = basepoint A := fun _ _ => rfl
  have hφ_inr : ∀ t x, φt (t, Sum.inr x) = proj A (E (x, t)) := fun _ _ => rfl
  let Φf : I × Collapse A → Collapse A := fun p =>
    Quot.lift (fun z => φt (p.1, z)) (by
      rintro _ _ ⟨s, rfl, rfl⟩
      change φt (p.1, Sum.inr (s : X)) = φt (p.1, Sum.inl ())
      rw [hφ_inr, hφ_inl]
      exact proj_eq_basepoint_of_mem A (hEA' s p.1)) p.2
  have hΦc : Continuous Φf := by
    apply (AdjunctionSpace.isQuotientMap_mk A (ContinuousMap.const (↥A) ())).continuous_lift_prod_right
    exact hφc
  have hΦ_proj : ∀ t x, Φf (t, proj A x) = proj A (E (x, t)) := fun _ _ => rfl
  have hΦ_pt : ∀ t, Φf (t, basepoint A) = basepoint A := fun _ => rfl
  let Φ : (ContinuousMap.id (Collapse A)).Homotopy ((proj A).comp g) :=
    { toFun := Φf
      continuous_toFun := hΦc
      map_zero_left := fun q => by
        induction q using AdjunctionSpace.ind with
        | hl k => exact hΦ_pt 0
        | hr x => change Φf (0, proj A x) = proj A x; rw [hΦ_proj, hE0]
      map_one_left := fun q => by
        induction q using AdjunctionSpace.ind with
        | hl k =>
          change Φf (1, basepoint A) = proj A (g (basepoint A))
          rw [hΦ_pt, hgpt, proj_eq_basepoint_of_mem A a₀.2]
        | hr x => rfl }
  refine ⟨{ toFun := proj A, invFun := g, left_inv := ?_, right_inv := ⟨Φ.symm⟩ }, rfl⟩
  exact ⟨({ toFun := fun p => E (p.2, p.1), continuous_toFun := E.continuous.comp (by fun_prop),
            map_zero_left := fun x => hE0 x, map_one_left := fun x => rfl } :
      (ContinuousMap.id X).Homotopy (g.comp (proj A))).symm⟩

end Collapse

theorem Collapse.exists_homotopyEquiv_proj_of_subcomplex [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] (A : RelCWComplex.Subcomplex (univ : Set X))
    (hA : ContractibleSpace (A : Set X)) :
    ∃ e : X ≃ₕ Collapse (A : Set X), e.toFun = Collapse.proj (A : Set X) :=
  Collapse.exists_homotopyEquiv_proj_of_homotopyExtension (A : Set X) hA fun H hH =>
    ⟨homotopyExtension A (ContinuousMap.id X) H hH, fun x => homotopyExtension_apply_zero A _ H hH x,
      fun a t => homotopyExtension_apply_of_mem A _ H hH a t⟩

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
