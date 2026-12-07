import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.Lattice

open scoped unitInterval Topology
open Topology.Homotopy

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

structure HomotopyExtensionRetraction (C : Type u) [TopologicalSpace C] (B : Set C) where
  retraction : C(I × C, I × C)
  retraction_mem : ∀ z, (retraction z).1 = 0 ∨ (retraction z).2 ∈ B
  retraction_eq_self : ∀ z : I × C, (z.1 = 0 ∨ z.2 ∈ B) → retraction z = z

namespace HomotopyExtensionRetraction

variable {C : Type u} [TopologicalSpace C] {B : Set C} (ρ : HomotopyExtensionRetraction C B)
variable {X : Type*} [TopologicalSpace X]

def cylinderBase (B : Set C) : Set (I × C) := {z | z.1 = 0 ∨ z.2 ∈ B}

lemma isClosed_cylinderBase (hB : IsClosed B) : IsClosed (cylinderBase B) :=
  (isClosed_eq continuous_fst continuous_const).union (hB.preimage continuous_snd)

def extend (φ : I × C → X) : I × C → X := φ ∘ ρ.retraction

theorem continuous_extend {φ : I × C → X} (hφ : ContinuousOn φ (cylinderBase B)) :
    Continuous (ρ.extend φ) :=
  hφ.comp_continuous ρ.retraction.continuous ρ.retraction_mem

omit [TopologicalSpace X] in
theorem extend_apply_of_mem_cylinderBase (φ : I × C → X) {z : I × C} (hz : z.1 = 0 ∨ z.2 ∈ B) :
    ρ.extend φ z = φ z :=
  congrArg φ (ρ.retraction_eq_self z hz)

def homotopyExtension (hB : IsClosed B) (f : C(C, X)) (h : I × C → X)
    (hh : ContinuousOn h {z | z.2 ∈ B}) (compat : ∀ b ∈ B, h (0, b) = f b) : C(I × C, X) where
  toFun := ρ.extend fun z => if z.1 = 0 then f z.2 else h z
  continuous_toFun := by
    apply ρ.continuous_extend
    have h1 : ContinuousOn (fun z : I × C => if z.1 = 0 then f z.2 else h z) {z | z.1 = 0} :=
      (f.continuous.comp continuous_snd).continuousOn.congr fun z hz => by
        simp only [Set.mem_setOf_eq] at hz; simp [hz]
    have h2 : ContinuousOn (fun z : I × C => if z.1 = 0 then f z.2 else h z) {z | z.2 ∈ B} :=
      hh.congr fun z hz => by
        simp only [Set.mem_setOf_eq] at hz
        by_cases h0 : z.1 = 0
        · obtain ⟨t, c⟩ := z
          simp only at h0; subst h0
          simp [compat c hz]
        · simp [h0]
    exact h1.union_of_isClosed h2 (isClosed_eq continuous_fst continuous_const)
      (hB.preimage continuous_snd)

theorem homotopyExtension_apply_zero (hB : IsClosed B) (f : C(C, X)) (h : I × C → X)
    (hh : ContinuousOn h {z | z.2 ∈ B}) (compat : ∀ b ∈ B, h (0, b) = f b) (c : C) :
    ρ.homotopyExtension hB f h hh compat (0, c) = f c := by
  simp only [homotopyExtension, ContinuousMap.coe_mk]
  rw [ρ.extend_apply_of_mem_cylinderBase _ (Or.inl rfl)]
  simp

theorem homotopyExtension_apply_of_mem (hB : IsClosed B) (f : C(C, X)) (h : I × C → X)
    (hh : ContinuousOn h {z | z.2 ∈ B}) (compat : ∀ b ∈ B, h (0, b) = f b) (t : I) {b : C}
    (hb : b ∈ B) : ρ.homotopyExtension hB f h hh compat (t, b) = h (t, b) := by
  simp only [homotopyExtension, ContinuousMap.coe_mk]
  rw [ρ.extend_apply_of_mem_cylinderBase _ (Or.inr hb)]
  by_cases h0 : t = 0
  · subst h0; simp [compat b hb]
  · simp [h0]

def transferHomeomorph {C' : Type u} [TopologicalSpace C'] {B' : Set C'} (ρ : HomotopyExtensionRetraction C B)
    (e : C' ≃ₜ C) (he : ∀ c, c ∈ B' ↔ e c ∈ B) : HomotopyExtensionRetraction C' B' where
  retraction := ⟨fun z => ((ρ.retraction (z.1, e z.2)).1, e.symm (ρ.retraction (z.1, e z.2)).2), by fun_prop⟩
  retraction_mem z := by
    rcases ρ.retraction_mem (z.1, e z.2) with h | h
    · exact Or.inl h
    · exact Or.inr ((he _).2 (by simpa using h))
  retraction_eq_self z hz := by
    have : ρ.retraction (z.1, e z.2) = (z.1, e z.2) :=
      ρ.retraction_eq_self _ (hz.imp id fun h => (he _).1 h)
    ext1 <;> simp [this]

end HomotopyExtensionRetraction

namespace Cube

variable {N : Type*}

lemma boundary_eq_iUnion : Cube.boundary N = ⋃ i, {y : I^N | y i = 0 ∨ y i = 1} := by
  ext y; simp [Cube.boundary]

lemma isClosed_boundary [Finite N] : IsClosed (Cube.boundary N) := by
  rw [boundary_eq_iUnion]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

section

variable [Fintype N] [Nonempty N]

def radius (y : I^N) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => |2 * (y i : ℝ) - 1|

lemma abs_le_radius (y : I^N) (i : N) : |2 * (y i : ℝ) - 1| ≤ radius y :=
  Finset.le_sup' (fun i => |2 * (y i : ℝ) - 1|) (Finset.mem_univ i)

lemma exists_radius_eq (y : I^N) : ∃ i, radius y = |2 * (y i : ℝ) - 1| := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => |2 * (y i : ℝ) - 1|
  exact ⟨i, hi⟩

lemma abs_two_mul_sub_one_le_one (s : I) : |2 * (s : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]

lemma radius_nonneg (y : I^N) : 0 ≤ radius y :=
  (abs_nonneg _).trans (abs_le_radius y (Classical.arbitrary N))

lemma radius_le_one (y : I^N) : radius y ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => abs_two_mul_sub_one_le_one (y i)

lemma continuous_radius : Continuous (radius : (I^N) → ℝ) :=
  Continuous.finset_sup'_apply _ fun i _ => by fun_prop

lemma abs_two_mul_sub_one_eq_one_iff (s : I) : |2 * (s : ℝ) - 1| = 1 ↔ s = 0 ∨ s = 1 := by
  rw [abs_eq zero_le_one]
  constructor
  · rintro (h | h)
    · right; apply Subtype.ext; show (s : ℝ) = 1; linarith
    · left; apply Subtype.ext; show (s : ℝ) = 0; linarith
  · rintro (h | h) <;> subst h <;> norm_num

lemma radius_eq_one_iff (y : I^N) : radius y = 1 ↔ y ∈ Cube.boundary N := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_radius_eq y
    exact ⟨i, (abs_two_mul_sub_one_eq_one_iff _).1 (hi ▸ h)⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (radius_le_one y) (((abs_two_mul_sub_one_eq_one_iff _).2 hi).symm.le.trans
      (abs_le_radius y i))

def outerTime (τ s : ℝ) : ℝ := 2 - (2 - τ) / max s (1 / 2)
def outerCoord (s u : ℝ) : ℝ := (1 + u / max s (1 / 2)) / 2
def innerCoord (τ u : ℝ) : ℝ := 1 / 2 + u / (2 - τ)

def radialRetractionFun (z : I × I^N) : I × I^N :=
  if radius z.2 ≤ 1 - (z.1 : ℝ) / 2 then
    (0, fun i => Set.projIcc 0 1 zero_le_one (innerCoord z.1 (2 * z.2 i - 1)))
  else
    (Set.projIcc 0 1 zero_le_one (outerTime z.1 (radius z.2)),
      fun i => Set.projIcc 0 1 zero_le_one (outerCoord (radius z.2) (2 * z.2 i - 1)))

lemma continuous_radialRetractionFun : Continuous (radialRetractionFun : I × (I^N) → I × I^N) := by
  unfold radialRetractionFun
  refine Continuous.if_le ?_ ?_ (continuous_radius.comp continuous_snd) (by fun_prop) ?_
  · refine continuous_const.prodMk (continuous_pi fun i => continuous_projIcc.comp ?_)
    unfold innerCoord
    exact continuous_const.add ((by fun_prop : Continuous fun z : I × (I^N) =>
      (2 * (z.2 i : ℝ) - 1)).div (by fun_prop) fun z => by
        have := z.1.2.2; intro h0; linarith)
  · have hmax : Continuous fun z : I × (I^N) => max (radius z.2) (1 / 2) :=
      (continuous_radius.comp continuous_snd).max continuous_const
    have hne : ∀ z : I × (I^N), max (radius z.2) (1 / 2) ≠ 0 := fun z =>
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    refine (continuous_projIcc.comp ?_).prodMk (continuous_pi fun i => continuous_projIcc.comp ?_)
    · unfold outerTime
      exact continuous_const.sub ((by fun_prop : Continuous fun z : I × (I^N) =>
        (2 - (z.1 : ℝ))).div hmax hne)
    · unfold outerCoord
      exact (continuous_const.add ((by fun_prop : Continuous fun z : I × (I^N) =>
        (2 * (z.2 i : ℝ) - 1)).div hmax hne)).div_const _
  · rintro ⟨t, y⟩ (h : radius y = 1 - (t : ℝ) / 2)
    have ht := t.2.2
    have hs : max (radius y) (1 / 2) = radius y := max_eq_left (by linarith)
    have h2 : (2 : ℝ) - t ≠ 0 := by intro h0; linarith
    have hr : radius y ≠ 0 := by rw [h]; intro h0; linarith
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [outerTime]
      rw [hs, h, show (2 : ℝ) - (2 - t) / (1 - t / 2) = 0 by field_simp; try ring, Set.projIcc_left]
      rfl
    · simp only [innerCoord, outerCoord]
      rw [hs, h]
      congr 1
      field_simp
      try ring

def radialRetraction : C(I × I^N, I × I^N) := ⟨radialRetractionFun, continuous_radialRetractionFun⟩

lemma radialRetraction_apply (z : I × I^N) : radialRetraction z = radialRetractionFun z := rfl

lemma radialRetraction_fst_eq_zero_or_snd_mem_boundary (z : I × I^N) : (radialRetraction z).1 = 0 ∨ (radialRetraction z).2 ∈ Cube.boundary N := by
  obtain ⟨t, y⟩ := z
  rw [radialRetraction_apply, radialRetractionFun]
  split_ifs with h
  · exact Or.inl rfl
  · right
    have h := lt_of_not_ge h
    have ht := t.2.2
    have hpos : 1 / 2 < radius y := lt_of_le_of_lt (by linarith) h
    have hs : max (radius y) (1 / 2) = radius y := max_eq_left hpos.le
    have hr : radius y ≠ 0 := (lt_trans (by norm_num) hpos).ne'
    obtain ⟨i, hi⟩ := exists_radius_eq y
    refine ⟨i, ?_⟩
    simp only [outerCoord, hs]
    rcases (abs_eq (radius_nonneg y)).1 hi.symm with h' | h'
    · right
      rw [h', div_self hr]; norm_num [Set.projIcc]
    · left
      rw [h', neg_div, div_self hr]; norm_num [Set.projIcc]

lemma radialRetraction_eq_self (z : I × I^N) (hz : z.1 = 0 ∨ z.2 ∈ Cube.boundary N) : radialRetraction z = z := by
  obtain ⟨t, y⟩ := z
  rw [radialRetraction_apply, radialRetractionFun]
  simp only at hz ⊢
  split_ifs with h
  · have ht0 : (t : ℝ) = 0 := by
      rcases hz with hz | hz
      · simp [hz]
      · rw [(radius_eq_one_iff y).2 hz] at h
        have := t.2.1; linarith
    refine Prod.ext (by ext; simpa using ht0.symm) (funext fun i => ?_)
    simp only [innerCoord, ht0, sub_zero]
    rw [show (1 : ℝ) / 2 + (2 * (y i : ℝ) - 1) / 2 = y i by ring]
    exact Set.projIcc_val zero_le_one (y i)
  · have hy : radius y = 1 := by
      rcases hz with hz | hz
      · subst hz; have h := lt_of_not_ge h; simp at h; linarith [radius_le_one y]
      · exact (radius_eq_one_iff y).2 hz
    have hs : max (radius y) (1 / 2) = 1 := by rw [hy]; norm_num
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [outerTime, hs, div_one, sub_sub_cancel]
      exact Set.projIcc_val zero_le_one t
    · simp only [outerCoord, hs, div_one]
      rw [show (1 + (2 * (y i : ℝ) - 1)) / 2 = y i by ring]
      exact Set.projIcc_val zero_le_one (y i)

end

def homotopyExtensionRetraction (N : Type u) [Fintype N] : HomotopyExtensionRetraction (I^N) (Cube.boundary N) := by
  classical
  exact if hN : Nonempty N then
    { retraction := radialRetraction, retraction_mem := radialRetraction_fst_eq_zero_or_snd_mem_boundary, retraction_eq_self := radialRetraction_eq_self }
  else
    { retraction := ⟨fun z => (0, z.2), by fun_prop⟩
      retraction_mem := fun _ => Or.inl rfl
      retraction_eq_self := fun z hz => by
        rcases hz with hz | ⟨i, _⟩
        · ext1 <;> simp [hz]
        · exact absurd ⟨i⟩ hN }

def prodHomeomorphOption (N : Type u) : I × (I^N) ≃ₜ (I^(Option N)) where
  toFun z o := o.elim z.1 z.2
  invFun w := (w none, fun i => w (some i))
  left_inv z := rfl
  right_inv w := funext fun o => by cases o <;> rfl
  continuous_toFun := continuous_pi fun o => by
    cases o
    · exact continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  continuous_invFun := by fun_prop

@[simp] lemma prodHomeomorphOption_apply_none (z : I × I^N) : prodHomeomorphOption N z none = z.1 := rfl
@[simp] lemma prodHomeomorphOption_apply_some (z : I × I^N) (i : N) :
    prodHomeomorphOption N z (some i) = z.2 i := rfl

def prodBoundary (N : Type u) : Set (I × I^N) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ Cube.boundary N}

lemma mem_prodBoundary_iff {N : Type u} (z : I × I^N) :
    z ∈ prodBoundary N ↔ prodHomeomorphOption N z ∈ Cube.boundary (Option N) := by
  simp only [prodBoundary, Cube.boundary, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨none, h⟩
    · exact ⟨some i, hi⟩
  · rintro ⟨_ | i, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, h⟩

def homotopyExtensionRetractionProd (N : Type u) [Fintype N] : HomotopyExtensionRetraction (I × I^N) (prodBoundary N) :=
  (homotopyExtensionRetraction (Option N)).transferHomeomorph (prodHomeomorphOption N) mem_prodBoundary_iff

end Cube

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
