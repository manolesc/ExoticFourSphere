import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section

open Set Topology CategoryTheory
open scoped Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

lemma bijective_of_comm_square {A A' B B' : Type*} {h₀ : A → B} {h : A' → B'} {E : A → A'} {σ : B → B'}
    (comm : ∀ a, h (E a) = σ (h₀ a)) (h₀b : Function.Bijective h₀) (Es : Function.Surjective E)
    (σb : Function.Bijective σ) : Function.Bijective h := by
  constructor
  · intro b₁ b₂ hb
    obtain ⟨a₁, rfl⟩ := Es b₁
    obtain ⟨a₂, rfl⟩ := Es b₂
    rw [comm, comm] at hb
    rw [h₀b.1 (σb.1 hb)]
  · intro c
    obtain ⟨b, rfl⟩ := σb.2 c
    obtain ⟨a, rfl⟩ := h₀b.2 b
    exact ⟨E a, comm a⟩

section

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ} (hn : 1 ≤ n)

theorem homotopyGroupToIntegralHomology_bijective_of_homeomorph (φ : Y ≃ₜ Y') (y : Y)
    (h : Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y y → _)) :
    Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y' (φ y) → _) := by
  have hπ : Function.Bijective (HomotopyGroup.map (N := Fin n) (x := y) (φ : C(Y, Y'))) := by
    have := HomotopyGroup.bijective_map_of_homotopyEquiv (N := Fin n) φ.toHomotopyEquiv y
    exact this
  have hH : Function.Bijective
      ((singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom (φ : C(Y, Y'))) n).hom) := by
    change Function.Bijective ((singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) φ n).hom.hom)
    exact (singularHomologyIsoOfHomeomorph (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) φ n).toLinearEquiv.bijective
  have comm : ∀ a : π_ n Y y, homotopyGroupToIntegralHomology n hn (HomotopyGroup.map (N := Fin n) (φ : C(Y, Y')) a) =
      (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom (φ : C(Y, Y'))) n).hom (homotopyGroupToIntegralHomology n hn a) :=
    fun a => homotopyGroupToIntegralHomology_map n hn (φ : C(Y, Y')) a
  exact bijective_of_comm_square comm h hπ.2 hH

theorem homotopyGroupToIntegralHomology_bijective_of_homotopyEquiv (φ : ContinuousMap.HomotopyEquiv Y Y') (y : Y)
    (h : Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y y → _)) :
    Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y' (φ y) → _) := by
  have hπ : Function.Bijective (HomotopyGroup.map (N := Fin n) (x := y) (φ.toFun : C(Y, Y'))) :=
    HomotopyGroup.bijective_map_of_homotopyEquiv (N := Fin n) φ y
  have hH : Function.Bijective
      ((singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom (φ.toFun : C(Y, Y'))) n).hom) := by
    change Function.Bijective ((singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) φ n).hom.hom)
    exact (singularHomologyIsoOfHomotopyEquiv (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) φ n).toLinearEquiv.bijective
  have comm : ∀ a : π_ n Y y, homotopyGroupToIntegralHomology n hn (HomotopyGroup.map (N := Fin n) (φ.toFun : C(Y, Y')) a) =
      (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom (φ.toFun : C(Y, Y'))) n).hom (homotopyGroupToIntegralHomology n hn a) :=
    fun a => homotopyGroupToIntegralHomology_map n hn (φ.toFun : C(Y, Y')) a
  exact bijective_of_comm_square comm h hπ.2 hH

theorem homotopyGroupToIntegralHomology_bijective_iff_of_homeomorph (φ : Y ≃ₜ Y') (y : Y) :
    Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y y → _) ↔
      Function.Bijective (homotopyGroupToIntegralHomology n hn : π_ n Y' (φ y) → _) := by
  refine ⟨homotopyGroupToIntegralHomology_bijective_of_homeomorph hn φ y, fun h => ?_⟩
  have := homotopyGroupToIntegralHomology_bijective_of_homeomorph hn φ.symm (φ y) h
  rwa [Homeomorph.symm_apply_apply] at this

end

section

theorem UnitSphere.exists_homeomorph_apply_eq (n : ℕ) (u v : unitSphere n) :
    ∃ φ : unitSphere n ≃ₜ unitSphere n, φ u = v := by
  let R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    Submodule.reflection (ℝ ∙ ((u : EuclideanSpace ℝ (Fin (n + 1))) - v))ᗮ
  have hR : R u = v := by
    apply Submodule.reflection_sub
    have hu := u.2; have hv := v.2
    simp only [Metric.mem_sphere, dist_zero_right] at hu hv
    rw [hu, hv]
  have hmem : ∀ w : unitSphere n, R w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun w => by
    have hw := w.2
    simp only [Metric.mem_sphere, dist_zero_right] at hw ⊢
    rw [R.norm_map, hw]
  have hmem' : ∀ w : unitSphere n, R.symm w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun w => by
    have hw := w.2
    simp only [Metric.mem_sphere, dist_zero_right] at hw ⊢
    rw [R.symm.norm_map, hw]
  refine ⟨{ toFun := fun w => ⟨R w, hmem w⟩
            invFun := fun w => ⟨R.symm w, hmem' w⟩
            left_inv := fun w => Subtype.ext (R.symm_apply_apply _)
            right_inv := fun w => Subtype.ext (R.apply_symm_apply _)
            continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _ }, ?_⟩
  exact Subtype.ext hR

theorem homotopyGroupToIntegralHomology_unitSphere_bijective_of_basepoint {n k : ℕ} (hk : 1 ≤ k) (u : unitSphere n)
    (h : Function.Bijective (homotopyGroupToIntegralHomology k hk : π_ k (unitSphere n) u → _)) (v : unitSphere n) :
    Function.Bijective (homotopyGroupToIntegralHomology k hk : π_ k (unitSphere n) v → _) := by
  obtain ⟨φ, hφ⟩ := UnitSphere.exists_homeomorph_apply_eq n u v
  rw [← hφ]
  exact homotopyGroupToIntegralHomology_bijective_of_homeomorph hk φ u h

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
