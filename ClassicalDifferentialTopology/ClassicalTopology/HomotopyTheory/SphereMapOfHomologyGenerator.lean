import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeToSphereMap
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyInvariance

noncomputable section

open CategoryTheory Topology
open scoped Topology Topology.Homotopy unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {C : Type} [TopologicalSpace C] (m : ℕ) (c : C)

lemma isIso_of_hom_one_eq {M : ModuleCat.{0} ℤ} (e : ModuleCat.of ℤ ℤ ≅ M) (φ : ModuleCat.of ℤ ℤ ⟶ M)
    (h : φ.hom (1 : ℤ) = e.hom.hom (1 : ℤ)) : IsIso φ := by
  have : φ = e.hom := by
    ext
    exact h
  rw [this]; infer_instance

lemma loopHomologyClass_congr_basepoint {Y : Type} [TopologicalSpace Y] {y y' : Y} (h : y = y') {n : ℕ} (hn : 1 ≤ n)
    (p : Ω^ (Fin n) Y y) (q : Ω^ (Fin n) Y y') (hpq : (q : C(I^ Fin n, Y)) = p) :
    iteratedLoopHomologyClass (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n hn q =
      iteratedLoopHomologyClass (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) n hn p := by
  subst h
  have : q = p := Subtype.ext hpq
  rw [this]

theorem exists_sphereMap_isIso_singularHomologyMap
    (hsurj : Function.Surjective
      (homotopyGroupToIntegralHomology (m + 1) (Nat.succ_pos m) : π_ (m + 1) C c → singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) (m + 1)))
    (e : ModuleCat.of ℤ ℤ ≅ singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of C) (m + 1)) :
    ∃ g : C(unitSphere (m + 1), C), g (unitSphere.northPole (m + 1)) = c ∧
      IsIso (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.ofHom g) (m + 1)) := by
  obtain ⟨α, hα⟩ := hsurj (e.hom.hom (1 : ℤ))
  obtain ⟨p, rfl⟩ := Quotient.exists_rep α
  refine ⟨sphereLiftGenLoop m p, sphereLiftGenLoop_northPole m p, ?_⟩
  set g := sphereLiftGenLoop m p with hg
  have hnat := loopHomologyClass_map (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (m + 1) (Nat.succ_pos m) g (cubeToSphereGenLoop m)
  have hreb := loopHomologyClass_congr_basepoint (sphereLiftGenLoop_northPole m p).symm (Nat.succ_pos m) p
    (GenLoop.map g (cubeToSphereGenLoop m)) (coe_map_sphereLiftGenLoop m p)
  rw [hreb] at hnat
  have hp : IsIso (iteratedLoopHomologyClass (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (m + 1) (Nat.succ_pos m) p) :=
    isIso_of_hom_one_eq e _ (by rw [← hα]; rfl)
  have hs := isIso_loopHomologyClass_cubeToSphere_of_one_le m (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (Nat.succ_pos m)
  rw [hnat] at hp
  exact IsIso.of_isIso_comp_left (iteratedLoopHomologyClass (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (m + 1) (Nat.succ_pos m)
    (cubeToSphereGenLoop m)) _

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
