import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopySuspension
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyToHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.TautologicalHomologyClass
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.MeridianBandSlides
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyHom
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyVanishing

noncomputable section

open Set Topology CategoryTheory
open scoped Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology Hemisphere HomotopySuspension

namespace SphereHomotopyToHomology

variable (m : ℕ)

abbrev intModuleCat : Type 1 := ModuleCat.{0} ℤ
abbrev intCoefficients : intModuleCat := ModuleCat.of ℤ ℤ

abbrev connectingHomCapEquator := pairConnectingHom intModuleCat intCoefficients (subspaceInclusion (TopCat.of (closedUpper (m + 1))) (equatorInClosedUpper m)) (subspaceInclusion_injective _ _)
  (m + 2) (m + 1) rfl
abbrev capInclusionRelativeHom := relativeSingularHomologyMapOfMapsTo intModuleCat intCoefficients (⟨Subtype.val, continuous_subtype_val⟩ : C(closedUpper (m + 1), Sphere m))
  (ExcisionComparison.mapsTo_subtypeVal_of_subset (closedUpper (m + 1)) (equator (m + 1)) (closedLower (m + 1)) equator_subset_closedLower) (m + 2)
abbrev sphereToRelativeHom := toRelativeSingularHomology intModuleCat intCoefficients (subspaceInclusion (TopCat.of (Sphere m)) (closedLower (m + 1))) (m + 2)

theorem bijective_sphere_succ_of_isIso_of_bijective_equator (hd : IsIso (connectingHomCapEquator m)) (hi : IsIso (capInclusionRelativeHom m)) (hj : IsIso (sphereToRelativeHom m))
    (hbase : Function.Bijective
      (homotopyGroupToIntegralHomology (m + 1) (Nat.succ_pos m) : π_ (m + 1) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩ → _)) :
    Function.Bijective
      (homotopyGroupToIntegralHomology (m + 2) (Nat.succ_pos (m + 1)) : π_ (m + 2) (Sphere m) (basepoint (m + 1)) → _) := by
  let d := (asIso (connectingHomCapEquator m)).toLinearEquiv
  let i := (asIso (capInclusionRelativeHom m)).toLinearEquiv
  let j := (asIso (sphereToRelativeHom m)).toLinearEquiv
  let σ : singularHomology intModuleCat intCoefficients (TopCat.of (equatorInClosedUpper m)) (m + 1) → singularHomology intModuleCat intCoefficients (TopCat.of (Sphere m)) (m + 2) :=
    fun c => j.symm (i (d.symm c))
  have hσ : Function.Bijective σ :=
    j.symm.bijective.comp (i.bijective.comp d.symm.bijective)
  refine bijective_of_comm_square (E := suspension m) (σ := σ) ?_ hbase (suspension_surjective m) hσ
  intro α
  set γ := (Equiv.ofBijective _ (boundaryMap_bijective m)).symm α with hγ
  have hbd : RelativeHomotopyGroup.boundaryMap γ = α := boundaryMap_ofBijective_symm m α
  have hjβ : RelativeHomotopyGroup.absoluteToRelative (basepoint_mem_closedLower (m + 1)) (suspension m α) = upperHemisphereInclusionMap m γ :=
    absoluteToRelative_suspension m α
  apply j.injective
  change (sphereToRelativeHom m).hom (homotopyGroupToIntegralHomology (m + 2) _ (suspension m α)) = j (j.symm (i (d.symm (homotopyGroupToIntegralHomology (m + 1) _ α))))
  rw [LinearEquiv.apply_symm_apply]
  rw [← relativeHomotopyToIntegralHomology_absoluteToRelative (hx := basepoint_mem_closedLower (m + 1)), hjβ]
  have hnat : relativeHomotopyToIntegralHomology (basepoint_mem_closedLower (m + 1)) (m + 1) (upperHemisphereInclusionMap m γ) =
      (capInclusionRelativeHom m).hom (relativeHomotopyToIntegralHomology (closedUpperBasepoint_mem_equatorInClosedUpper m) (m + 1) γ) := by
    have := relativeHomotopyToHomology_map intModuleCat intCoefficients (closedUpperBasepoint_mem_equatorInClosedUpper m) (m + 1)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(closedUpper (m + 1), Sphere m))
      (ExcisionComparison.mapsTo_subtypeVal_of_subset (closedUpper (m + 1)) (equator (m + 1)) (closedLower (m + 1)) equator_subset_closedLower) γ
    change (relativeHomotopyToHomology intModuleCat intCoefficients _ (m + 1) (upperHemisphereInclusionMap m γ)).hom 1 = (capInclusionRelativeHom m).hom ((relativeHomotopyToHomology intModuleCat intCoefficients _ (m + 1) γ).hom 1)
    erw [this]
    rfl
  rw [hnat]
  change i (relativeHomotopyToIntegralHomology (closedUpperBasepoint_mem_equatorInClosedUpper m) (m + 1) γ) = i (d.symm (homotopyGroupToIntegralHomology (m + 1) _ α))
  congr 1
  apply d.injective
  rw [LinearEquiv.apply_symm_apply]
  change (connectingHomCapEquator m).hom (relativeHomotopyToIntegralHomology (closedUpperBasepoint_mem_equatorInClosedUpper m) (m + 1) γ) = _
  rw [pairConnectingHom_relativeHomotopyToIntegralHomology, hbd]

def capEquatorHomeomorphSphere : equatorInClosedUpper m ≃ₜ unitSphere (m + 1) :=
  (preimageValHomeomorph (equator_subset_closedUpper (n := m + 1))).trans equatorHomeomorphSphere

theorem homotopyGroupToIntegralHomology_bijective_of_isIso
    (hH : ∀ m : ℕ, IsIso (connectingHomCapEquator m) ∧ IsIso (capInclusionRelativeHom m) ∧ IsIso (sphereToRelativeHom m)) :
    ∀ (n : ℕ) (x : unitSphere (n + 1)),
      Function.Bijective (homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) : π_ (n + 1) (unitSphere (n + 1)) x → _) := by
  intro n
  induction n with
  | zero => exact fun x => homotopyGroupToIntegralHomology_one_bijective_unitSphere x
  | succ m ih =>
    have hbase : Function.Bijective
        (homotopyGroupToIntegralHomology (m + 1) (Nat.succ_pos m) : π_ (m + 1) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩ → _) := by
      rw [homotopyGroupToIntegralHomology_bijective_iff_of_homeomorph (Nat.succ_pos m) (capEquatorHomeomorphSphere m)]
      exact ih _
    obtain ⟨hd, hi, hj⟩ := hH m
    have h0 := bijective_sphere_succ_of_isIso_of_bijective_equator m hd hi hj hbase
    exact fun x => homotopyGroupToIntegralHomology_unitSphere_bijective_of_basepoint (Nat.succ_pos (m + 1)) (basepoint (m + 1)) h0 x

theorem isIso_hemisphereSuspensionMaps (m : ℕ) : IsIso (connectingHomCapEquator m) ∧ IsIso (capInclusionRelativeHom m) ∧ IsIso (sphereToRelativeHom m) :=
  ⟨SphereBandRetraction.isIso_pairConnectingHom_equatorToClosedUpper intModuleCat intCoefficients (m + 1) m,
   SphereBandRetraction.isIso_relativeSingularHomologyMapOfMapsTo_closedUpper_closedLower intModuleCat intCoefficients (m + 1) _ (m + 2),
   SphereBandRetraction.isIso_toRelativeSingularHomology_closedLowerToSphere intModuleCat intCoefficients (m + 1) (m + 2) (by omega)⟩

theorem homotopyGroupToIntegralHomology_bijective_unitSphere (n : ℕ) (x : unitSphere (n + 1)) :
    Function.Bijective
      (homotopyGroupToIntegralHomology (n + 1) (Nat.succ_pos n) : π_ (n + 1) (unitSphere (n + 1)) x → _) :=
  homotopyGroupToIntegralHomology_bijective_of_isIso isIso_hemisphereSuspensionMaps n x

end SphereHomotopyToHomology

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
