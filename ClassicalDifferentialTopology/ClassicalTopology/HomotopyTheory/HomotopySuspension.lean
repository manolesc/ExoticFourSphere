import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.ExcisionComparisonSurjective
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereDecomposition
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeGenLoopConstructions
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereWeakHomotopyEquiv
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology Hemisphere

namespace HomotopySuspension

variable (n : ℕ)

def hemisphereCellPair : DisjointOpenCellPair (unitSphere (n + 1)) n n where
  firstCell := openUpper n
  secondCell := openLower n
  isOpen_firstCell := isOpen_openUpper
  isOpen_secondCell := isOpen_openLower
  disjoint_firstCell_secondCell := disjoint_openUpper_openLower
  firstChart := openUpperHomeomorphBall
  secondChart := openLowerHomeomorphBall

abbrev basepoint : unitSphere (n + 1) := (equatorBasepoint (n := n) : unitSphere (n + 1))

lemma basepoint_mem_equator : basepoint n ∈ equator n := (equatorBasepoint (n := n)).2
lemma basepoint_mem_closedUpper : basepoint n ∈ closedUpper n := equator_subset_closedUpper (basepoint_mem_equator n)
lemma basepoint_mem_closedLower : basepoint n ∈ closedLower n := equator_subset_closedLower (basepoint_mem_equator n)

theorem bijective_map_id_closedLower_complSingleton {i : ℕ} (p : unitSphere (n + 1)) (hp : p ∈ openUpper n) (hpB : p ∉ closedLower n) :
    Function.Bijective (RelativeHomotopyGroup.map (n := i + 1) (hx := basepoint_mem_closedLower n) (x := basepoint n)
      (ContinuousMap.id (unitSphere (n + 1))) (ExcisionComparison.mapsTo_id_compl_singleton_of_not_mem hpB)) := by
  apply RelativeHomotopyGroup.bijective_map_of_isWeakHomotopyEquiv
  · exact isWeakHomotopyEquiv_id
  · have : RelativeHomotopyGroup.restrictPair (ContinuousMap.id (unitSphere (n + 1)))
        (ExcisionComparison.mapsTo_id_compl_singleton_of_not_mem hpB) = (lowerCapHomotopyEquivPunctured p hp).toFun := by
      ext z; rfl
    rw [this]; exact (lowerCapHomotopyEquivPunctured p hp).isWeakHomotopyEquiv

theorem bijective_map_inclusionComplSingleton_punctured {i : ℕ} (p q : unitSphere (n + 1)) (hp : p ∈ openUpper n)
    (hq : q ∈ openLower n) (hqK : q ∉ closedUpper n) (hpx : basepoint n ≠ p) :
    Function.Bijective (RelativeHomotopyGroup.map (n := i) (x := (⟨basepoint n, basepoint_mem_closedUpper n⟩ : closedUpper n))
      (A := (Subtype.val ⁻¹' (closedUpper n \ {p}) : Set (closedUpper n)))
      (B := (Subtype.val ⁻¹' ({p}ᶜ : Set (unitSphere (n + 1))) : Set (({q}ᶜ : Set (unitSphere (n + 1))))))
      (hx := ⟨basepoint_mem_closedUpper n, ExcisionComparison.mem_compl_singleton_of_ne hpx⟩)
      (ExcisionComparison.inclusionComplSingleton (closedUpper n) hqK) (fun _ hz => hz.2)) := by
  let φ := ExcisionComparison.inclusionComplSingleton (closedUpper n) hqK
  let ψ := retractionOntoUpperCap q hq
  let Hh := deformationRetractOntoUpperCap q hq
  have hφ_eq : φ = upperCapInclusionPunctured q hq := by ext z; rfl
  have hψφ : ∀ z, ψ (φ z) = z := fun z => by
    have := congrFun (congrArg DFunLike.coe (retractionOntoUpperCap_comp_upperCapInclusionPunctured q hq)) z
    rw [hφ_eq]; exact this
  have hψ : Set.MapsTo ψ (Subtype.val ⁻¹' ({p}ᶜ : Set (unitSphere (n + 1))))
      (Subtype.val ⁻¹' (closedUpper n \ {p}) : Set (closedUpper n)) := by
    intro z hz
    have h1 : ((Hh (1, z) : ({q}ᶜ : Set (unitSphere (n + 1)))) : unitSphere (n + 1)) =
        ((ψ z : closedUpper n) : unitSphere (n + 1)) := by
      rw [Hh.apply_one]; rfl
    refine ⟨(ψ z).2, ?_⟩
    change ((ψ z : closedUpper n) : unitSphere (n + 1)) ∈ ({p}ᶜ : Set _)
    rw [← h1]
    exact deformationRetractOntoUpperCap_ne q hq p hp 1 z hz
  let F : (φ.comp ψ).Homotopy (ContinuousMap.id _) :=
    { toFun := fun sw => Hh (unitInterval.symm sw.1, sw.2)
      continuous_toFun := Hh.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun w => by
        change Hh (unitInterval.symm 0, w) = _
        rw [unitInterval.symm_zero, Hh.apply_one, hφ_eq]
      map_one_left := fun w => by
        change Hh (unitInterval.symm 1, w) = _
        rw [unitInterval.symm_one, Hh.apply_zero] }
  refine RelativeHomotopyGroup.bijective_map_of_leftInverse_of_homotopic_id φ (fun _ hz => hz.2) ψ hψ hψφ F ?_ ?_ ?_ i
  · intro s z hz
    exact deformationRetractOntoUpperCap_ne q hq p hp _ z hz
  · intro s
    change Hh (unitInterval.symm s, φ ⟨basepoint n, basepoint_mem_closedUpper n⟩) = _
    exact deformationRetractOntoUpperCap_apply_of_mem_closedUpper q hq _ _ (basepoint_mem_closedUpper n)

lemma preimage_equator_subset_preimage_diff_singleton {p : unitSphere (n + 1)} (hp : p ∉ equator n) :
    (Subtype.val ⁻¹' equator n : Set (closedUpper n)) ⊆ Subtype.val ⁻¹' (closedUpper n \ {p}) :=
  fun z hz => ⟨z.2, fun (h : (z : unitSphere (n + 1)) = p) => hp (h ▸ hz)⟩

lemma not_mem_equator_of_mem_openUpper {p : unitSphere (n + 1)} (hp : p ∈ openUpper n) : p ∉ equator n := by
  intro h
  rw [mem_openUpper] at hp
  have : (p : EuclideanSpace ℝ (Fin (n + 1 + 1))) (Fin.last (n + 1)) = 0 := h
  rw [this] at hp; exact lt_irrefl _ hp

theorem bijective_map_inclusionComplSingleton_equator {i : ℕ} (p q : unitSphere (n + 1)) (hp : p ∈ openUpper n) (hq : q ∈ openLower n)
    (hpC : p ∉ equator n) (hqK : q ∉ closedUpper n)
    (hwe : IsWeakHomotopyEquiv (RelativeHomotopyGroup.restrictPair (ContinuousMap.id (closedUpper n))
      (preimage_equator_subset_preimage_diff_singleton n hpC))) :
    Function.Bijective (RelativeHomotopyGroup.map (n := i + 1) (hx := basepoint_mem_equator n)
      (x := (⟨basepoint n, basepoint_mem_closedUpper n⟩ : closedUpper n))
      (ExcisionComparison.inclusionComplSingleton (closedUpper n) hqK) (ExcisionComparison.mapsTo_inclusionComplSingleton (closedUpper n) (equator n) hqK hpC)) := by
  have hpx : basepoint n ≠ p := fun h => hpC (h ▸ basepoint_mem_equator n)
  have h1 : Function.Bijective (RelativeHomotopyGroup.map (n := i + 1) (hx := basepoint_mem_equator n)
      (x := (⟨basepoint n, basepoint_mem_closedUpper n⟩ : closedUpper n)) (ContinuousMap.id (closedUpper n))
      (preimage_equator_subset_preimage_diff_singleton n hpC)) :=
    RelativeHomotopyGroup.bijective_map_of_isWeakHomotopyEquiv _ _ isWeakHomotopyEquiv_id hwe
  have h2 := bijective_map_inclusionComplSingleton_punctured n (i := i + 1) p q hp hq hqK hpx
  convert h2.comp h1 using 1
  funext a
  obtain ⟨a₀, rfl⟩ := RelativeHomotopyGroup.mk_surjective a
  rw [Function.comp_apply, RelativeHomotopyGroup.map_mk, RelativeHomotopyGroup.map_mk]
  erw [RelativeHomotopyGroup.map_mk]
  exact congrArg _ (RelativeGenLoop.ext _ _ fun _ => rfl)

theorem surjective_map_val_closedUpper_closedLower {i : ℕ} (hi : i + 2 ≤ n + n) :
    Function.Surjective (RelativeHomotopyGroup.map (n := i + 1) (hx := basepoint_mem_equator n)
      (x := (⟨basepoint n, basepoint_mem_closedUpper n⟩ : closedUpper n))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(closedUpper n, unitSphere (n + 1)))
      (ExcisionComparison.mapsTo_subtypeVal_of_subset (closedUpper n) (equator n) (closedLower n) equator_subset_closedLower)) := by
  refine ExcisionComparison.surjective_map_val_of_bijective_map_compl (hemisphereCellPair n) (basepoint_mem_equator n)
    (basepoint_mem_closedUpper n) (basepoint_mem_closedLower n) equator_subset_closedLower ?_ ?_ ?_ ?_ hi ?_ ?_
  · exact disjoint_openUpper_closedLower
  · exact openLower_subset_closedLower
  · exact disjoint_openLower_closedUpper
  · exact Set.disjoint_left.mpr fun p hp hpe => not_mem_equator_of_mem_openUpper n hp hpe
  · intro p q hpC hqK hp hq
    exact bijective_map_inclusionComplSingleton_equator n p q hp hq hpC hqK
      (isWeakHomotopyEquiv_of_inclusion_equator_closedUpperPunctured p hp _ fun _ => rfl)
  · intro p hpB hp
    exact bijective_map_id_closedLower_complSingleton n p hp hpB

section

variable (m : ℕ)

abbrev Sphere : Type := unitSphere (m + 2)

abbrev equatorInClosedUpper : Set (closedUpper (m + 1)) := Subtype.val ⁻¹' equator (m + 1)

abbrev closedUpperBasepoint : closedUpper (m + 1) := ⟨basepoint (m + 1), basepoint_mem_closedUpper (m + 1)⟩

lemma closedUpperBasepoint_mem_equatorInClosedUpper : closedUpperBasepoint m ∈ equatorInClosedUpper m := basepoint_mem_equator (m + 1)

abbrev upperHemisphereInclusionMap : RelativeHomotopyGroup (m + 1) (closedUpper (m + 1)) (equatorInClosedUpper m) (closedUpperBasepoint m) (closedUpperBasepoint_mem_equatorInClosedUpper m) →
    RelativeHomotopyGroup (m + 1) (Sphere m) (closedLower (m + 1)) (basepoint (m + 1)) (basepoint_mem_closedLower (m + 1)) :=
  RelativeHomotopyGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(closedUpper (m + 1), Sphere m))
    (ExcisionComparison.mapsTo_subtypeVal_of_subset (closedUpper (m + 1)) (equator (m + 1)) (closedLower (m + 1)) equator_subset_closedLower)

lemma upperHemisphereInclusionMap_surjective : Function.Surjective (upperHemisphereInclusionMap m) := surjective_map_val_closedUpper_closedLower (m + 1) (i := m) (by omega)

lemma boundaryMap_bijective : Function.Bijective
    (RelativeHomotopyGroup.boundaryMap : RelativeHomotopyGroup (m + 1) (closedUpper (m + 1)) (equatorInClosedUpper m) (closedUpperBasepoint m) (closedUpperBasepoint_mem_equatorInClosedUpper m) →
      HomotopyGroup (Fin (m + 1)) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩) :=
  RelativeHomotopyGroup.bijective_boundaryMap_of_contractibleSpace

lemma absoluteToRelative_bijective : Function.Bijective
    (RelativeHomotopyGroup.absoluteToRelative (n := m + 1) (X := Sphere m) (A := closedLower (m + 1)) (x := basepoint (m + 1))
      (basepoint_mem_closedLower (m + 1))) :=
  RelativeHomotopyGroup.bijective_absoluteToRelative_of_contractibleSpace

def suspension : HomotopyGroup (Fin (m + 1)) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩ →
    HomotopyGroup (Fin (m + 2)) (Sphere m) (basepoint (m + 1)) :=
  fun α => (Equiv.ofBijective _ (absoluteToRelative_bijective m)).symm
    (upperHemisphereInclusionMap m ((Equiv.ofBijective _ (boundaryMap_bijective m)).symm α))

lemma absoluteToRelative_suspension (α : HomotopyGroup (Fin (m + 1)) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩) :
    RelativeHomotopyGroup.absoluteToRelative (basepoint_mem_closedLower (m + 1)) (suspension m α) =
      upperHemisphereInclusionMap m ((Equiv.ofBijective _ (boundaryMap_bijective m)).symm α) :=
  (Equiv.ofBijective _ (absoluteToRelative_bijective m)).apply_symm_apply _

lemma boundaryMap_ofBijective_symm (α : HomotopyGroup (Fin (m + 1)) (equatorInClosedUpper m) ⟨closedUpperBasepoint m, closedUpperBasepoint_mem_equatorInClosedUpper m⟩) :
    RelativeHomotopyGroup.boundaryMap ((Equiv.ofBijective _ (boundaryMap_bijective m)).symm α) = α :=
  (Equiv.ofBijective _ (boundaryMap_bijective m)).apply_symm_apply _

theorem suspension_surjective : Function.Surjective (suspension m) := by
  intro β
  obtain ⟨γ, hγ⟩ := upperHemisphereInclusionMap_surjective m (RelativeHomotopyGroup.absoluteToRelative (basepoint_mem_closedLower (m + 1)) β)
  refine ⟨RelativeHomotopyGroup.boundaryMap γ, ?_⟩
  apply (absoluteToRelative_bijective m).1
  rw [absoluteToRelative_suspension, ← hγ]
  congr 1
  exact (Equiv.ofBijective _ (boundaryMap_bijective m)).symm_apply_apply γ

end

end HomotopySuspension

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
