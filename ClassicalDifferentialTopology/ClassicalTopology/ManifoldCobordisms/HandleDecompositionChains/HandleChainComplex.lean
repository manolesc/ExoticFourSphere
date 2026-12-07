import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleDecompositionData
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscRelativeHomologyBasis
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CollarDeformationRetraction
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BasedChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.StableSphereIntersectionPoints
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexZeroBoundarySign
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
  ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

noncomputable section

universe v u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{0} n}

open NondegenerateHeightFunction

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

def extendedLevel (m : ℕ) : ℝ := if m ≤ n + 2 then D.regularLevel m else 1

lemma extendedLevel_of_le {m : ℕ} (hm : m ≤ n + 2) : D.extendedLevel m = D.regularLevel m := by simp only [extendedLevel, if_pos hm]

lemma extendedLevel_of_lt {m : ℕ} (hm : n + 2 < m) : D.extendedLevel m = 1 := by simp only [extendedLevel, if_neg (not_le.2 hm)]

lemma monotone_extendedLevel : Monotone D.extendedLevel := by
  refine monotone_nat_of_le_succ fun m => ?_
  by_cases hm : m + 1 ≤ n + 2
  · rw [D.extendedLevel_of_le (by omega), D.extendedLevel_of_le hm]; exact D.regularLevel_le_regularLevel (Nat.le_succ m) hm
  · rw [D.extendedLevel_of_lt (m := m + 1) (by omega)]
    by_cases hm' : m ≤ n + 2
    · rw [D.extendedLevel_of_le hm']; exact (D.regularLevel_lt_one m hm').le
    · rw [D.extendedLevel_of_lt (by omega)]

def sublevelFiltration (m : ℕ) : Set C.total := T.toFun ⁻¹' Iic (D.extendedLevel m)

lemma sublevelFiltration_subset_succ : ∀ m, D.sublevelFiltration m ⊆ D.sublevelFiltration (m + 1) := fun m _ hx => le_trans (mem_Iic.1 hx) (D.monotone_extendedLevel (Nat.le_succ m))

lemma sublevelFiltration_eq_univ {m : ℕ} (hm : n + 2 < m) : D.sublevelFiltration m = univ :=
  eq_univ_of_forall fun x => by show T.toFun x ≤ D.extendedLevel m; rw [D.extendedLevel_of_lt hm]; exact (T.mem_Icc x).2

lemma sublevelFiltration_add_three : D.sublevelFiltration (n + 3) = univ := D.sublevelFiltration_eq_univ (by omega)

lemma index_eq_of_mem_Ioo_regularLevel {z : C.total} (hz : z ∈ T.criticalSet) {m : ℕ} (hm : m ≤ n + 1) (h1 : D.regularLevel m < T.toFun z)
    (h2 : T.toFun z < D.regularLevel (m + 1)) : T.index z hz = m := by
  obtain ⟨s1, s2⟩ := D.criticalValue_between_regularLevels z hz
  have hi := T.index_le z hz
  have a1 : m < T.index z hz + 1 := by
    by_contra hle; exact absurd ((D.regularLevel_le_regularLevel (not_lt.1 hle) (by omega)).trans_lt h1) (not_lt.2 s2.le)
  have a2 : T.index z hz < m + 1 := by
    by_contra hle; exact absurd ((D.regularLevel_le_regularLevel (not_lt.1 hle) (by omega)).trans_lt s1) (not_lt.2 h2.le)
  omega

lemma toFun_lt_regularLevel_of_mem_criticalSet {z : C.total} (hz : z ∈ T.criticalSet) : T.toFun z < D.regularLevel (n + 2) :=
  (D.criticalValue_between_regularLevels z hz).2.trans_le (D.regularLevel_le_regularLevel (by have := T.index_le z hz; omega) le_rfl)

section

variable (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

theorem isZero_relativeSingularHomology_sublevel_of_ne {m : ℕ} (hm : m ≤ n + 1) (k : ℕ) (hk : k ≠ m) :
    IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m)))) k) := by
  classical
  exact T.isZero_relativeSingularHomology_of_index_ne Cat R (D.regularLevel_pos m (by omega)) k _ (D.regularLevel_le_regularLevel (Nat.le_succ m) (by omega))
    (D.regularLevel_lt_one (m + 1) (by omega)) (fun x hx => ⟨D.toFun_ne_regularLevel_of_mem_criticalSet hx (by omega), D.toFun_ne_regularLevel_of_mem_criticalSet hx (by omega)⟩) le_rfl
    fun x hx h1 h2 => by rw [D.index_eq_of_mem_Ioo_regularLevel hx hm h1 h2]; exact hk.symm

theorem isZero_relativeSingularHomology_total_sublevel (k : ℕ) : IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))) k) := by
  obtain ⟨e⟩ := T.nonempty_relativeSingularHomology_total_iso Cat R (le_refl (D.regularLevel (n + 2))) (D.regularLevel_pos _ le_rfl) (D.regularLevel_lt_one _ le_rfl)
    (fun x hx => D.toFun_lt_regularLevel_of_mem_criticalSet hx) k
  refine IsZero.of_iso ?_ e
  have hid : IsIso (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel (n + 2))))) :=
    CellularFiltration.isIso_subspaceInclusion_of_eq_univ (eq_univ_of_forall fun x => x.2)
  exact NondegenerateHeightFunction.isZero_relativeSingularHomology_of_isIso_singularHomologyMap Cat R _ (subspaceInclusion_injective _ _)
    (fun j => isIso_singularHomologyMap_of_isIso Cat R _ j) k

theorem isCellLike_sublevelFiltration : CellularFiltration.HasConcentratedRelativeHomology (X := TopCat.of C.total) Cat R D.sublevelFiltration D.sublevelFiltration_subset_succ := by
  intro m k hk
  refine IsZero.of_iso ?_ (relativeSingularHomologyIsoPreimage Cat R (D.sublevelFiltration_subset_succ m) k)
  have key : ∀ (s t : ℝ), s = D.extendedLevel m → t = D.extendedLevel (m + 1) →
      IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic t)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s))) k) := by
    intro s t hs ht
    by_cases hm : m ≤ n + 1
    · rw [D.extendedLevel_of_le (by omega)] at hs; rw [D.extendedLevel_of_le (by omega)] at ht
      subst hs; subst ht
      exact D.isZero_relativeSingularHomology_sublevel_of_ne Cat R hm k hk
    · have ht' : t = 1 := by rw [ht, D.extendedLevel_of_lt (by omega)]
      subst ht'
      have h1 : (T.toFun ⁻¹' Iic (1 : ℝ)) = univ := eq_univ_of_forall fun x => (T.mem_Icc x).2
      by_cases hm2 : m = n + 2
      · have hs' : s = D.regularLevel (n + 2) := by rw [hs, hm2, D.extendedLevel_of_le le_rfl]
        subst hs'
        have hiso := CellularFiltration.isIso_subspaceInclusion_of_eq_univ (X := TopCat.of C.total) h1
        let φ : ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel (n + 2))) : Set ↥(T.toFun ⁻¹' Iic (1 : ℝ))) ≃ₜ ↥(T.toFun ⁻¹' Iic (D.regularLevel (n + 2))) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, (T.mem_Icc y.1).2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        exact (D.isZero_relativeSingularHomology_total_sublevel Cat R k).of_iso (relativeSingularHomologyIsoOfIsIsoPair Cat R
          (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (1 : ℝ))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))))
          (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))) (TopCat.isoOfHomeo φ).hom
          (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (1 : ℝ))) rfl (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k)
      · have hs' : s = 1 := by rw [hs, D.extendedLevel_of_lt (by omega)]
        subst hs'
        have hiso : IsIso (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (1 : ℝ))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (1 : ℝ)))) :=
          CellularFiltration.isIso_subspaceInclusion_of_eq_univ (eq_univ_of_forall fun x => x.2)
        exact NondegenerateHeightFunction.isZero_relativeSingularHomology_of_isIso_singularHomologyMap Cat R _ (subspaceInclusion_injective _ _)
          (fun j => isIso_singularHomologyMap_of_isIso Cat R _ j) k
  exact key _ _ rfl rfl

end

def descendingDiscData (m : ℕ) : T.DescendingDiscData m where
  slabData := D.gradientSlabData
  heightFunction_eq := D.heightFunction_eq
  topLevel := D.regularLevel (m + 1)
  lt_topLevel p := by have := (D.criticalValue_between_regularLevels p.1 p.mem_criticalSet).2; rw [p.index_eq] at this; exact this
  adaptedChart := D.adaptedChart
  radius := D.chartRadius
  radius_pos p := (D.unstableSphereRadii_succ p).radius_pos.trans (D.unstableSphereRadii_succ p).radius_lt_chartRadius
  closedBall_subset_target p := (D.unstableSphereRadii_succ p).closedBall_subset_target

@[simp] lemma descendingDiscData_topLevel (m : ℕ) : (D.descendingDiscData m).topLevel = D.regularLevel (m + 1) := rfl

def collarLevel (m : ℕ) (hm : m ≤ n + 1) : (D.descendingDiscData m).CollarLevel where
  value := D.regularLevel m
  value_pos := D.regularLevel_pos m (by omega)
  regularInteriorLevel := D.regularLevel_isRegular m (by omega)
  lower_add_two_mul_margin_le := (D.regularLevel_mem_Icc m (by omega)).1
  value_lt_criticalValue p := by have := (D.criticalValue_between_regularLevels p.1 p.mem_criticalSet).1; rw [p.index_eq] at this; exact this
  le_topLevel := D.regularLevel_le_regularLevel (Nat.le_succ m) (by omega)
  index_eq_of_mem_Icc z hz h1 h2 := D.index_eq_of_mem_Ioo_regularLevel hz hm (lt_of_le_of_ne h1 (D.toFun_ne_regularLevel_of_mem_criticalSet hz (by omega)).symm)
    (lt_of_le_of_ne h2 (D.toFun_ne_regularLevel_of_mem_criticalSet hz (by omega)))
  criticalPointAboveLevel p := D.criticalPointAboveLevel p

@[simp] lemma collarLevel_value (m : ℕ) (hm : m ≤ n + 1) : (D.collarLevel m hm).value = D.regularLevel m := rfl

def bandWidths (m : ℕ) (hm : m ≤ n + 1) : ∀ p : T.CriticalPointOfIndex m, (D.descendingDiscData m).BandWidth (D.regularLevel m) p :=
  Classical.choice ((D.descendingDiscData m).nonempty_forall_bandWidth (D.collarLevel m hm))

def descendingDiscBasis (m : ℕ) (hm : m ≤ n + 1) :
    Module.Basis (T.CriticalPointOfIndex m) ℤ ↑(relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients
      (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m)))) m) :=
  Classical.choose ((D.descendingDiscData m).exists_basis_relativeHomology_sublevel (D.collarLevel m hm) (D.bandWidths m hm))

lemma layerBasis_apply (m : ℕ) (hm : m ≤ n + 1) (p : T.CriticalPointOfIndex m) :
    D.descendingDiscBasis m hm p = ((D.descendingDiscData m).descendingDiscHomologyMap (D.collarLevel m hm) (D.bandWidths m hm) (ModuleCat.{0} ℤ)
      DescendingDiscData.integerCoefficients p m) DescendingDiscData.diskRelativeGenerator :=
  Classical.choose_spec ((D.descendingDiscData m).exists_basis_relativeHomology_sublevel (D.collarLevel m hm) (D.bandWidths m hm)) p

section

open CellularFiltration

abbrev integralLayerHomology (m k : ℕ) : ModuleCat.{0} ℤ := layerHomology (X := TopCat.of C.total) (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients D.sublevelFiltration D.sublevelFiltration_subset_succ m k

def layerHomologyIsoExtendedSublevel (m k : ℕ) : D.integralLayerHomology m k ≅ relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients
    (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.extendedLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.extendedLevel m)))) k :=
  relativeSingularHomologyIsoPreimage (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (D.sublevelFiltration_subset_succ m) k

def extendedSublevelHomeomorph (m : ℕ) (hm : m ≤ n + 2) : ↥(T.toFun ⁻¹' Iic (D.extendedLevel m)) ≃ₜ ↥(T.toFun ⁻¹' Iic (D.regularLevel m)) where
  toFun x := ⟨x.1, show T.toFun x.1 ≤ D.regularLevel m from (show T.toFun x.1 ≤ D.extendedLevel m from x.2).trans_eq (D.extendedLevel_of_le hm)⟩
  invFun x := ⟨x.1, show T.toFun x.1 ≤ D.extendedLevel m from (show T.toFun x.1 ≤ D.regularLevel m from x.2).trans_eq (D.extendedLevel_of_le hm).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def filtrationSublevelHomeomorph (m : ℕ) (hm : m + 1 ≤ n + 2) :
    ↥(D.sublevelFiltration m) ≃ₜ ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m)) : Set ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) where
  toFun x := ⟨⟨x.1, show T.toFun x.1 ≤ D.regularLevel (m + 1) from
      ((show T.toFun x.1 ≤ D.extendedLevel m from x.2).trans (D.monotone_extendedLevel (Nat.le_succ m))).trans_eq (D.extendedLevel_of_le hm)⟩,
    show T.toFun x.1 ≤ D.regularLevel m from (show T.toFun x.1 ≤ D.extendedLevel m from x.2).trans_eq (D.extendedLevel_of_le (by omega))⟩
  invFun x := ⟨x.1.1, show T.toFun x.1.1 ≤ D.extendedLevel m from (show T.toFun x.1.1 ≤ D.regularLevel m from x.2).trans_eq (D.extendedLevel_of_le (by omega)).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

abbrev filtrationSubspaceHom (m : ℕ) (hm : m + 1 ≤ n + 2) :
    TopCat.of ↥(D.sublevelFiltration m) ⟶ TopCat.of ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m)) : Set ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) :=
  (TopCat.isoOfHomeo (D.filtrationSublevelHomeomorph m hm)).hom
abbrev filtrationSpaceHom (m : ℕ) (hm : m + 1 ≤ n + 2) : TopCat.of ↥(D.sublevelFiltration (m + 1)) ⟶ TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1))) :=
  (TopCat.isoOfHomeo (D.extendedSublevelHomeomorph (m + 1) hm)).hom

lemma levelInclusion_comp_filtrationSpaceHom (m : ℕ) (hm : m + 1 ≤ n + 2) :
    CellularFiltration.levelInclusion (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ m ≫ D.filtrationSpaceHom m hm =
      D.filtrationSubspaceHom m hm ≫ subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m))) := by
  apply TopCat.ext; intro x; rfl

def layerHomologyIsoSublevel (m : ℕ) (hm : m ≤ n + 1) (k : ℕ) : D.integralLayerHomology m k ≅ relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients
    (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m)))) k :=
  relativeSingularHomologyIsoOfIsIsoPair (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (CellularFiltration.levelInclusion (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ m)
    (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m))))
    (D.filtrationSubspaceHom m (by omega)) (D.filtrationSpaceHom m (by omega)) (D.levelInclusion_comp_filtrationSpaceHom m (by omega)) (CellularFiltration.levelInclusion_injective (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ m)
    (subspaceInclusion_injective _ _) k

lemma layerHomologyIsoSublevel_hom (m : ℕ) (hm : m ≤ n + 1) (k : ℕ) : (D.layerHomologyIsoSublevel m hm k).hom =
    relativeSingularHomologyMap (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (CellularFiltration.levelInclusion (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ m)
      (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.regularLevel (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel m))))
      (D.filtrationSubspaceHom m (by omega)) (D.filtrationSpaceHom m (by omega)) (D.levelInclusion_comp_filtrationSpaceHom m (by omega)) k := rfl

theorem isZero_layerHomology_of_le {m : ℕ} (hm : n + 2 ≤ m) (k : ℕ) : IsZero (D.integralLayerHomology m k) := by
  by_cases hk : k = m
  · refine IsZero.of_iso ?_ (D.layerHomologyIsoExtendedSublevel m k)
    have h1 : (T.toFun ⁻¹' Iic (1 : ℝ)) = univ := eq_univ_of_forall fun x => (T.mem_Icc x).2
    have ht : D.extendedLevel (m + 1) = 1 := D.extendedLevel_of_lt (by omega)
    have key : ∀ (s t : ℝ), s = D.extendedLevel m → t = D.extendedLevel (m + 1) →
        IsZero (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic t)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s))) k) := by
      intro s t hs ht'
      rw [ht] at ht'; subst ht'
      by_cases hm2 : m = n + 2
      · have hs' : s = D.regularLevel (n + 2) := by rw [hs, hm2, D.extendedLevel_of_le le_rfl]
        subst hs'
        have hiso := CellularFiltration.isIso_subspaceInclusion_of_eq_univ (X := TopCat.of C.total) h1
        let φ : ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel (n + 2))) : Set ↥(T.toFun ⁻¹' Iic (1 : ℝ))) ≃ₜ ↥(T.toFun ⁻¹' Iic (D.regularLevel (n + 2))) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, (T.mem_Icc y.1).2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        exact (D.isZero_relativeSingularHomology_total_sublevel (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients k).of_iso (relativeSingularHomologyIsoOfIsIsoPair (ModuleCat.{0} ℤ)
          DescendingDiscData.integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (1 : ℝ))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))))
          (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (D.regularLevel (n + 2)))) (TopCat.isoOfHomeo φ).hom
          (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (1 : ℝ))) rfl (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k)
      · have hs' : s = 1 := by rw [hs, D.extendedLevel_of_lt (by omega)]
        subst hs'
        have hiso : IsIso (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (1 : ℝ))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (1 : ℝ)))) :=
          CellularFiltration.isIso_subspaceInclusion_of_eq_univ (eq_univ_of_forall fun x => x.2)
        exact NondegenerateHeightFunction.isZero_relativeSingularHomology_of_isIso_singularHomologyMap (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients _ (subspaceInclusion_injective _ _)
          (fun j => isIso_singularHomologyMap_of_isIso (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients _ j) k
    exact key _ _ rfl rfl
  · exact D.isCellLike_sublevelFiltration (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients m k hk

abbrev integralCellularDifferential (k : ℕ) : D.integralLayerHomology (k + 1) (k + 1) ⟶ D.integralLayerHomology k k :=
  relativeCellularDifferential (C := ModuleCat.{0} ℤ) (R := DescendingDiscData.integerCoefficients) (X := TopCat.of C.total) (G := D.sublevelFiltration) (hmono := D.sublevelFiltration_subset_succ) k

lemma cellularDifferential_comp_cellularDifferential (k : ℕ) : D.integralCellularDifferential (k + 1) ≫ D.integralCellularDifferential k = 0 :=
  tripleCellularDifferential_comp_tripleCellularDifferential (C := ModuleCat.{0} ℤ) (R := DescendingDiscData.integerCoefficients) (X := TopCat.of C.total) (G := D.sublevelFiltration) (hmono := D.sublevelFiltration_subset_succ) k

def rawCellBasis (m : ℕ) : Module.Basis (T.CriticalPointOfIndex m) ℤ ↑(D.integralLayerHomology m m) :=
  if hm : m ≤ n + 1 then (D.descendingDiscBasis m hm).map (D.layerHomologyIsoSublevel m hm m).toLinearEquiv.symm
  else
    haveI : IsEmpty (T.CriticalPointOfIndex m) := ⟨fun p => absurd (T.index_le p.1 p.mem_criticalSet) (by rw [p.index_eq]; omega)⟩
    haveI : Subsingleton ↑(D.integralLayerHomology m m) := ModuleCat.isZero_iff_subsingleton.1 (D.isZero_layerHomology_of_le (by omega) m)
    Module.Basis.empty _

def sphereBasePoint (l : ℕ) (hln : l + 1 ≤ n) [Nonempty (T.CriticalPointOfIndex (l + 1))] : DifferentialTopology.ChartLocalHomology.Sphere l :=
  Classical.choose (D.indexWindowData (l + 1) hln).exists_forall_mem_stableSphereIntersection_ne_neg

lemma neg_basePoint_notMem_stableSphereIntersection (l : ℕ) (hln : l + 1 ≤ n) [Nonempty (T.CriticalPointOfIndex (l + 1))] :
    ∀ p q, ∀ x ∈ (D.indexWindowData (l + 1) hln).stableSphereIntersection p q, x ≠ -D.sphereBasePoint l hln :=
  Classical.choose_spec (D.indexWindowData (l + 1) hln).exists_forall_mem_stableSphereIntersection_ne_neg

def signUnit (z : ℤ) : ℤˣ := if z = 1 then 1 else -1

lemma coe_unitOf {z : ℤ} (h : z * z = 1) : (signUnit z : ℤ) = z := by
  unfold signUnit
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one z h) with h1 | h1 <;> simp [h1]

open scoped _root_.Classical in
noncomputable def differentialMatrixSign : ℕ → ℤˣ
  | 0 => IndexZeroBoundaryCoefficient.connectingHomGeneratorSign * IndexZeroBoundaryCoefficient.pointClassLocalHomologySign
  | l + 1 =>
    if h : l + 1 ≤ n ∧ Nonempty (T.CriticalPointOfIndex (l + 1)) ∧ Nonempty (T.CriticalPointOfIndex (l + 1 + 1)) then
      haveI := h.2.1
      signUnit ((D.indexWindowData (l + 1) h.1).stableSphereSign (Classical.choice h.2.2) (D.sphereBasePoint l h.1))
    else 1

noncomputable def normalizingSign : ℕ → ℤˣ
  | 0 => 1
  | k + 1 => normalizingSign k * D.differentialMatrixSign k

lemma normalizingSign_succ (k : ℕ) : D.normalizingSign (k + 1) = D.normalizingSign k * D.differentialMatrixSign k := rfl

def signLinearEquiv (M : Type*) [AddCommGroup M] [Module ℤ M] (u : ℤˣ) : M ≃ₗ[ℤ] M := if u = 1 then LinearEquiv.refl ℤ M else LinearEquiv.neg ℤ

lemma signLinearEquiv_symm (M : Type*) [AddCommGroup M] [Module ℤ M] (u : ℤˣ) : (signLinearEquiv M u).symm = signLinearEquiv M u := by
  unfold signLinearEquiv; split_ifs <;> rfl

lemma apply_signLinearEquiv {M : Type*} [AddCommGroup M] [Module ℤ M] (u : ℤˣ) (f : M →ₗ[ℤ] ℤ) (x : M) : f (signLinearEquiv M u x) = (u : ℤ) * f x := by
  unfold signLinearEquiv
  rcases Int.units_eq_one_or u with h | h <;> subst h
  · simp
  · rw [if_neg (by decide)]; simp

def cellBasis (m : ℕ) : Module.Basis (T.CriticalPointOfIndex m) ℤ ↑(D.integralLayerHomology m m) := (D.rawCellBasis m).map (signLinearEquiv _ (D.normalizingSign m))

lemma cellBasis_apply (m : ℕ) (p : T.CriticalPointOfIndex m) : D.cellBasis m p = signLinearEquiv _ (D.normalizingSign m) (D.rawCellBasis m p) := by
  rw [cellBasis, Module.Basis.map_apply]

lemma cellBasis_repr (m : ℕ) (x : ↑(D.integralLayerHomology m m)) (p : T.CriticalPointOfIndex m) :
    (D.cellBasis m).repr x p = (D.normalizingSign m : ℤ) * (D.rawCellBasis m).repr x p := by
  rw [cellBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, signLinearEquiv_symm]
  exact apply_signLinearEquiv (D.normalizingSign m) ((Finsupp.lapply p).comp (D.rawCellBasis m).repr.toLinearMap) x

def handleChainComplex : HandleChainComplex.BasedChainComplex (n + 1) where
  cells k := T.CriticalPointOfIndex k
  boundaryMatrix k := LinearMap.toMatrix (D.cellBasis (k + 1)) (D.cellBasis k) (D.integralCellularDifferential k).hom
  boundaryMatrix_mul_boundaryMatrix k := by
    rw [← LinearMap.toMatrix_comp (D.cellBasis (k + 2)) (D.cellBasis (k + 1)) (D.cellBasis k)]
    have : (D.integralCellularDifferential k).hom ∘ₗ (D.integralCellularDifferential (k + 1)).hom = 0 := by
      have h := D.cellularDifferential_comp_cellularDifferential k
      rw [ModuleCat.hom_ext_iff, ModuleCat.hom_comp, ModuleCat.hom_zero] at h
      exact h
    rw [this, map_zero]
  isEmpty_cells_of_lt k hk := ⟨fun p => absurd (T.index_le p.1 p.mem_criticalSet) (by rw [p.index_eq]; omega)⟩

abbrev unnormalizedDifferentialMatrix (k : ℕ) : Matrix (T.CriticalPointOfIndex k) (T.CriticalPointOfIndex (k + 1)) ℤ :=
  LinearMap.toMatrix (D.rawCellBasis (k + 1)) (D.rawCellBasis k) (D.integralCellularDifferential k).hom

lemma handleChainComplex_boundaryMatrix_eq_sign_mul_unnormalized (k : ℕ) (p : T.CriticalPointOfIndex k) (q : T.CriticalPointOfIndex (k + 1)) :
    D.handleChainComplex.boundaryMatrix k p q = (D.differentialMatrixSign k : ℤ) * D.unnormalizedDifferentialMatrix k p q := by
  show LinearMap.toMatrix (D.cellBasis (k + 1)) (D.cellBasis k) (D.integralCellularDifferential k).hom p q = _
  rw [LinearMap.toMatrix_apply, cellBasis_apply, cellBasis_repr]
  have h2 := apply_signLinearEquiv (D.normalizingSign (k + 1)) (((Finsupp.lapply p).comp (D.rawCellBasis k).repr.toLinearMap).comp (D.integralCellularDifferential k).hom)
    (D.rawCellBasis (k + 1) q)
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe] at h2
  rw [h2, normalizingSign_succ, Units.val_mul,
    show D.unnormalizedDifferentialMatrix k p q = (D.rawCellBasis k).repr ((D.integralCellularDifferential k).hom (D.rawCellBasis (k + 1) q)) p from LinearMap.toMatrix_apply _ _ _ _ _]
  have h : ((D.normalizingSign k : ℤ)) * (D.normalizingSign k) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  linear_combination ((D.differentialMatrixSign k : ℤ) * (D.rawCellBasis k).repr ((D.integralCellularDifferential k).hom (D.rawCellBasis (k + 1) q)) p) * h

def chainsIsoLayerHomology (m : ℕ) : ModuleCat.of ℤ (D.handleChainComplex.Chains ℤ m) ≅ D.integralLayerHomology m m := (D.cellBasis m).equivFun.symm.toModuleIso

lemma handleChainComplex_ringBoundaryMatrix_int (k : ℕ) : D.handleChainComplex.castBoundaryMatrix ℤ k = D.handleChainComplex.boundaryMatrix k := by
  ext p q; simp [HandleChainComplex.BasedChainComplex.castBoundaryMatrix_apply]

lemma coordinateIso_comp_cellularDifferential (k : ℕ) :
    (D.chainsIsoLayerHomology (k + 1)).hom ≫ D.integralCellularDifferential k = ModuleCat.ofHom (D.handleChainComplex.boundary ℤ k) ≫ (D.chainsIsoLayerHomology k).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  show D.integralCellularDifferential k ((D.cellBasis (k + 1)).equivFun.symm y) = (D.cellBasis k).equivFun.symm (D.handleChainComplex.boundary ℤ k y)
  apply (D.cellBasis k).equivFun.injective
  rw [LinearEquiv.apply_symm_apply, HandleChainComplex.BasedChainComplex.boundary_apply, D.handleChainComplex_ringBoundaryMatrix_int, Module.Basis.equivFun_apply]
  have h := LinearMap.toMatrix_mulVec_repr (D.cellBasis (k + 1)) (D.cellBasis k) (D.integralCellularDifferential k).hom ((D.cellBasis (k + 1)).equivFun.symm y)
  have hy : ⇑((D.cellBasis (k + 1)).repr ((D.cellBasis (k + 1)).equivFun.symm y)) = y := by
    ext q; rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hy] at h
  exact h.symm

def shortComplexSuccIsoCellular (k : ℕ) : D.handleChainComplex.shortComplex ℤ (k + 1) ≅
    relativeCellularShortComplex (C := ModuleCat.{0} ℤ) (R := DescendingDiscData.integerCoefficients) (X := TopCat.of C.total) (G := D.sublevelFiltration) (hmono := D.sublevelFiltration_subset_succ) k :=
  ShortComplex.isoMk (D.chainsIsoLayerHomology (k + 2)) (D.chainsIsoLayerHomology (k + 1)) (D.chainsIsoLayerHomology k) (D.coordinateIso_comp_cellularDifferential (k + 1)) (D.coordinateIso_comp_cellularDifferential k)

def shortComplexZeroIsoCellular : D.handleChainComplex.shortComplex ℤ 0 ≅
    relativeCellularShortComplexZero (C := ModuleCat.{0} ℤ) (R := DescendingDiscData.integerCoefficients) (X := TopCat.of C.total) (G := D.sublevelFiltration) (hmono := D.sublevelFiltration_subset_succ) :=
  ShortComplex.isoMk (D.chainsIsoLayerHomology 1) (D.chainsIsoLayerHomology 0) (D.chainsIsoLayerHomology 0) (D.coordinateIso_comp_cellularDifferential 0)
    (by show (D.chainsIsoLayerHomology 0).hom ≫ 0 = ModuleCat.ofHom (D.handleChainComplex.boundaryToPred ℤ 0) ≫ (D.chainsIsoLayerHomology 0).hom
        rw [HandleChainComplex.BasedChainComplex.boundaryToPred_zero, ModuleCat.ofHom_zero, zero_comp, comp_zero])

def homologyIsoRelativeHomologyBottomSublevel (k : ℕ) :
    D.handleChainComplex.homology ℤ k ≅ relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (subspaceInclusion (TopCat.of C.total) (D.sublevelFiltration 0)) k := by
  refine D.handleChainComplex.homologyIsoShortComplex ℤ k ≪≫ ?_
  cases k with
  | zero => exact ShortComplex.homologyMapIso D.shortComplexZeroIsoCellular ≪≫ cellularHomologyZeroIsoRelativeHomology (D.isCellLike_sublevelFiltration _ _) D.sublevelFiltration_add_three
  | succ k => exact ShortComplex.homologyMapIso (D.shortComplexSuccIsoCellular k) ≪≫ cellularHomologySuccIsoRelativeHomology (D.isCellLike_sublevelFiltration _ _) D.sublevelFiltration_add_three k

theorem nonempty_levelFlow : Nonempty (C.SublevelProductFlow T.toFun (D.regularLevel 0)) := by
  classical
  obtain ⟨a', h0a', ha'1, hreg⟩ : ∃ a', D.regularLevel 0 < a' ∧ a' ≤ 1 ∧ ∀ x ∈ T.criticalSet, a' < T.toFun x := by
    by_cases hne : T.criticalSet.Nonempty
    · obtain ⟨z, hz, hmin⟩ := T.finite_criticalSet.exists_minimalFor T.toFun T.criticalSet hne
      refine ⟨(D.regularLevel 0 + T.toFun z) / 2, by linarith [(D.criticalValue_between_regularLevels z hz).1, D.regularLevel_le_regularLevel (Nat.zero_le (T.index z hz)) (by have := T.index_le z hz; omega)],
        by linarith [T.toFun_lt_one_of_mem_criticalSet hz, D.regularLevel_lt_one 0 (by omega)], fun x hx => ?_⟩
      have hzx : T.toFun z ≤ T.toFun x := not_lt.1 fun h => (lt_irrefl _ (lt_of_lt_of_le h (hmin hx h.le)))
      have hz0 : D.regularLevel 0 < T.toFun z := (D.regularLevel_le_regularLevel (Nat.zero_le _) (by have := T.index_le z hz; omega)).trans_lt (D.criticalValue_between_regularLevels z hz).1
      linarith
    · exact ⟨1, D.regularLevel_lt_one 0 (by omega), le_rfl, fun x hx => absurd ⟨x, hx⟩ hne⟩
  exact C.nonempty_sublevelProductFlow T.contMDiff T.preimage_zero T.preimage_one T.mem_Icc (D.regularLevel_pos 0 (by omega)) h0a' ha'1
    fun x hx hcrit => absurd (hreg x hcrit) (not_lt.2 hx)

def homologyIsoRelativeHomologyBottom (k : ℕ) : D.handleChainComplex.homology ℤ k ≅ relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.incomingInclusionContinuousMap) k :=
  D.homologyIsoRelativeHomologyBottomSublevel k ≪≫
    relativeSingularHomologyIsoOfIsIsoPair (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (subspaceInclusion (TopCat.of C.total) (D.sublevelFiltration 0))
      (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (D.regularLevel 0))) (TopCat.isoOfHomeo (D.extendedSublevelHomeomorph 0 (Nat.zero_le _))).hom (𝟙 _)
      (by apply TopCat.ext; intro x; rfl) (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k ≪≫
    ((Classical.choice D.nonempty_levelFlow).relativeSingularHomologyBottomIsoSublevel T.contMDiff.continuous (fun w => (T.mem_Icc w).1)
      (D.regularLevel_pos 0 (by omega)).le (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients k).symm

end

end HandleDecompositionData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
