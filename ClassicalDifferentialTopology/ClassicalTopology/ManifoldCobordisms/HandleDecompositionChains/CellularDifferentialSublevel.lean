import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BoundaryCoefficientIntersectionNumber
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
  ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{0} n}

open NondegenerateHeightFunction

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

def indexWindowLowerRegularLevel (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)] : (D.indexWindowData k hkn).LowerRegularLevel where
  level := D.regularLevel k
  level_pos := D.regularLevel_pos k (by omega)
  regularInteriorLevel := D.regularLevel_isRegular k (by omega)
  lower_add_two_mul_margin_le := (D.regularLevel_mem_Icc k (by omega)).1
  level_lt_criticalValue p := by have := (D.criticalValue_between_regularLevels p.1 p.mem_criticalSet).1; rw [p.index_eq] at this; exact this
  lowerLevel_le := le_rfl

def indexWindowUpperLevel (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)] : (D.indexWindowData k hkn).NextIndexUpperLevel where
  level := D.regularLevel (k + 1 + 1)
  upperLevel_le := D.regularLevel_le_regularLevel (Nat.le_succ _) (by omega)
  criticalValue_lt q := by have := (D.criticalValue_between_regularLevels q.1 q.mem_criticalSet).2; rw [q.index_eq] at this; exact this
  lt_criticalValue_of_index_ge z hz h := (D.regularLevel_le_regularLevel h (by have := T.index_le z hz; omega)).trans_lt (D.criticalValue_between_regularLevels z hz).1

section

open CellularFiltration IndexWindowData

variable (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)]

theorem layerHomologyIsoSublevel_conj_cellularDifferential :
    (D.layerHomologyIsoSublevel (k + 1) (by omega) (k + 1)).inv ≫ D.integralCellularDifferential k ≫ (D.layerHomologyIsoSublevel k (by omega) k).hom =
      (D.indexWindowData k (by omega)).sublevelTripleConnectingHom (D.indexWindowLowerRegularLevel k (by omega)).toCollarLevel (D.indexWindowUpperLevel k (by omega)) (ModuleCat.{0} ℤ)
          DescendingDiscData.integerCoefficients k ≫
        ((D.indexWindowData k (by omega)).middleLowerRelativeHomologyIso (D.indexWindowLowerRegularLevel k (by omega)).toCollarLevel (D.indexWindowUpperLevel k (by omega)) (ModuleCat.{0} ℤ)
          DescendingDiscData.integerCoefficients k).hom := by
  rw [Iso.inv_comp_eq, layerHomologyIsoSublevel_hom, layerHomologyIsoSublevel_hom, IndexWindowData.sublevelTripleConnectingHom, ← pairConnectingHom_comp_toRelativeSingularHomology]
  show relativeCellularDifferential (C := ModuleCat.{0} ℤ) (R := DescendingDiscData.integerCoefficients) (X := TopCat.of C.total) (G := D.sublevelFiltration) (hmono := D.sublevelFiltration_subset_succ) k ≫ _ = _
  rw [tripleCellularDifferential_eq_cellularDifferential, cellularDifferential]
  dsimp only [CellularFiltration.filtrationPairConnectingHom, CellularFiltration.toLayerHomology]
  rw [IndexWindowData.middleLowerRelativeHomologyIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom]
  simp only [Category.assoc]
  rw [toRelativeSingularHomology_naturality (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (CellularFiltration.levelInclusion (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ k) _
    (D.filtrationSubspaceHom k (by omega)) (D.filtrationSpaceHom k (by omega)) (D.levelInclusion_comp_filtrationSpaceHom k (by omega)) k]
  rw [← pairConnectingHom_naturality_assoc (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (CellularFiltration.levelInclusion (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ (k + 1)) _
    (D.filtrationSubspaceHom (k + 1) (by omega)) (D.filtrationSpaceHom (k + 1) (by omega)) (D.levelInclusion_comp_filtrationSpaceHom (k + 1) (by omega)),
    toRelativeSingularHomology_naturality (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients]
  congr 1
  rw [← Category.assoc]
  congr 1
  have hmaps : D.filtrationSubspaceHom (k + 1) (by omega) ≫ (TopCat.isoOfHomeo ((D.indexWindowData k (by omega)).middleSublevelHomeomorph (D.indexWindowUpperLevel k (by omega)))).hom =
      D.filtrationSpaceHom k (by omega) := by
    apply TopCat.ext; intro x; rfl
  have hcomp : ∀ {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z),
      inclusionHomologyMap (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (f ≫ g) k = inclusionHomologyMap (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients f k ≫ inclusionHomologyMap (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients g k :=
    fun f g => by simp only [inclusionHomologyMap, singularChainsMap, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rw [← hmaps, hcomp]
  · exact CellularFiltration.levelInclusion_injective (X := TopCat.of C.total) D.sublevelFiltration D.sublevelFiltration_subset_succ (k + 1)
  · exact subspaceInclusion_injective _ _
  · have _hb := @ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleDecompositionData.rawCellBasis.eq_1
    clear _hb
    rfl

end

end HandleDecompositionData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
