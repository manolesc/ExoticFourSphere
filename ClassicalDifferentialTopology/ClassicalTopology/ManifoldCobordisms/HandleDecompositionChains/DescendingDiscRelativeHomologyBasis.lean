import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CriticalLayerBasis
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {lam0 : ℕ} (D : T.DescendingDiscData lam0)

namespace NondegenerateHeightFunction.DescendingDiscData

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

def topLayerHomeomorph : ↥(D.refinedFiltration L wd (topLayer (T := T) (lam0 := lam0))) ≃ₜ ↥(T.toFun ⁻¹' Iic D.topLevel) where
  toFun x := x.1
  invFun x := ⟨x, show T.toFun x.1 ≤ D.refinedLevel L wd _ by rw [D.refinedLevel_eq_topLevel_of_le L wd le_rfl]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

def bottomLayerHomeomorph : ↥(D.refinedFiltration L wd 0) ≃ₜ ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value) : Set ↥(T.toFun ⁻¹' Iic D.topLevel)) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def relativeHomologyTopLayerIso (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) (k : ℕ) :
    levelRelHomology Cat R (X := D.topSublevel) (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) (topLayer (T := T) (lam0 := lam0)) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.topLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) k :=
  relativeSingularHomologyIsoOfIsIsoPair Cat R (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration.bottomInclusion (X := D.topSublevel) (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) (topLayer (T := T) (lam0 := lam0)))
    (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.topLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value)))
    (TopCat.isoOfHomeo (D.bottomLayerHomeomorph L wd)).hom (TopCat.isoOfHomeo (D.topLayerHomeomorph L wd)).hom (by rfl)
    (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration.bottomInclusion_injective _ _ _) (subspaceInclusion_injective _ _) k

def descendingDiscHomologyMap (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) (p : T.CriticalPointOfIndex lam0) (k : ℕ) :
    relativeSingularHomologyDisk Cat R lam0 k ⟶ relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.topLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) k :=
  relativeSingularHomologyMapOfMapsTo Cat R ((wd p).discInSublevel D.topLevel (wd p).add_width_le_topLevel) ((wd p).discInSublevel_mapsTo D.topLevel (wd p).add_width_le_topLevel le_rfl) k

theorem comp_relativeHomologyTopLayerIso_eq_descendingDiscHomologyMap (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {m : ℕ} (hm : T.IsCriticalLayer lam0 m)
    (hmN : m + 1 ≤ (topLayer (T := T) (lam0 := lam0))) (k : ℕ) :
    CategoryStruct.comp (D.criticalLayerDiscHomologyMap L wd Cat R hm (Nat.zero_le (m + 1)) k)
      (CategoryStruct.comp (homologyMapOfLE Cat R (X := D.topSublevel) (G := D.refinedFiltration L wd) (hmono := D.refinedFiltration_subset_succ L wd) hmN k) (D.relativeHomologyTopLayerIso L wd Cat R k).hom) =
      D.descendingDiscHomologyMap L wd Cat R (T.criticalLayerPoint lam0 hm) k := by
  rw [relativeHomologyTopLayerIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, descendingDiscHomologyMap, relativeSingularHomologyMapOfMapsTo, homologyMapOfLE, tripleHomologyInclusion, criticalLayerDiscHomologyMap,
    relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr Cat R _ _ (by apply TopCat.ext; intro u; rfl) (by apply TopCat.ext; intro u; rfl) _ _ k
  all_goals rfl

theorem relativeHomologyTopLayerIso_discClass (p : T.CriticalPointOfIndex lam0) :
    (D.relativeHomologyTopLayerIso L wd (ModuleCat.{0} ℤ) integerCoefficients lam0).hom (D.discClass L wd p) = (D.descendingDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients p lam0) diskRelativeGenerator := by
  rw [discClass, ← ModuleCat.comp_apply, criticalLayerDiscClass, ← ModuleCat.comp_apply, D.comp_relativeHomologyTopLayerIso_eq_descendingDiscHomologyMap L wd, T.criticalLayerPoint_two_mul_add_one lam0, Equiv.apply_symm_apply]

theorem exists_basis_relativeHomology_sublevel :
    ∃ B : Module.Basis (T.CriticalPointOfIndex lam0) ℤ ↑(relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.topLevel))
        (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) lam0),
      ∀ p, B p = (D.descendingDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients p lam0) diskRelativeGenerator := by
  obtain ⟨B, hB⟩ := D.exists_basis_levelRelHomology L wd
  refine ⟨B.map (D.relativeHomologyTopLayerIso L wd (ModuleCat.{0} ℤ) integerCoefficients lam0).toLinearEquiv, fun p => ?_⟩
  rw [Module.Basis.map_apply, hB]
  exact D.relativeHomologyTopLayerIso_discClass L wd p

end NondegenerateHeightFunction.DescendingDiscData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
