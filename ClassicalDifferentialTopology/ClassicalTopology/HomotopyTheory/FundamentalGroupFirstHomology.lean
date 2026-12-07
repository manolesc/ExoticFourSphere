import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.IntegerChainMaps
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

abbrev integerCoefficients : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

def freeObjectIsoFinsupp (S : Type) : (freeObject integerCoefficients S : ModuleCat.{0} ℤ) ≅ ModuleCat.of ℤ (S →₀ ℤ) := by
  classical
  exact ModuleCat.coprodIsoDirectSum _ ≪≫ (finsuppLEquivDirectSum ℤ ℤ S).symm.toModuleIso

@[reassoc]
lemma sigmaInclusion_comp_freeObjectIsoFinsupp_hom (S : Type) (s : S) :
    Sigma.ι (fun _ : S => integerCoefficients) s ≫ (freeObjectIsoFinsupp S).hom = ModuleCat.ofHom (Finsupp.lsingle s) := by
  classical
  rw [freeObjectIsoFinsupp, Iso.trans_hom, ← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  ext : 2
  simp [finsuppLEquivDirectSum_symm_lof]

lemma linearCombinationHom_freeObjectIsoFinsupp_hom (S : Type) (c : S →₀ ℤ) :
    linearCombinationHom integerCoefficients S c ≫ (freeObjectIsoFinsupp S).hom = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, zero_comp]
    ext : 1
    simp
  | add a b ha hb =>
    rw [map_add, Preadditive.add_comp, ha, hb]
    ext : 1
    simp only [ModuleCat.hom_add, ModuleCat.hom_ofHom]
    apply LinearMap.ext_ring
    simp
  | single s k =>
    rw [linearCombinationHom_single, Preadditive.zsmul_comp, sigmaInclusion_comp_freeObjectIsoFinsupp_hom]
    ext : 1
    apply LinearMap.ext_ring
    simp

lemma freeObjectMap_freeObjectIsoFinsupp_hom {S T : Type} (φ : (S →₀ ℤ) →ₗ[ℤ] (T →₀ ℤ)) :
    freeObjectMap integerCoefficients φ ≫ (freeObjectIsoFinsupp T).hom = (freeObjectIsoFinsupp S).hom ≫ ModuleCat.ofHom φ := by
  apply Sigma.hom_ext
  intro s
  rw [sigmaInclusion_freeObjectMap_assoc, linearCombinationHom_freeObjectIsoFinsupp_hom, sigmaInclusion_comp_freeObjectIsoFinsupp_hom_assoc]
  ext : 1
  apply LinearMap.ext_ring
  simp

variable (X : Type) [TopologicalSpace X]

abbrev topCatObj : TopCat.{0} := TopCat.of X

abbrev integralSingularChains : ChainComplex (ModuleCat.{0} ℤ) ℕ := singularChains (ModuleCat.{0} ℤ) integerCoefficients (topCatObj X)

def finsuppChainComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (Chain (topCatObj X) n)) (fun n => ModuleCat.ofHom (boundary (topCatObj X) n))
    (fun n => by ext : 1; exact boundary_comp_boundary n)

@[simp] lemma finsuppChainComplex_d (n : ℕ) : (finsuppChainComplex X).d (n + 1) n = ModuleCat.ofHom (boundary (topCatObj X) n) := by
  simp [finsuppChainComplex]

def integralSingularChainsIsoFinsupp : integralSingularChains X ≅ finsuppChainComplex X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => freeObjectIsoFinsupp (Simplex (topCatObj X) n)) (by
    intro i j hij
    obtain rfl : j + 1 = i := by simpa [ComplexShape.down_Rel] using hij
    rw [finsuppChainComplex_d, singularChains_d_eq_singularChainsObjMapOfLinearMap]
    exact (freeObjectMap_freeObjectIsoFinsupp_hom (boundary (topCatObj X) j)).symm)

abbrev firstHomology : Type := ↥(singularHomology (ModuleCat.{0} ℤ) integerCoefficients (topCatObj X) 1)

abbrev shortComplexDegreeOne : ShortComplex (ModuleCat.{0} ℤ) := (finsuppChainComplex X).sc' 2 1 0

lemma shortComplexDegreeOne_g_hom : (shortComplexDegreeOne X).g.hom = boundary (topCatObj X) 0 := by
  change ((finsuppChainComplex X).d 1 0).hom = _
  rw [finsuppChainComplex_d]; rfl

lemma shortComplexDegreeOne_f_hom : (shortComplexDegreeOne X).f.hom = boundary (topCatObj X) 1 := by
  change ((finsuppChainComplex X).d 2 1).hom = _
  rw [finsuppChainComplex_d]; rfl

def firstHomologyIsoLeftHomology : singularHomology (ModuleCat.{0} ℤ) integerCoefficients (topCatObj X) 1 ≅ (shortComplexDegreeOne X).moduleCatLeftHomologyData.H :=
  (HomologicalComplex.homologyFunctor _ _ 1).mapIso (integralSingularChainsIsoFinsupp X) ≪≫
    (finsuppChainComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ (shortComplexDegreeOne X).moduleCatHomologyIso

def oneCyclesEquivKer : LinearMap.ker (boundary (topCatObj X) 0) ≃ₗ[ℤ] LinearMap.ker (shortComplexDegreeOne X).g.hom where
  toFun z := ⟨z.1, by erw [LinearMap.mem_ker, LinearMap.congr_fun (shortComplexDegreeOne_g_hom X) z.1]; exact z.2⟩
  invFun z := ⟨z.1, by
    have h := LinearMap.congr_fun (shortComplexDegreeOne_g_hom X) z.1
    erw [LinearMap.mem_ker]
    exact h.symm.trans (LinearMap.mem_ker.mp z.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def cycleHomologyClassLinearMap : LinearMap.ker (boundary (topCatObj X) 0) →ₗ[ℤ] firstHomology X :=
  (firstHomologyIsoLeftHomology X).inv.hom ∘ₗ (LinearMap.range (shortComplexDegreeOne X).moduleCatToCycles).mkQ ∘ₗ (oneCyclesEquivKer X).toLinearMap

lemma firstHomologyIsoLeftHomology_inv_bijective : Function.Bijective (firstHomologyIsoLeftHomology X).inv.hom :=
  (firstHomologyIsoLeftHomology X).symm.toLinearEquiv.bijective

theorem cycleHomologyClass_surjective : Function.Surjective (cycleHomologyClassLinearMap X) :=
  (firstHomologyIsoLeftHomology_inv_bijective X).2.comp
    ((Submodule.mkQ_surjective _).comp (oneCyclesEquivKer X).surjective)

theorem cycleHomologyClass_eq_zero_iff (z : LinearMap.ker (boundary (topCatObj X) 0)) :
    cycleHomologyClassLinearMap X z = 0 ↔ (z : Chain (topCatObj X) 1) ∈ LinearMap.range (boundary (topCatObj X) 1) := by
  have h1 : cycleHomologyClassLinearMap X z = 0 ↔
      (LinearMap.range (shortComplexDegreeOne X).moduleCatToCycles).mkQ (oneCyclesEquivKer X z) = 0 := by
    change (firstHomologyIsoLeftHomology X).inv.hom _ = 0 ↔ _
    rw [← map_zero (firstHomologyIsoLeftHomology X).inv.hom, (firstHomologyIsoLeftHomology_inv_bijective X).1.eq_iff]
    exact Iff.rfl
  rw [h1, ← LinearMap.mem_ker, Submodule.ker_mkQ, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have := congrArg Subtype.val hw
    rw [← shortComplexDegreeOne_f_hom]
    exact this
  · rintro ⟨w, hw⟩
    refine ⟨w, Subtype.ext ?_⟩
    change (shortComplexDegreeOne X).f.hom w = z.1
    rw [shortComplexDegreeOne_f_hom]
    exact hw

end

section

variable {X : Type} [TopologicalSpace X]

abbrev stdSimplexOneHomeomorphUnitInterval : stdSimplex ℝ (Fin 2) ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval

lemma stdSimplexOneHomeomorphUnitInterval_apply_coe (p : stdSimplex ℝ (Fin 2)) : ((stdSimplexOneHomeomorphUnitInterval p : unitInterval) : ℝ) = p 1 := rfl
@[simp] lemma stdSimplexOneHomeomorphUnitInterval_symm_apply_zero (t : unitInterval) : (stdSimplexOneHomeomorphUnitInterval.symm t : stdSimplex ℝ (Fin 2)) 0 = 1 - (t : ℝ) := rfl
@[simp] lemma stdSimplexOneHomeomorphUnitInterval_symm_apply_one (t : unitInterval) : (stdSimplexOneHomeomorphUnitInterval.symm t : stdSimplex ℝ (Fin 2)) 1 = (t : ℝ) := rfl

lemma stdSimplexOneHomeomorphUnitInterval_vertex_zero : stdSimplexOneHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 := stdSimplexHomeomorphUnitInterval_zero
lemma stdSimplexOneHomeomorphUnitInterval_vertex_one : stdSimplexOneHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 := stdSimplexHomeomorphUnitInterval_one
lemma stdSimplexOneHomeomorphUnitInterval_symm_zero : stdSimplexOneHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 := by
  rw [Homeomorph.symm_apply_eq]; exact stdSimplexOneHomeomorphUnitInterval_vertex_zero.symm
lemma stdSimplexOneHomeomorphUnitInterval_symm_one : stdSimplexOneHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 := by
  rw [Homeomorph.symm_apply_eq]; exact stdSimplexOneHomeomorphUnitInterval_vertex_one.symm

@[simp] lemma toContinuousMap_pathSimplex_apply {x y : X} (γ : Path x y) (p : stdSimplex ℝ (Fin 2)) :
    Simplex.toContinuousMap (pathSimplex (X := topCatObj X) γ) p = γ (stdSimplexOneHomeomorphUnitInterval p) := by
  rw [pathSimplex, Simplex.toContinuousMap_ofContinuousMap]; rfl

lemma toContinuousMap_face_two (τ : Simplex (topCatObj X) 2) (i : Fin 3) (p : stdSimplex ℝ (Fin 2)) :
    Simplex.toContinuousMap ((TopCat.toSSet.obj (topCatObj X)).δ i τ) p =
      τ.toContinuousMap (stdSimplex.map (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌) p) := rfl

def stdSimplexTwoEdgePoint (i : Fin 3) (t : unitInterval) : stdSimplex ℝ (Fin 3) :=
  stdSimplex.map (SimplexCategory.δ i : ⦋1⦌ ⟶ ⦋2⦌) (stdSimplexOneHomeomorphUnitInterval.symm t)

@[simp] lemma stdSimplexTwoEdgePoint_zero_apply_zero (t : unitInterval) : stdSimplexTwoEdgePoint 0 t 0 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 0 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_zero_apply_one (t : unitInterval) : stdSimplexTwoEdgePoint 0 t 1 = 1 - (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_zero_apply_two (t : unitInterval) : stdSimplexTwoEdgePoint 0 t 2 = (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 2 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_one_apply_zero (t : unitInterval) : stdSimplexTwoEdgePoint 1 t 0 = 1 - (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 0 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_one_apply_one (t : unitInterval) : stdSimplexTwoEdgePoint 1 t 1 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_one_apply_two (t : unitInterval) : stdSimplexTwoEdgePoint 1 t 2 = (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 2 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_two_apply_zero (t : unitInterval) : stdSimplexTwoEdgePoint 2 t 0 = 1 - (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 0 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_two_apply_one (t : unitInterval) : stdSimplexTwoEdgePoint 2 t 1 = (t : ℝ) := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]
@[simp] lemma stdSimplexTwoEdgePoint_two_apply_two (t : unitInterval) : stdSimplexTwoEdgePoint 2 t 2 = 0 := by
  change FunOnFinite.linearMap ℝ ℝ _ (stdSimplexOneHomeomorphUnitInterval.symm t) 2 = _
  rw [FunOnFinite.linearMap_apply_apply]
  simp (decide := true) [Finset.sum_filter, Fin.sum_univ_two]

lemma Simplex.ext_one {ρ ρ' : Simplex (topCatObj X) 1}
    (h : ∀ t : unitInterval, ρ.toContinuousMap (stdSimplexOneHomeomorphUnitInterval.symm t) = ρ'.toContinuousMap (stdSimplexOneHomeomorphUnitInterval.symm t)) : ρ = ρ' := by
  apply SingularSimplex.Simplex.ext; ext p
  simpa using h (stdSimplexOneHomeomorphUnitInterval p)

lemma face_eq_pathSimplex_of_forall_edge {τ : Simplex (topCatObj X) 2} {i : Fin 3} {x y : X} {γ : Path x y}
    (h : ∀ t : unitInterval, τ.toContinuousMap (stdSimplexTwoEdgePoint i t) = γ t) :
    (TopCat.toSSet.obj (topCatObj X)).δ i τ = pathSimplex γ := by
  apply Simplex.ext_one
  intro t
  rw [toContinuousMap_face_two, ← stdSimplexTwoEdgePoint, h, toContinuousMap_pathSimplex_apply, Homeomorph.apply_symm_apply]

lemma stdSimplex_coord_nonneg (q : stdSimplex ℝ (Fin 3)) (i : Fin 3) : 0 ≤ q i := stdSimplex.zero_le q i

lemma stdSimplex_sum_three_coords_eq_one (q : stdSimplex ℝ (Fin 3)) : q 0 + q 1 + q 2 = 1 := by
  have h := stdSimplex.sum_eq_one q
  rwa [Fin.sum_univ_three] at h

lemma coord_one_add_coord_two_mem_unitInterval (q : stdSimplex ℝ (Fin 3)) : q 1 + q 2 ∈ unitInterval :=
  ⟨add_nonneg (stdSimplex_coord_nonneg q 1) (stdSimplex_coord_nonneg q 2), by
    have := stdSimplex_sum_three_coords_eq_one q; have := stdSimplex_coord_nonneg q 0; linarith⟩

lemma coord_two_mem_unitInterval (q : stdSimplex ℝ (Fin 3)) : q 2 ∈ unitInterval :=
  ⟨stdSimplex_coord_nonneg q 2, by
    have := stdSimplex_sum_three_coords_eq_one q; have := stdSimplex_coord_nonneg q 0; have := stdSimplex_coord_nonneg q 1; linarith⟩

lemma half_coord_one_add_coord_two_mem_unitInterval (q : stdSimplex ℝ (Fin 3)) : q 1 / 2 + q 2 ∈ unitInterval :=
  ⟨by have := stdSimplex_coord_nonneg q 1; have := stdSimplex_coord_nonneg q 2; positivity, by
    have := stdSimplex_sum_three_coords_eq_one q; have := stdSimplex_coord_nonneg q 0; have := stdSimplex_coord_nonneg q 1; linarith⟩

lemma continuous_stdSimplex_coord (i : Fin 3) : Continuous fun q : stdSimplex ℝ (Fin 3) => q i :=
  (continuous_apply i).comp continuous_subtype_val

@[simp] lemma mk_stdSimplexTwoEdgePoint_zero_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 0 t 2, h⟩ : unitInterval) = t := Subtype.ext (by simp)
@[simp] lemma mk_stdSimplexTwoEdgePoint_zero_one_add_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 0 t 1 + stdSimplexTwoEdgePoint 0 t 2, h⟩ : unitInterval) = 1 :=
  Subtype.ext (by simp)
@[simp] lemma mk_stdSimplexTwoEdgePoint_one_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 1 t 2, h⟩ : unitInterval) = t := Subtype.ext (by simp)
@[simp] lemma mk_stdSimplexTwoEdgePoint_one_one_add_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 1 t 1 + stdSimplexTwoEdgePoint 1 t 2, h⟩ : unitInterval) = t :=
  Subtype.ext (by simp)
@[simp] lemma mk_stdSimplexTwoEdgePoint_two_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 2 t 2, h⟩ : unitInterval) = 0 := Subtype.ext (by simp)
@[simp] lemma stdSimplexTwoEdgePoint_two_one_add_two (t : unitInterval) (h) : (⟨stdSimplexTwoEdgePoint 2 t 1 + stdSimplexTwoEdgePoint 2 t 2, h⟩ : unitInterval) = t :=
  Subtype.ext (by simp)

lemma trans_apply_of_coe_eq_half {a b c : X} (γ : Path a b) (γ' : Path b c) (t s : unitInterval)
    (hs : (s : ℝ) = t / 2) : (γ.trans γ') s = γ t := by
  rw [Path.trans_apply]
  have hle : (s : ℝ) ≤ 1 / 2 := by rw [hs]; have := t.2.2; linarith
  rw [dif_pos hle]
  congr 1
  exact Subtype.ext (show 2 * (s : ℝ) = t by rw [hs]; ring)

lemma trans_apply_of_coe_eq_one_add_half {a b c : X} (γ : Path a b) (γ' : Path b c) (t s : unitInterval)
    (hs : (s : ℝ) = (1 + t) / 2) : (γ.trans γ') s = γ' t := by
  rw [Path.trans_apply]
  by_cases h0 : (t : ℝ) = 0
  · have hle : (s : ℝ) ≤ 1 / 2 := by rw [hs, h0]; norm_num
    rw [dif_pos hle]
    have h1 : (⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1]⟩ : unitInterval) = 1 :=
      Subtype.ext (show 2 * (s : ℝ) = 1 by rw [hs, h0]; ring)
    have h2 : t = 0 := Subtype.ext h0
    rw [h1, h2, γ.target, γ'.source]
  · have hlt : ¬ (s : ℝ) ≤ 1 / 2 := by
      intro h; apply h0; have := t.2.1; linarith
    rw [dif_neg hlt]
    congr 1
    exact Subtype.ext (show 2 * (s : ℝ) - 1 = t by rw [hs]; ring)

def constTwoSimplex (x : X) : Simplex (topCatObj X) 2 := Simplex.ofContinuousMap (ContinuousMap.const _ x)

lemma face_constTwoSimplex (x : X) (i : Fin 3) :
    (TopCat.toSSet.obj (topCatObj X)).δ i (constTwoSimplex x) = pathSimplex (Path.refl x) :=
  face_eq_pathSimplex_of_forall_edge fun t => by simp [constTwoSimplex]

def transTwoSimplex {a b c : X} (γ : Path a b) (γ' : Path b c) : Simplex (topCatObj X) 2 :=
  Simplex.ofContinuousMap ⟨fun q => (γ.trans γ') ⟨q 1 / 2 + q 2, half_coord_one_add_coord_two_mem_unitInterval q⟩,
    (γ.trans γ').continuous.comp (Continuous.subtype_mk
      (((continuous_stdSimplex_coord 1).div_const 2).add (continuous_stdSimplex_coord 2)) _)⟩

@[simp] lemma toContinuousMap_transTwoSimplex {a b c : X} (γ : Path a b) (γ' : Path b c) (q : stdSimplex ℝ (Fin 3)) :
    (transTwoSimplex γ γ').toContinuousMap q = (γ.trans γ') ⟨q 1 / 2 + q 2, half_coord_one_add_coord_two_mem_unitInterval q⟩ := by
  rw [transTwoSimplex, Simplex.toContinuousMap_ofContinuousMap]; rfl

lemma face_two_transTwoSimplex {a b c : X} (γ : Path a b) (γ' : Path b c) :
    (TopCat.toSSet.obj (topCatObj X)).δ 2 (transTwoSimplex γ γ') = pathSimplex γ :=
  face_eq_pathSimplex_of_forall_edge fun t => by
    rw [toContinuousMap_transTwoSimplex]
    exact trans_apply_of_coe_eq_half γ γ' t _ (by simp)

lemma face_zero_transTwoSimplex {a b c : X} (γ : Path a b) (γ' : Path b c) :
    (TopCat.toSSet.obj (topCatObj X)).δ 0 (transTwoSimplex γ γ') = pathSimplex γ' :=
  face_eq_pathSimplex_of_forall_edge fun t => by
    rw [toContinuousMap_transTwoSimplex]
    exact trans_apply_of_coe_eq_one_add_half γ γ' t _ (by simp; ring)

lemma face_one_transTwoSimplex {a b c : X} (γ : Path a b) (γ' : Path b c) :
    (TopCat.toSSet.obj (topCatObj X)).δ 1 (transTwoSimplex γ γ') = pathSimplex (γ.trans γ') :=
  face_eq_pathSimplex_of_forall_edge fun t => by
    rw [toContinuousMap_transTwoSimplex]
    congr 1
    exact Subtype.ext (show stdSimplexTwoEdgePoint 1 t 1 / 2 + stdSimplexTwoEdgePoint 1 t 2 = (t : ℝ) by simp)

def homotopyDiagonalPath {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') : Path a b where
  toFun t := F (t, t)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_id)
  source' := by simp
  target' := by simp

@[simp] lemma homotopyDiagonalPath_apply {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') (t : unitInterval) :
    homotopyDiagonalPath F t = F (t, t) := rfl

def homotopyPrismSimplexSource {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') : Simplex (topCatObj X) 2 :=
  Simplex.ofContinuousMap ⟨fun q => F (⟨q 2, coord_two_mem_unitInterval q⟩, ⟨q 1 + q 2, coord_one_add_coord_two_mem_unitInterval q⟩),
    F.continuous.comp ((Continuous.subtype_mk (continuous_stdSimplex_coord 2) _).prodMk
      (Continuous.subtype_mk ((continuous_stdSimplex_coord 1).add (continuous_stdSimplex_coord 2)) _))⟩

@[simp] lemma toContinuousMap_homotopyPrismSimplexSource {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') (q : stdSimplex ℝ (Fin 3)) :
    (homotopyPrismSimplexSource F).toContinuousMap q = F (⟨q 2, coord_two_mem_unitInterval q⟩, ⟨q 1 + q 2, coord_one_add_coord_two_mem_unitInterval q⟩) := by
  rw [homotopyPrismSimplexSource, Simplex.toContinuousMap_ofContinuousMap]; rfl

def homotopyPrismSimplexTarget {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') : Simplex (topCatObj X) 2 :=
  Simplex.ofContinuousMap ⟨fun q => F (⟨q 1 + q 2, coord_one_add_coord_two_mem_unitInterval q⟩, ⟨q 2, coord_two_mem_unitInterval q⟩),
    F.continuous.comp ((Continuous.subtype_mk ((continuous_stdSimplex_coord 1).add (continuous_stdSimplex_coord 2)) _).prodMk
      (Continuous.subtype_mk (continuous_stdSimplex_coord 2) _))⟩

@[simp] lemma toContinuousMap_homotopyPrismSimplexTarget {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ') (q : stdSimplex ℝ (Fin 3)) :
    (homotopyPrismSimplexTarget F).toContinuousMap q = F (⟨q 1 + q 2, coord_one_add_coord_two_mem_unitInterval q⟩, ⟨q 2, coord_two_mem_unitInterval q⟩) := by
  rw [homotopyPrismSimplexTarget, Simplex.toContinuousMap_ofContinuousMap]; rfl

variable {a b : X} {γ γ' : Path a b} (F : Path.Homotopy γ γ')

lemma face_two_homotopyPrismSimplexSource : (TopCat.toSSet.obj (topCatObj X)).δ 2 (homotopyPrismSimplexSource F) = pathSimplex γ :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexSource, mk_stdSimplexTwoEdgePoint_two_two, stdSimplexTwoEdgePoint_two_one_add_two, F.apply_zero]; rfl

lemma face_zero_homotopyPrismSimplexSource : (TopCat.toSSet.obj (topCatObj X)).δ 0 (homotopyPrismSimplexSource F) = pathSimplex (Path.refl b) :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexSource, mk_stdSimplexTwoEdgePoint_zero_two, mk_stdSimplexTwoEdgePoint_zero_one_add_two]; simp

lemma face_one_homotopyPrismSimplexSource : (TopCat.toSSet.obj (topCatObj X)).δ 1 (homotopyPrismSimplexSource F) = pathSimplex (homotopyDiagonalPath F) :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexSource, mk_stdSimplexTwoEdgePoint_one_two, mk_stdSimplexTwoEdgePoint_one_one_add_two, homotopyDiagonalPath_apply]

lemma face_two_homotopyPrismSimplexTarget : (TopCat.toSSet.obj (topCatObj X)).δ 2 (homotopyPrismSimplexTarget F) = pathSimplex (Path.refl a) :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexTarget, mk_stdSimplexTwoEdgePoint_two_two, stdSimplexTwoEdgePoint_two_one_add_two]; simp

lemma face_zero_homotopyPrismSimplexTarget : (TopCat.toSSet.obj (topCatObj X)).δ 0 (homotopyPrismSimplexTarget F) = pathSimplex γ' :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexTarget, mk_stdSimplexTwoEdgePoint_zero_two, mk_stdSimplexTwoEdgePoint_zero_one_add_two, F.apply_one]; rfl

lemma face_one_homotopyPrismSimplexTarget : (TopCat.toSSet.obj (topCatObj X)).δ 1 (homotopyPrismSimplexTarget F) = pathSimplex (homotopyDiagonalPath F) :=
  face_eq_pathSimplex_of_forall_edge fun t => by rw [toContinuousMap_homotopyPrismSimplexTarget, mk_stdSimplexTwoEdgePoint_one_two, mk_stdSimplexTwoEdgePoint_one_one_add_two, homotopyDiagonalPath_apply]

end

section

variable (X : Type) [TopologicalSpace X]

abbrev oneBoundaries : Submodule ℤ (Chain (topCatObj X) 1) := LinearMap.range (boundary (topCatObj X) 1)

abbrev oneChainsModBoundaries : Type := Chain (topCatObj X) 1 ⧸ oneBoundaries X

abbrev oneChainsModBoundariesMkQ : Chain (topCatObj X) 1 →ₗ[ℤ] oneChainsModBoundaries X := (oneBoundaries X).mkQ

variable {X}

lemma oneChainsModBoundariesMkQ_eq_iff {c c' : Chain (topCatObj X) 1} : oneChainsModBoundariesMkQ X c = oneChainsModBoundariesMkQ X c' ↔ c - c' ∈ oneBoundaries X :=
  Submodule.Quotient.eq _

lemma oneChainsModBoundariesMkQ_boundary (e : Chain (topCatObj X) 2) : oneChainsModBoundariesMkQ X (boundary (topCatObj X) 1 e) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ e)

lemma boundary_one_single (τ : Simplex (topCatObj X) 2) :
    boundary (topCatObj X) 1 (single τ) = single ((TopCat.toSSet.obj (topCatObj X)).δ 0 τ) - single ((TopCat.toSSet.obj (topCatObj X)).δ 1 τ) +
      single ((TopCat.toSSet.obj (topCatObj X)).δ 2 τ) := by
  rw [single, boundary_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_one_sq]
  abel

lemma boundary_zero_single (ρ : Simplex (topCatObj X) 1) :
    boundary (topCatObj X) 0 (single ρ) = single ((TopCat.toSSet.obj (topCatObj X)).δ 0 ρ) - single ((TopCat.toSSet.obj (topCatObj X)).δ 1 ρ) := by
  rw [single, boundary_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  abel

lemma oneChainsModBoundariesMkQ_single_face_one (τ : Simplex (topCatObj X) 2) :
    oneChainsModBoundariesMkQ X (single ((TopCat.toSSet.obj (topCatObj X)).δ 1 τ)) =
      oneChainsModBoundariesMkQ X (single ((TopCat.toSSet.obj (topCatObj X)).δ 2 τ)) + oneChainsModBoundariesMkQ X (single ((TopCat.toSSet.obj (topCatObj X)).δ 0 τ)) := by
  have h := oneChainsModBoundariesMkQ_boundary (X := X) (single τ)
  rw [boundary_one_single, map_add, map_sub, sub_add_eq_add_sub, sub_eq_zero] at h
  rw [← h, add_comm]

lemma oneChainsModBoundariesMkQ_pathSimplex_refl (x : X) : oneChainsModBoundariesMkQ X (single (pathSimplex (Path.refl x))) = 0 := by
  have h := oneChainsModBoundariesMkQ_single_face_one (X := X) (constTwoSimplex x)
  simp only [face_constTwoSimplex] at h
  simpa using h

lemma oneChainsModBoundariesMkQ_pathSimplex_trans {a b c : X} (γ : Path a b) (γ' : Path b c) :
    oneChainsModBoundariesMkQ X (single (pathSimplex (γ.trans γ'))) = oneChainsModBoundariesMkQ X (single (pathSimplex γ)) + oneChainsModBoundariesMkQ X (single (pathSimplex γ')) := by
  have h := oneChainsModBoundariesMkQ_single_face_one (X := X) (transTwoSimplex γ γ')
  rwa [face_one_transTwoSimplex, face_two_transTwoSimplex, face_zero_transTwoSimplex] at h

lemma oneChainsModBoundariesMkQ_pathSimplex_eq_of_homotopic {a b : X} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    oneChainsModBoundariesMkQ X (single (pathSimplex γ)) = oneChainsModBoundariesMkQ X (single (pathSimplex γ')) := by
  obtain ⟨F⟩ := h
  have h₁ := oneChainsModBoundariesMkQ_single_face_one (X := X) (homotopyPrismSimplexSource F)
  have h₂ := oneChainsModBoundariesMkQ_single_face_one (X := X) (homotopyPrismSimplexTarget F)
  rw [face_one_homotopyPrismSimplexSource, face_two_homotopyPrismSimplexSource, face_zero_homotopyPrismSimplexSource, oneChainsModBoundariesMkQ_pathSimplex_refl, add_zero] at h₁
  rw [face_one_homotopyPrismSimplexTarget, face_two_homotopyPrismSimplexTarget, face_zero_homotopyPrismSimplexTarget, oneChainsModBoundariesMkQ_pathSimplex_refl, zero_add] at h₂
  rw [← h₁, ← h₂]

lemma oneChainsModBoundariesMkQ_pathSimplex_symm {a b : X} (γ : Path a b) :
    oneChainsModBoundariesMkQ X (single (pathSimplex γ.symm)) = -oneChainsModBoundariesMkQ X (single (pathSimplex γ)) := by
  have h₁ := oneChainsModBoundariesMkQ_pathSimplex_trans (X := X) γ γ.symm
  have h₂ : oneChainsModBoundariesMkQ X (single (pathSimplex (γ.trans γ.symm))) = 0 := by
    rw [oneChainsModBoundariesMkQ_pathSimplex_eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, oneChainsModBoundariesMkQ_pathSimplex_refl]
  rw [h₂] at h₁
  exact eq_neg_of_add_eq_zero_right h₁.symm

lemma single_pathSimplex_mem_ker_boundary {x : X} (γ : Path x x) :
    single (pathSimplex (X := topCatObj X) γ) ∈ LinearMap.ker (boundary (topCatObj X) 0) := by
  rw [LinearMap.mem_ker, boundary_zero_single, face_zero_pathSimplex, face_one_pathSimplex, sub_self]

variable (X)

lemma cycleHomologyClass_eq_of_mkQ_eq {z z' : LinearMap.ker (boundary (topCatObj X) 0)} (h : oneChainsModBoundariesMkQ X z.1 = oneChainsModBoundariesMkQ X z'.1) :
    cycleHomologyClassLinearMap X z = cycleHomologyClassLinearMap X z' := by
  rw [← sub_eq_zero, ← map_sub, cycleHomologyClass_eq_zero_iff]
  exact oneChainsModBoundariesMkQ_eq_iff.mp h

lemma cycleHomologyClass_eq_zero_of_mkQ_eq_zero {z : LinearMap.ker (boundary (topCatObj X) 0)} (h : oneChainsModBoundariesMkQ X z.1 = 0) :
    cycleHomologyClassLinearMap X z = 0 := by
  rw [← map_zero (cycleHomologyClassLinearMap X)]
  exact cycleHomologyClass_eq_of_mkQ_eq X (by rw [h]; simp)

def pathLoopHomologyClass {x : X} (γ : Path x x) : firstHomology X :=
  cycleHomologyClassLinearMap X ⟨single (pathSimplex γ), single_pathSimplex_mem_ker_boundary γ⟩

lemma loopHomologyClass_refl (x : X) : pathLoopHomologyClass X (Path.refl x) = 0 :=
  cycleHomologyClass_eq_zero_of_mkQ_eq_zero X (oneChainsModBoundariesMkQ_pathSimplex_refl x)

lemma loopHomologyClass_trans {x : X} (γ γ' : Path x x) :
    pathLoopHomologyClass X (γ.trans γ') = pathLoopHomologyClass X γ + pathLoopHomologyClass X γ' := by
  rw [pathLoopHomologyClass, pathLoopHomologyClass, pathLoopHomologyClass, ← map_add]
  apply cycleHomologyClass_eq_of_mkQ_eq
  simp only [Submodule.coe_add, map_add]
  exact oneChainsModBoundariesMkQ_pathSimplex_trans γ γ'

lemma loopHomologyClass_eq_of_homotopic {x : X} {γ γ' : Path x x} (h : γ.Homotopic γ') :
    pathLoopHomologyClass X γ = pathLoopHomologyClass X γ' :=
  cycleHomologyClass_eq_of_mkQ_eq X (oneChainsModBoundariesMkQ_pathSimplex_eq_of_homotopic h)

end

section

variable (X : Type) [TopologicalSpace X] (x₀ : X)

def fundamentalGroupToFirstHomology : FundamentalGroup X x₀ →* Multiplicative (firstHomology X) where
  toFun g := Quotient.liftOn (FundamentalGroup.toPath g)
    (fun γ => Multiplicative.ofAdd (pathLoopHomologyClass X γ))
    (fun _ _ h => congrArg Multiplicative.ofAdd (loopHomologyClass_eq_of_homotopic X h))
  map_one' := by
    change Quotient.liftOn (⟦Path.refl x₀⟧ : Path.Homotopic.Quotient x₀ x₀) _ _ = 1
    rw [Quotient.liftOn_mk, loopHomologyClass_refl]
    rfl
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h γa =>
    induction b using Quotient.inductionOn with | h γb =>
    change Quotient.liftOn (⟦γb.trans γa⟧ : Path.Homotopic.Quotient x₀ x₀) _ _ =
      Quotient.liftOn (⟦γa⟧ : Path.Homotopic.Quotient x₀ x₀) _ _ *
        Quotient.liftOn (⟦γb⟧ : Path.Homotopic.Quotient x₀ x₀) _ _
    simp only [Quotient.liftOn_mk]
    rw [loopHomologyClass_trans, add_comm, ofAdd_add]

@[simp] lemma fundamentalGroupToFirstHomology_fromPath (γ : Path x₀ x₀) :
    fundamentalGroupToFirstHomology X x₀ (FundamentalGroup.fromPath ⟦γ⟧) = Multiplicative.ofAdd (pathLoopHomologyClass X γ) := rfl

def fundamentalGroupModCommutatorToFirstHomology : Abelianization (FundamentalGroup X x₀) →* Multiplicative (firstHomology X) :=
  Abelianization.lift (fundamentalGroupToFirstHomology X x₀)

@[simp] lemma fundamentalGroupModCommutatorToFirstHomology_of (g : FundamentalGroup X x₀) :
    fundamentalGroupModCommutatorToFirstHomology X x₀ (Abelianization.of g) = fundamentalGroupToFirstHomology X x₀ g :=
  Abelianization.lift_apply_of _ _

end

section

variable {X : Type} [TopologicalSpace X]

def oneSimplexPath (ρ : Simplex (topCatObj X) 1) : Path (ρ.toContinuousMap (stdSimplex.vertex 0)) (ρ.toContinuousMap (stdSimplex.vertex 1)) where
  toFun t := ρ.toContinuousMap (stdSimplexOneHomeomorphUnitInterval.symm t)
  continuous_toFun := ρ.toContinuousMap.continuous.comp stdSimplexOneHomeomorphUnitInterval.symm.continuous
  source' := by rw [stdSimplexOneHomeomorphUnitInterval_symm_zero]
  target' := by rw [stdSimplexOneHomeomorphUnitInterval_symm_one]

lemma oneSimplexPath_apply (ρ : Simplex (topCatObj X) 1) (t : unitInterval) : oneSimplexPath ρ t = ρ.toContinuousMap (stdSimplexOneHomeomorphUnitInterval.symm t) := rfl

@[simp] lemma pathSimplex_oneSimplexPath (ρ : Simplex (topCatObj X) 1) : pathSimplex (oneSimplexPath ρ) = ρ :=
  Simplex.ext_one fun t => by
    rw [toContinuousMap_pathSimplex_apply, Homeomorph.apply_symm_apply]; rfl

lemma toContinuousMap_pathSimplex_vertex_zero {x y : X} (γ : Path x y) :
    Simplex.toContinuousMap (pathSimplex (X := topCatObj X) γ) (stdSimplex.vertex 0) = x := by
  rw [toContinuousMap_pathSimplex_apply, stdSimplexOneHomeomorphUnitInterval_vertex_zero, γ.source]

lemma toContinuousMap_pathSimplex_vertex_one {x y : X} (γ : Path x y) :
    Simplex.toContinuousMap (pathSimplex (X := topCatObj X) γ) (stdSimplex.vertex 1) = y := by
  rw [toContinuousMap_pathSimplex_apply, stdSimplexOneHomeomorphUnitInterval_vertex_one, γ.target]

lemma oneSimplexPath_pathSimplex {x y : X} (γ : Path x y) :
    oneSimplexPath (pathSimplex (X := topCatObj X) γ) =
      γ.cast (toContinuousMap_pathSimplex_vertex_zero γ) (toContinuousMap_pathSimplex_vertex_one γ) := by
  ext t
  rw [oneSimplexPath_apply, toContinuousMap_pathSimplex_apply, Homeomorph.apply_symm_apply]
  rfl

lemma point_face_zero (ρ : Simplex (topCatObj X) 1) :
    Simplex.point ((TopCat.toSSet.obj (topCatObj X)).δ 0 ρ) = ρ.toContinuousMap (stdSimplex.vertex 1) := by
  rw [Simplex.point_face]; rfl

lemma point_face_one_eq_vertex_zero (ρ : Simplex (topCatObj X) 1) :
    Simplex.point ((TopCat.toSSet.obj (topCatObj X)).δ 1 ρ) = ρ.toContinuousMap (stdSimplex.vertex 0) := by
  rw [Simplex.point_face]; rfl

lemma continuous_stdSimplexTwoEdgePoint (i : Fin 3) : Continuous (stdSimplexTwoEdgePoint i) :=
  (stdSimplex.continuous_map _).comp stdSimplexOneHomeomorphUnitInterval.symm.continuous

def stdSimplexTwoEdgeZeroOne : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 3)) (stdSimplex.vertex 1) where
  toFun := stdSimplexTwoEdgePoint 2
  continuous_toFun := continuous_stdSimplexTwoEdgePoint 2
  source' := by ext j; fin_cases j <;> simp
  target' := by ext j; fin_cases j <;> simp

def stdSimplexTwoEdgeOneTwo : Path (stdSimplex.vertex (S := ℝ) (1 : Fin 3)) (stdSimplex.vertex 2) where
  toFun := stdSimplexTwoEdgePoint 0
  continuous_toFun := continuous_stdSimplexTwoEdgePoint 0
  source' := by ext j; fin_cases j <;> simp
  target' := by ext j; fin_cases j <;> simp

def stdSimplexEdgeZeroTwo : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 3)) (stdSimplex.vertex 2) where
  toFun := stdSimplexTwoEdgePoint 1
  continuous_toFun := continuous_stdSimplexTwoEdgePoint 1
  source' := by ext j; fin_cases j <;> simp
  target' := by ext j; fin_cases j <;> simp

instance instSimplyConnectedSpaceStdSimplexFinThree :
    SimplyConnectedSpace (stdSimplex ℝ (Fin 3)) := by
  haveI : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  infer_instance

lemma edgeZeroOne_trans_edgeOneTwo_homotopic : (stdSimplexTwoEdgeZeroOne.trans stdSimplexTwoEdgeOneTwo).Homotopic stdSimplexEdgeZeroTwo :=
  SimplyConnectedSpace.paths_homotopic _ _

lemma oneSimplexPath_face_two (τ : Simplex (topCatObj X) 2) : ∃ hs he,
    oneSimplexPath ((TopCat.toSSet.obj (topCatObj X)).δ 2 τ) = (stdSimplexTwoEdgeZeroOne.map τ.toContinuousMap.continuous).cast hs he :=
  ⟨by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_zero]; exact congrArg τ.toContinuousMap stdSimplexTwoEdgeZeroOne.source,
   by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_one]; exact congrArg τ.toContinuousMap stdSimplexTwoEdgeZeroOne.target,
   by ext t; rfl⟩

lemma oneSimplexPath_face_zero (τ : Simplex (topCatObj X) 2) : ∃ hs he,
    oneSimplexPath ((TopCat.toSSet.obj (topCatObj X)).δ 0 τ) = (stdSimplexTwoEdgeOneTwo.map τ.toContinuousMap.continuous).cast hs he :=
  ⟨by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_zero]; exact congrArg τ.toContinuousMap stdSimplexTwoEdgeOneTwo.source,
   by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_one]; exact congrArg τ.toContinuousMap stdSimplexTwoEdgeOneTwo.target,
   by ext t; rfl⟩

lemma oneSimplexPath_face_one (τ : Simplex (topCatObj X) 2) : ∃ hs he,
    oneSimplexPath ((TopCat.toSSet.obj (topCatObj X)).δ 1 τ) = (stdSimplexEdgeZeroTwo.map τ.toContinuousMap.continuous).cast hs he :=
  ⟨by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_zero]; exact congrArg τ.toContinuousMap stdSimplexEdgeZeroTwo.source,
   by rw [toContinuousMap_face_two, ← stdSimplexOneHomeomorphUnitInterval_symm_one]; exact congrArg τ.toContinuousMap stdSimplexEdgeZeroTwo.target,
   by ext t; rfl⟩

abbrev pathClass {s e : X} (p : Path s e) : (FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk e) := ⟦p⟧

lemma pathClass_trans {s e f : X} (p : Path s e) (q : Path e f) : pathClass (p.trans q) = pathClass p ≫ pathClass q := rfl

lemma pathClass_symm {s e : X} (p : Path s e) : pathClass p.symm = inv (pathClass p) := by
  rw [← Groupoid.inv_eq_inv]; rfl

lemma pathClass_refl (s : X) : pathClass (Path.refl s) = 𝟙 (FundamentalGroupoid.mk s) := rfl

lemma pathClass_eq_of_homotopic {s e : X} {p q : Path s e} (h : p.Homotopic q) : pathClass p = pathClass q :=
  Quotient.sound h

end

section

variable (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)

def basePath (p : X) : Path x₀ p := by
  classical
  exact if h : p = x₀ then (Path.refl x₀).cast rfl h else PathConnectedSpace.somePath x₀ p

lemma basePath_self : basePath X x₀ x₀ = Path.refl x₀ := by
  rw [basePath, dif_pos rfl]; rfl

def loopOfPath {s e : X} (p : Path s e) : Path x₀ x₀ := (basePath X x₀ s).trans (p.trans (basePath X x₀ e).symm)

lemma loopOfPath_cast {s e s' e' : X} (p : Path s e) (hs : s' = s) (he : e' = e) :
    loopOfPath X x₀ (p.cast hs he) = loopOfPath X x₀ p := by
  subst hs he; rfl

lemma loopOfPath_homotopic {s e : X} {p q : Path s e} (h : p.Homotopic q) :
    (loopOfPath X x₀ p).Homotopic (loopOfPath X x₀ q) :=
  Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.hcomp h (Path.Homotopic.refl _))

lemma pathClass_loopOfPath {s e : X} (p : Path s e) :
    pathClass (loopOfPath X x₀ p) = pathClass (basePath X x₀ s) ≫ pathClass p ≫ inv (pathClass (basePath X x₀ e)) := by
  rw [loopOfPath, pathClass_trans, pathClass_trans, pathClass_symm]

lemma pathClass_loopOfPath_trans {s e f : X} (p : Path s e) (q : Path e f) :
    pathClass (loopOfPath X x₀ (p.trans q)) = pathClass (loopOfPath X x₀ p) ≫ pathClass (loopOfPath X x₀ q) := by
  simp only [pathClass_loopOfPath, pathClass_trans, Category.assoc, IsIso.inv_hom_id_assoc]

lemma pathClass_loopOfPath_self (γ : Path x₀ x₀) : pathClass (loopOfPath X x₀ γ) = pathClass γ := by
  rw [pathClass_loopOfPath, basePath_self, pathClass_refl]
  simp

def loopOfSimplex (ρ : Simplex (topCatObj X) 1) : Path x₀ x₀ := loopOfPath X x₀ (oneSimplexPath ρ)

lemma pathClass_loopOfSimplex_pathSimplex (γ : Path x₀ x₀) : pathClass (loopOfSimplex X x₀ (pathSimplex γ)) = pathClass γ := by
  rw [loopOfSimplex, oneSimplexPath_pathSimplex, loopOfPath_cast, pathClass_loopOfPath_self]

lemma oneChainsModBoundariesMkQ_loopOfPath {s e : X} (p : Path s e) :
    oneChainsModBoundariesMkQ X (single (pathSimplex (loopOfPath X x₀ p))) =
      oneChainsModBoundariesMkQ X (single (pathSimplex (basePath X x₀ s))) + oneChainsModBoundariesMkQ X (single (pathSimplex p)) -
        oneChainsModBoundariesMkQ X (single (pathSimplex (basePath X x₀ e))) := by
  rw [loopOfPath, oneChainsModBoundariesMkQ_pathSimplex_trans, oneChainsModBoundariesMkQ_pathSimplex_trans, oneChainsModBoundariesMkQ_pathSimplex_symm]
  abel

def basePathChainMap : Chain (topCatObj X) 0 →ₗ[ℤ] Chain (topCatObj X) 1 :=
  Finsupp.linearCombination ℤ fun v : Simplex (topCatObj X) 0 => single (pathSimplex (basePath X x₀ v.point))

lemma basePathChainMap_single (v : Simplex (topCatObj X) 0) :
    basePathChainMap X x₀ (single v) = single (pathSimplex (basePath X x₀ v.point)) := by
  rw [basePathChainMap, single, Finsupp.linearCombination_single, one_smul]

lemma oneChainsModBoundariesMkQ_loopOfSimplex (ρ : Simplex (topCatObj X) 1) :
    oneChainsModBoundariesMkQ X (single (pathSimplex (loopOfSimplex X x₀ ρ))) =
      oneChainsModBoundariesMkQ X (single ρ) - oneChainsModBoundariesMkQ X (basePathChainMap X x₀ (boundary (topCatObj X) 0 (single ρ))) := by
  rw [loopOfSimplex, oneChainsModBoundariesMkQ_loopOfPath, pathSimplex_oneSimplexPath, boundary_zero_single, map_sub, basePathChainMap_single, basePathChainMap_single,
    point_face_zero, point_face_one_eq_vertex_zero, map_sub]
  abel

def simplexLoopCycle (ρ : Simplex (topCatObj X) 1) : LinearMap.ker (boundary (topCatObj X) 0) :=
  ⟨single (pathSimplex (loopOfSimplex X x₀ ρ)), single_pathSimplex_mem_ker_boundary _⟩

def loopChainMap : Chain (topCatObj X) 1 →ₗ[ℤ] LinearMap.ker (boundary (topCatObj X) 0) :=
  Finsupp.linearCombination ℤ (simplexLoopCycle X x₀)

lemma oneChainsModBoundariesMkQ_loopChainMap (c : Chain (topCatObj X) 1) :
    oneChainsModBoundariesMkQ X (loopChainMap X x₀ c).1 = oneChainsModBoundariesMkQ X c - oneChainsModBoundariesMkQ X (basePathChainMap X x₀ (boundary (topCatObj X) 0 c)) := by
  have h : (oneChainsModBoundariesMkQ X ∘ₗ (LinearMap.ker (boundary (topCatObj X) 0)).subtype ∘ₗ loopChainMap X x₀) =
      oneChainsModBoundariesMkQ X - oneChainsModBoundariesMkQ X ∘ₗ basePathChainMap X x₀ ∘ₗ boundary (topCatObj X) 0 := by
    apply Finsupp.lhom_ext'
    intro ρ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply, loopChainMap,
      Finsupp.linearCombination_single, one_smul, Submodule.subtype_apply, simplexLoopCycle]
    exact oneChainsModBoundariesMkQ_loopOfSimplex X x₀ ρ
  exact LinearMap.congr_fun h c

lemma cycleHomologyClass_loopChainMap (z : LinearMap.ker (boundary (topCatObj X) 0)) :
    cycleHomologyClassLinearMap X (loopChainMap X x₀ z.1) = cycleHomologyClassLinearMap X z := by
  apply cycleHomologyClass_eq_of_mkQ_eq
  rw [oneChainsModBoundariesMkQ_loopChainMap, LinearMap.mem_ker.mp z.2, map_zero, map_zero, sub_zero]

lemma cycleHomologyClass_loopChainMap_eq_sum (c : Chain (topCatObj X) 1) :
    cycleHomologyClassLinearMap X (loopChainMap X x₀ c) = ∑ ρ ∈ c.support, c ρ • pathLoopHomologyClass X (loopOfSimplex X x₀ ρ) := by
  rw [loopChainMap, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  exact int_smul_eq_zsmul _ _ _

def chainToLoopClassQuotient : Chain (topCatObj X) 1 →ₗ[ℤ] Additive (Abelianization (FundamentalGroup X x₀)) :=
  Finsupp.linearCombination ℤ fun ρ =>
    Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (pathClass (loopOfSimplex X x₀ ρ))))

lemma chainToFundamentalGroupModCommutator_single (ρ : Simplex (topCatObj X) 1) :
    chainToLoopClassQuotient X x₀ (single ρ) =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (pathClass (loopOfSimplex X x₀ ρ)))) := by
  rw [chainToLoopClassQuotient, single, Finsupp.linearCombination_single, one_smul]

lemma chainToFundamentalGroupModCommutator_pathSimplex (γ : Path x₀ x₀) :
    chainToLoopClassQuotient X x₀ (single (pathSimplex γ)) =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (pathClass γ))) := by
  rw [chainToFundamentalGroupModCommutator_single, pathClass_loopOfSimplex_pathSimplex]

lemma chainToFundamentalGroupModCommutator_boundary_single (τ : Simplex (topCatObj X) 2) : chainToLoopClassQuotient X x₀ (boundary (topCatObj X) 1 (single τ)) = 0 := by
  obtain ⟨_, _, h₂⟩ := oneSimplexPath_face_two τ
  obtain ⟨_, _, h₀⟩ := oneSimplexPath_face_zero τ
  obtain ⟨_, _, h₁⟩ := oneSimplexPath_face_one τ
  rw [boundary_one_single, map_add, map_sub, chainToFundamentalGroupModCommutator_single, chainToFundamentalGroupModCommutator_single, chainToFundamentalGroupModCommutator_single, loopOfSimplex, loopOfSimplex,
    loopOfSimplex, h₂, h₀, h₁, loopOfPath_cast, loopOfPath_cast, loopOfPath_cast]
  have hh : ((stdSimplexTwoEdgeZeroOne.map τ.toContinuousMap.continuous).trans (stdSimplexTwoEdgeOneTwo.map τ.toContinuousMap.continuous)).Homotopic
      (stdSimplexEdgeZeroTwo.map τ.toContinuousMap.continuous) := by
    rw [← Path.map_trans]
    exact edgeZeroOne_trans_edgeOneTwo_homotopic.map _
  have key : pathClass (loopOfPath X x₀ (stdSimplexEdgeZeroTwo.map τ.toContinuousMap.continuous)) =
      pathClass (loopOfPath X x₀ (stdSimplexTwoEdgeZeroOne.map τ.toContinuousMap.continuous)) ≫
        pathClass (loopOfPath X x₀ (stdSimplexTwoEdgeOneTwo.map τ.toContinuousMap.continuous)) := by
    rw [← pathClass_loopOfPath_trans]
    exact (pathClass_eq_of_homotopic (loopOfPath_homotopic X x₀ hh)).symm
  have key' : FundamentalGroup.fromPath (pathClass (loopOfPath X x₀ (stdSimplexEdgeZeroTwo.map τ.toContinuousMap.continuous))) =
      FundamentalGroup.fromPath (pathClass (loopOfPath X x₀ (stdSimplexTwoEdgeOneTwo.map τ.toContinuousMap.continuous))) *
        FundamentalGroup.fromPath (pathClass (loopOfPath X x₀ (stdSimplexTwoEdgeZeroOne.map τ.toContinuousMap.continuous))) := key
  rw [key', map_mul, ofMul_mul]
  abel

lemma chainToLoopClassQuotient_boundary (e : Chain (topCatObj X) 2) : chainToLoopClassQuotient X x₀ (boundary (topCatObj X) 1 e) = 0 := by
  have h : chainToLoopClassQuotient X x₀ ∘ₗ boundary (topCatObj X) 1 = 0 := by
    apply Finsupp.lhom_ext'
    intro τ
    apply LinearMap.ext_ring
    simpa using chainToFundamentalGroupModCommutator_boundary_single X x₀ τ
  exact LinearMap.congr_fun h e

end

section

variable (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)

theorem fundamentalGroupModCommutatorToFirstHomology_surjective : Function.Surjective (fundamentalGroupModCommutatorToFirstHomology X x₀) := by
  intro ξ
  obtain ⟨z, hz⟩ := cycleHomologyClass_surjective X (Multiplicative.toAdd ξ)
  refine ⟨z.1.prod fun ρ k => Abelianization.of (FundamentalGroup.fromPath ⟦loopOfSimplex X x₀ ρ⟧) ^ k, ?_⟩
  rw [map_finsuppProd]
  simp only [map_zpow, fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupToFirstHomology_fromPath, ← ofAdd_zsmul]
  rw [Finsupp.prod, ← ofAdd_sum, ← cycleHomologyClass_loopChainMap_eq_sum, cycleHomologyClass_loopChainMap, hz]
  rfl

theorem fundamentalGroupModCommutatorToFirstHomology_injective : Function.Injective (fundamentalGroupModCommutatorToFirstHomology X x₀) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  induction a using Quotient.inductionOn with | h γ =>
  change fundamentalGroupModCommutatorToFirstHomology X x₀ (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) = 1 at hg
  rw [fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupToFirstHomology_fromPath, ofAdd_eq_one, pathLoopHomologyClass, cycleHomologyClass_eq_zero_iff] at hg
  obtain ⟨e, he⟩ := hg
  have h := chainToLoopClassQuotient_boundary X x₀ e
  rw [he, chainToFundamentalGroupModCommutator_pathSimplex, ofMul_eq_zero] at h
  exact h

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
