import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.FundamentalGroupFirstHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.CircleFundamentalGroup
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusOpenCover
set_option backward.isDefEq.respectTransparency false

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex
open scoped unitInterval Topology Topology.Homotopy

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

abbrev integralSingularChainsOfTopCat (B : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ := singularChains (ModuleCat.{0} ℤ) integerCoefficients B

lemma singularChainsObjMapOfLinearMap_pushforward {A B : TopCat.{0}} (f : A ⟶ B) (n : ℕ) :
    singularChainsObjMapOfLinearMap (ModuleCat.{0} ℤ) integerCoefficients (pushforward f n) = (singularChainsMap (ModuleCat.{0} ℤ) integerCoefficients f).f n := by
  have h := congrArg (fun φ => HomologicalComplex.Hom.f φ n)
    (singularChainsMapOfIntegralChainMap_ofHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) f)
  simpa using h

@[simp] lemma integralChainHom_zero {B : TopCat.{0}} {n : ℕ} :
    integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) (0 : Chain B n) = 0 :=
  map_zero (linearCombinationHom (C := ModuleCat.{0} ℤ) integerCoefficients (Simplex B n))

lemma integralChainHom_comp_d {B : TopCat.{0}} (c : Chain B 1) :
    integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c ≫ (integralSingularChainsOfTopCat B).d 1 0 = integralChainHom (boundary B 0 c) := by
  rw [singularChains_d_eq_singularChainsObjMapOfLinearMap, integralChainHom_singularChainsObjMapOfLinearMap]

def cycleHomologyClassHom (B : TopCat.{0}) (c : Chain B 1) (hc : boundary B 0 c = 0) :
    (integerCoefficients ⟶ singularHomology (ModuleCat.{0} ℤ) integerCoefficients B 1) :=
  (integralSingularChainsOfTopCat B).liftCycles (integralChainHom c) 0 (by simp) (by rw [integralChainHom_comp_d, hc, integralChainHom_zero]) ≫ (integralSingularChainsOfTopCat B).homologyπ 1

variable {A B : TopCat.{0}} (i : A ⟶ B)

abbrev relativeSingularChains : ChainComplex (ModuleCat.{0} ℤ) ℕ := cokernel (singularChainsMap (ModuleCat.{0} ℤ) integerCoefficients i)

lemma relativeCycle_comp_d_eq_zero (c : Chain B 1) (h : ∃ a : Chain A 0, boundary B 0 c = pushforward i 0 a) :
    (integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c ≫
        (cokernel.π (singularChainsMap (ModuleCat.{0} ℤ) integerCoefficients i)).f 1) ≫ (relativeSingularChains i).d 1 0 = 0 := by
  obtain ⟨a, ha⟩ := h
  rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, integralChainHom_comp_d, ha,
    ← integralChainHom_singularChainsObjMapOfLinearMap, singularChainsObjMapOfLinearMap_pushforward, Category.assoc, ← HomologicalComplex.comp_f,
    cokernel.condition, HomologicalComplex.zero_f, comp_zero]

def relativeCycleHomologyClass (c : Chain B 1) (h : ∃ a : Chain A 0, boundary B 0 c = pushforward i 0 a) :
    (integerCoefficients ⟶ relativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients i 1) :=
  (relativeSingularChains i).liftCycles (integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c ≫
      (cokernel.π (singularChainsMap (ModuleCat.{0} ℤ) integerCoefficients i)).f 1) 0 (by simp)
    (relativeCycle_comp_d_eq_zero i c h) ≫ (relativeSingularChains i).homologyπ 1

lemma relativeCycleHomologyClass_comp_relativeSingularHomologyMap {A' B' : TopCat.{0}} (i' : A' ⟶ B') (fA : A ⟶ A') (fB : B ⟶ B')
    (w : i ≫ fB = fA ≫ i') (c : Chain B 1) (h : ∃ a : Chain A 0, boundary B 0 c = pushforward i 0 a) :
    relativeCycleHomologyClass i c h ≫ relativeSingularHomologyMap (ModuleCat.{0} ℤ) integerCoefficients i i' fA fB w 1 =
      relativeCycleHomologyClass i' (pushforward fB 1 c) (by
        obtain ⟨a, ha⟩ := h
        refine ⟨pushforward fA 0 a, ?_⟩
        rw [boundary_pushforward, ha, ← LinearMap.comp_apply, ← pushforward_comp, w, pushforward_comp, LinearMap.comp_apply]) := by
  change ((relativeSingularChains i).liftCycles _ 0 _ _ ≫ (relativeSingularChains i).homologyπ 1) ≫
    HomologicalComplex.homologyMap (relativeSingularChainsMap (ModuleCat.{0} ℤ) integerCoefficients i i' fA fB w) 1 = _
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  change _ = (relativeSingularChains i').liftCycles _ 0 _ _ ≫ (relativeSingularChains i').homologyπ 1
  congr 2
  rw [Category.assoc, ← HomologicalComplex.comp_f, cokernelProj_comp_relativeSingularChainsMap,
    HomologicalComplex.comp_f, ← Category.assoc, ← singularChainsObjMapOfLinearMap_pushforward, integralChainHom_singularChainsObjMapOfLinearMap]

lemma relativeCycleHomologyClass_eq_comp_toRelativeSingularHomology (c : Chain B 1) (hc : boundary B 0 c = 0) :
    relativeCycleHomologyClass i c ⟨0, by rw [hc, map_zero]⟩ =
      cycleHomologyClassHom B c hc ≫ toRelativeSingularHomology (ModuleCat.{0} ℤ) integerCoefficients i 1 := by
  change _ = ((integralSingularChainsOfTopCat B).liftCycles _ 0 _ _ ≫ (integralSingularChainsOfTopCat B).homologyπ 1) ≫
    HomologicalComplex.homologyMap (cokernel.π (singularChainsMap (ModuleCat.{0} ℤ) integerCoefficients i)) 1
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  rfl

end

section

variable (X : Type) [TopologicalSpace X]

lemma integralSingularChainsIsoFinsupp_hom_f (n : ℕ) : (integralSingularChainsIsoFinsupp X).hom.f n = (freeObjectIsoFinsupp (Simplex (topCatObj X) n)).hom := rfl

lemma toSpanSingleton_comp_shortComplexDegreeOne_g (c : Chain (topCatObj X) 1) (hc : boundary (topCatObj X) 0 c = 0) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c) ≫ (shortComplexDegreeOne X).g = 0 := by
  have hg := LinearMap.congr_fun (shortComplexDegreeOne_g_hom X) c
  ext : 1
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hg.trans hc

lemma integralChainHom_comp_isoFinsupp_comp_d_eq_zero (c : Chain (topCatObj X) 1) (hc : boundary (topCatObj X) 0 c = 0) :
    (integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c ≫ (integralSingularChainsIsoFinsupp X).hom.f 1) ≫ (finsuppChainComplex X).d 1 0 = 0 := by
  rw [Category.assoc, (integralSingularChainsIsoFinsupp X).hom.comm, ← Category.assoc, integralChainHom_comp_d, hc, integralChainHom_zero, zero_comp]

theorem cycleHomologyClass_hom_apply_one (c : Chain (topCatObj X) 1) (hc : boundary (topCatObj X) 0 c = 0) :
    (cycleHomologyClassHom (topCatObj X) c hc).hom 1 = cycleHomologyClassLinearMap X ⟨c, hc⟩ := by
  have key : cycleHomologyClassHom (topCatObj X) c hc ≫ (firstHomologyIsoLeftHomology X).hom =
      (shortComplexDegreeOne X).moduleCatLeftHomologyData.liftK (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c))
          (toSpanSingleton_comp_shortComplexDegreeOne_g X c hc) ≫
        (shortComplexDegreeOne X).moduleCatLeftHomologyData.π := by
    change ((integralSingularChains X).liftCycles (integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c) 0 (by simp)
        (by rw [integralChainHom_comp_d, hc, integralChainHom_zero]) ≫ (integralSingularChains X).homologyπ 1) ≫
      HomologicalComplex.homologyMap (integralSingularChainsIsoFinsupp X).hom 1 ≫
        ((finsuppChainComplex X).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫ (shortComplexDegreeOne X).moduleCatHomologyIso.hom = _
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc, HomologicalComplex.π_homologyIsoSc'_hom_assoc]
    have h1 : (finsuppChainComplex X).liftCycles (integralChainHom (C := ModuleCat.{0} ℤ) (R := integerCoefficients) c ≫ (integralSingularChainsIsoFinsupp X).hom.f 1) 0
          (by simp) (integralChainHom_comp_isoFinsupp_comp_d_eq_zero X c hc) ≫
        ((finsuppChainComplex X).cyclesIsoSc' 2 1 0 (by simp) (by simp)).hom =
        (shortComplexDegreeOne X).liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c))
          (toSpanSingleton_comp_shortComplexDegreeOne_g X c hc) := by
      rw [← cancel_mono (shortComplexDegreeOne X).iCycles, Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
      erw [HomologicalComplex.liftCycles_i, ShortComplex.liftCycles_i]
      exact linearCombinationHom_freeObjectIsoFinsupp_hom _ c
    rw [reassoc_of% h1, ShortComplex.π_moduleCatCyclesIso_hom, ← Category.assoc]
    congr 1
    exact ShortComplex.LeftHomologyData.liftCycles_comp_cyclesIso_hom _ _ _
  have key' := congrArg (fun f : integerCoefficients ⟶ _ => ((f ≫ (firstHomologyIsoLeftHomology X).inv).hom : ℤ →ₗ[ℤ] _) 1) key
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at key'
  rw [key']
  change (firstHomologyIsoLeftHomology X).inv.hom ((shortComplexDegreeOne X).moduleCatLeftHomologyData.π.hom
    (((shortComplexDegreeOne X).moduleCatLeftHomologyData.liftK _ _).hom 1)) =
    (firstHomologyIsoLeftHomology X).inv.hom ((LinearMap.range (shortComplexDegreeOne X).moduleCatToCycles).mkQ (oneCyclesEquivKer X ⟨c, hc⟩))
  congr 1
  rw [ShortComplex.moduleCatLeftHomologyData_liftK_hom]
  change (LinearMap.range (shortComplexDegreeOne X).moduleCatToCycles).mkQ _ = (LinearMap.range (shortComplexDegreeOne X).moduleCatToCycles).mkQ _
  congr 1
  exact Subtype.ext (LinearMap.toSpanSingleton_apply_one ℤ _ c)

end

section

def intervalCubePath : Path (fun _ : Fin 1 => (0 : unitInterval)) (fun _ => 1) where
  toFun t := fun _ => t
  continuous_toFun := continuous_pi fun _ => continuous_id
  source' := rfl
  target' := rfl

@[simp] lemma intervalCubePath_apply (t : unitInterval) (i : Fin 1) : intervalCubePath t i = t := rfl

lemma const_zero_mem_cubeBoundary_fin_one : (fun _ : Fin 1 => (0 : unitInterval)) ∈ Cube.boundary (Fin 1) :=
  ⟨0, Or.inl rfl⟩

lemma const_one_mem_cubeBoundary_fin_one : (fun _ : Fin 1 => (1 : unitInterval)) ∈ Cube.boundary (Fin 1) :=
  ⟨0, Or.inr rfl⟩

def intervalCubeChain : Chain (cubeTopCat 1) 1 := single (pathSimplex (X := cubeTopCat 1) intervalCubePath)

lemma toSSet_map_pointSimplex {A B : TopCat.{0}} (f : A ⟶ B) (a : A) :
    (TopCat.toSSet.map f).app (op ⦋0⦌) (pointSimplex A a) = pointSimplex B (f a) := by
  apply SingularSimplex.Simplex.ext; ext p; rfl

lemma toSSet_map_pathSimplex {A B : TopCat.{0}} (f : A ⟶ B) {a b : A} (γ : Path a b) :
    (TopCat.toSSet.map f).app (op ⦋1⦌) (pathSimplex γ) = pathSimplex (γ.map f.hom.continuous) := by
  apply SingularSimplex.Simplex.ext; ext p; rfl

lemma boundary_intervalCubeChain : boundary (cubeTopCat 1) 0 intervalCubeChain = pushforward (cubeBoundaryInclusion 1) 0
    (single (pointSimplex (TopCat.of ↥(Cube.boundary (Fin 1))) ⟨fun _ => 1, const_one_mem_cubeBoundary_fin_one⟩) -
      single (pointSimplex (TopCat.of ↥(Cube.boundary (Fin 1))) ⟨fun _ => 0, const_zero_mem_cubeBoundary_fin_one⟩)) := by
  rw [intervalCubeChain, boundary_zero_single (X := I^ Fin 1), face_zero_pathSimplex, face_one_pathSimplex, map_sub, single, single,
    pushforward_single, pushforward_single, toSSet_map_pointSimplex, toSSet_map_pointSimplex]
  rfl

def intervalCubeTautologicalClass : integerCoefficients ⟶ relativeSingularHomologyCube (ModuleCat.{0} ℤ) integerCoefficients 1 1 :=
  relativeCycleHomologyClass (cubeBoundaryInclusion 1) intervalCubeChain ⟨_, boundary_intervalCubeChain⟩

def tautologicalClassSign : ℤ := (relativeSingularHomologyCubeIso (ModuleCat.{0} ℤ) integerCoefficients 1).hom.hom (intervalCubeTautologicalClass.hom (1 : ℤ))

lemma intervalCubeTautologicalClass_hom_apply_one :
    intervalCubeTautologicalClass.hom (1 : ℤ) = tautologicalClassSign • (cubeFundamentalClass (ModuleCat.{0} ℤ) integerCoefficients 1).hom (1 : ℤ) := by
  have h : intervalCubeTautologicalClass.hom (1 : ℤ) =
      ((relativeSingularHomologyCubeIso (ModuleCat.{0} ℤ) integerCoefficients 1).hom ≫ (relativeSingularHomologyCubeIso (ModuleCat.{0} ℤ) integerCoefficients 1).inv).hom
        (intervalCubeTautologicalClass.hom (1 : ℤ)) := by
    rw [Iso.hom_inv_id]; rfl
  rw [h, ModuleCat.hom_comp, LinearMap.comp_apply, relativeSingularHomologyCubeIso_inv]
  change (cubeFundamentalClass (ModuleCat.{0} ℤ) integerCoefficients 1).hom tautologicalClassSign = _
  conv_lhs => rw [← mul_one tautologicalClassSign, ← smul_eq_mul]
  rw [map_zsmul]

end

section

variable {Y : Type} [TopologicalSpace Y] {y : Y}

lemma pushforward_intervalCubeChain (p : Ω^ (Fin 1) Y y) :
    pushforward (TopCat.ofHom (p : C(I^ Fin 1, Y))) 1 intervalCubeChain =
      single (pathSimplex (X := topCatObj Y) (genLoopEquivOfUnique (Fin 1) p)) := by
  rw [intervalCubeChain, single, pushforward_single, toSSet_map_pathSimplex]
  congr 1

lemma relativeCycleHomologyClass_congr {A B : TopCat.{0}} (i : A ⟶ B) {c c' : Chain B 1} (hcc' : c = c')
    (h : ∃ a : Chain A 0, boundary B 0 c = pushforward i 0 a) (h' : ∃ a : Chain A 0, boundary B 0 c' = pushforward i 0 a) :
    relativeCycleHomologyClass i c h = relativeCycleHomologyClass i c' h' := by
  subst hcc'; rfl

lemma intervalCubeTautologicalClass_comp_loopRelativeHomologyMap (p : Ω^ (Fin 1) Y y) :
    intervalCubeTautologicalClass ≫ loopRelativeHomologyMap (ModuleCat.{0} ℤ) integerCoefficients 1 p 1 =
      cycleHomologyClassHom (topCatObj Y) (single (pathSimplex (genLoopEquivOfUnique (Fin 1) p)))
          (LinearMap.mem_ker.mp (single_pathSimplex_mem_ker_boundary _)) ≫
        (singularHomologyIsoRelativePoint (ModuleCat.{0} ℤ) integerCoefficients Y y 1 le_rfl).hom := by
  rw [intervalCubeTautologicalClass, loopRelativeHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeCycleHomologyClass_comp_relativeSingularHomologyMap,
    relativeCycleHomologyClass_congr _ (pushforward_intervalCubeChain p) _ ⟨0, by
      rw [LinearMap.mem_ker.mp (single_pathSimplex_mem_ker_boundary _), map_zero]⟩,
    relativeCycleHomologyClass_eq_comp_toRelativeSingularHomology, singularHomologyIsoRelativePoint_hom]

theorem tautologicalClassSign_smul_homotopyGroupToIntegralHomology (p : Ω^ (Fin 1) Y y) :
    tautologicalClassSign • homotopyGroupToIntegralHomology 1 le_rfl (⟦p⟧ : π_ 1 Y y) =
      pathLoopHomologyClass Y (genLoopEquivOfUnique (Fin 1) p) := by
  have e2 := congrArg (fun f : integerCoefficients ⟶ _ => (f ≫ (singularHomologyIsoRelativePoint (ModuleCat.{0} ℤ) integerCoefficients Y y 1 le_rfl).inv).hom (1 : ℤ))
    (intervalCubeTautologicalClass_comp_loopRelativeHomologyMap p)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at e2
  have e3 : (intervalCubeTautologicalClass ≫ loopRelativeHomologyMap (ModuleCat.{0} ℤ) integerCoefficients 1 p 1 ≫
      (singularHomologyIsoRelativePoint (ModuleCat.{0} ℤ) integerCoefficients Y y 1 le_rfl).inv).hom (1 : ℤ) =
      tautologicalClassSign • (iteratedLoopHomologyClass (ModuleCat.{0} ℤ) integerCoefficients 1 le_rfl p).hom (1 : ℤ) := by
    rw [loopHomologyClass_def, loopRelativeHomologyClass_def]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Category.assoc]
    erw [intervalCubeTautologicalClass_hom_apply_one]
    rw [map_zsmul, map_zsmul]
  rw [homotopyGroupToIntegralHomology_mk, loopIntegralHomologyClass, ← e3, e2]
  exact cycleHomologyClass_hom_apply_one Y _ _

lemma loopHomologyClass_surjective (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y) (ξ : firstHomology Y) :
    ∃ γ : Path y y, pathLoopHomologyClass Y γ = ξ := by
  obtain ⟨g, hg⟩ := fundamentalGroupModCommutatorToFirstHomology_surjective Y y (Multiplicative.ofAdd ξ)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  induction a using Quotient.inductionOn with | h γ =>
  refine ⟨γ, ?_⟩
  have : fundamentalGroupModCommutatorToFirstHomology Y y (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) = Multiplicative.ofAdd ξ := hg
  rwa [fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupToFirstHomology_fromPath, Multiplicative.ofAdd.apply_eq_iff_eq] at this

theorem tautologicalClassSign_mul_self : tautologicalClassSign * tautologicalClassSign = 1 := by
  let x₀ : unitSphere 1 := unitSphere.northPole 1
  let e : singularHomology (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of (unitSphere 1)) 1 ≅ integerCoefficients :=
    singularHomologySphereSelfIso (ModuleCat.{0} ℤ) integerCoefficients 1 one_ne_zero
  obtain ⟨γ, hγ⟩ := loopHomologyClass_surjective (unitSphere 1) x₀ (e.inv.hom (1 : ℤ))
  have h := tautologicalClassSign_smul_homotopyGroupToIntegralHomology ((genLoopEquivOfUnique (Fin 1)).symm γ)
  rw [Equiv.apply_symm_apply, hγ] at h
  have h1 : tautologicalClassSign * e.hom.hom (homotopyGroupToIntegralHomology 1 le_rfl
      (⟦(genLoopEquivOfUnique (Fin 1)).symm γ⟧ : π_ 1 (unitSphere 1) x₀)) = 1 := by
    rw [← smul_eq_mul, ← map_zsmul, h]
    change (e.inv ≫ e.hom).hom (1 : ℤ) = 1
    rw [e.inv_hom_id]; rfl
  have hu : IsUnit tautologicalClassSign := isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num

def tautologicalClassSignUnit : ℤˣ := ⟨tautologicalClassSign, tautologicalClassSign, tautologicalClassSign_mul_self, tautologicalClassSign_mul_self⟩

@[simp] lemma tautologicalClassSignUnit_val : (tautologicalClassSignUnit : ℤ) = tautologicalClassSign := rfl

theorem homotopyGroupToIntegralHomology_one_mk (p : Ω^ (Fin 1) Y y) :
    homotopyGroupToIntegralHomology 1 le_rfl (⟦p⟧ : π_ 1 Y y) =
      (tautologicalClassSignUnit : ℤ) • pathLoopHomologyClass Y (genLoopEquivOfUnique (Fin 1) p) := by
  rw [← tautologicalClassSign_smul_homotopyGroupToIntegralHomology, smul_smul, tautologicalClassSignUnit_val, tautologicalClassSign_mul_self, one_smul]

lemma pi1EquivFundamentalGroup_mk (p : Ω^ (Fin 1) Y y) :
    HomotopyGroup.pi1EquivFundamentalGroup (⟦p⟧ : π_ 1 Y y) =
      FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1) p⟧ := rfl

end

section

lemma QuotientByCommutator.of_injective_of_comm {G : Type*} [Group G] (hcomm : ∀ a b : G, a * b = b * a) :
    Function.Injective (Abelianization.of : G → Abelianization G) := by
  have hbot : commutator G = ⊥ := by
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, hcomm a b, mul_inv_cancel_right,
      mul_inv_cancel]
  intro a b h
  have h' : a⁻¹ * b ∈ commutator G := QuotientGroup.eq.mp h
  rw [hbot, Subgroup.mem_bot] at h'
  exact inv_mul_eq_one.mp h'

variable (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y)

theorem homotopyGroupToIntegralHomology_one_bijective_of_comm (hcomm : ∀ a b : FundamentalGroup Y y, a * b = b * a) :
    Function.Bijective (homotopyGroupToIntegralHomology 1 le_rfl : π_ 1 Y y → singularHomology (ModuleCat.{0} ℤ) integerCoefficients (topCatObj Y) 1) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    rw [homotopyGroupToIntegralHomology_one_mk, homotopyGroupToIntegralHomology_one_mk] at hab
    have hab' := congrArg ((tautologicalClassSignUnit : ℤ) • ·) hab
    simp only [smul_smul, tautologicalClassSignUnit_val, tautologicalClassSign_mul_self, one_smul] at hab'
    have h1 : fundamentalGroupModCommutatorToFirstHomology Y y (Abelianization.of (FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1) p⟧)) =
        fundamentalGroupModCommutatorToFirstHomology Y y (Abelianization.of (FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1) q⟧)) := by
      rw [fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupToFirstHomology_fromPath, fundamentalGroupToFirstHomology_fromPath, hab']
    have h2 := QuotientByCommutator.of_injective_of_comm hcomm (fundamentalGroupModCommutatorToFirstHomology_injective Y y h1)
    exact HomotopyGroup.pi1EquivFundamentalGroup.injective h2
  · intro ξ
    obtain ⟨γ, hγ⟩ := loopHomologyClass_surjective Y y ((tautologicalClassSignUnit : ℤ) • ξ)
    refine ⟨⟦(genLoopEquivOfUnique (Fin 1)).symm γ⟧, ?_⟩
    rw [homotopyGroupToIntegralHomology_one_mk, Equiv.apply_symm_apply, hγ, smul_smul, tautologicalClassSignUnit_val,
      tautologicalClassSign_mul_self, one_smul]

end

section

lemma mul_comm_of_injective_monoidHom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : ∀ a b : H, a * b = b * a) (a b : G) : a * b = b * a :=
  hf (by rw [map_mul, map_mul, h])

lemma mul_comm_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : ∀ a b : G, a * b = b * a)
    (a b : H) : a * b = b * a :=
  mul_comm_of_injective_monoidHom e.symm.toMonoidHom e.symm.injective h a b

lemma fundamentalGroup_map_injective_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (a : A) : Function.Injective (FundamentalGroup.map (φ : C(A, B)) a) := by
  intro p q h
  have hcomp : FundamentalGroupoid.map (φ : C(A, B)) ⋙ FundamentalGroupoid.map (φ.symm : C(B, A)) =
      𝟭 (FundamentalGroupoid A) := by
    rw [← FundamentalGroupoid.map_comp]
    have : (φ.symm : C(B, A)).comp (φ : C(A, B)) = ContinuousMap.id A := by
      ext x; exact φ.symm_apply_apply x
    rw [this, FundamentalGroupoid.map_id]
  have h' := congrArg ((FundamentalGroupoid.map (φ.symm : C(B, A))).map ·)
    (show (FundamentalGroupoid.map (φ : C(A, B))).map p = (FundamentalGroupoid.map (φ : C(A, B))).map q from h)
  change (FundamentalGroupoid.map (φ : C(A, B)) ⋙ FundamentalGroupoid.map (φ.symm : C(B, A))).map p =
    (FundamentalGroupoid.map (φ : C(A, B)) ⋙ FundamentalGroupoid.map (φ.symm : C(B, A))).map q at h'
  rw [Functor.congr_hom hcomp p, Functor.congr_hom hcomp q] at h'
  exact (cancel_mono _).mp ((cancel_epi _).mp h')

instance instPathConnectedSpaceAddCircleOne : PathConnectedSpace (AddCircle (1 : ℝ)) := by
  let φ := addCircleHomeomorphUnitSphereOne
  refine ⟨⟨0⟩, fun a b => ?_⟩
  exact ⟨((PathConnectedSpace.somePath (φ a) (φ b)).map φ.symm.continuous).cast
    (φ.symm_apply_apply a).symm (φ.symm_apply_apply b).symm⟩

theorem fundamentalGroup_unitSphere_one_mul_comm (x : unitSphere 1) (a b : FundamentalGroup (unitSphere 1) x) :
    a * b = b * a := by
  have h0 : ∀ a b : FundamentalGroup (AddCircle (1 : ℝ)) 0, a * b = b * a :=
    mul_comm_of_mulEquiv (AddCircle.fundamentalGroupMulEquivInt 1 one_ne_zero).symm (fun a b => mul_comm a b)
  let φ := addCircleHomeomorphUnitSphereOne
  have h1 : ∀ a b : FundamentalGroup (AddCircle (1 : ℝ)) (φ.symm x), a * b = b * a :=
    mul_comm_of_mulEquiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (0 : AddCircle (1 : ℝ)) (φ.symm x)) h0
  exact mul_comm_of_injective_monoidHom (FundamentalGroup.map (φ.symm : C(unitSphere 1, AddCircle (1 : ℝ))) x)
    (fundamentalGroup_map_injective_of_homeomorph φ.symm x) h1 a b

theorem homotopyGroupToIntegralHomology_one_bijective_unitSphere (x : unitSphere 1) :
    Function.Bijective (homotopyGroupToIntegralHomology 1 le_rfl :
      π_ 1 (unitSphere 1) x → singularHomology (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of (unitSphere 1)) 1) :=
  homotopyGroupToIntegralHomology_one_bijective_of_comm (unitSphere 1) x (fundamentalGroup_unitSphere_one_mul_comm x)

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
