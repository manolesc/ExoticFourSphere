import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.TautologicalHomologyClass
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyVanishing
import ClassicalDifferentialTopology.ClassicalTopology.MappingTorusMonodromy.LinearTorusMonodromy
import ClassicalDifferentialTopology.HomologyAndMappingTori.IntegralHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace CircleFirstHomology

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy (integerCoefficients firstHomology pathLoopHomologyClass fundamentalGroupToFirstHomology fundamentalGroupModCommutatorToFirstHomology fundamentalGroupModCommutatorToFirstHomology_of
  fundamentalGroupToFirstHomology_fromPath fundamentalGroupModCommutatorToFirstHomology_surjective fundamentalGroupModCommutatorToFirstHomology_injective)

abbrev IntModuleCategory : Type 1 := ModuleCat.{0} ℤ

def windingLoop (n : ℤ) : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

@[simp] lemma windingLoop_apply (n : ℤ) (t : I) :
    windingLoop n t = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := rfl

def segmentPath (n : ℤ) : Path (0 : ℝ) (n • (1 : ℝ)) where
  toFun t := (n : ℝ) * t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

lemma windingLoop_eq_map_segmentPath (n : ℤ) :
    windingLoop n = ((segmentPath n).map
      (continuous_quotient_mk' : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)))).cast
        rfl ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, rfl⟩).symm := by
  ext t
  rfl

def zsmulMap (d : ℤ) : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) where
  toFun z := d • z
  continuous_toFun := by fun_prop

@[simp] lemma zsmulMap_apply (d : ℤ) (z : AddCircle (1 : ℝ)) : zsmulMap d z = d • z := rfl

lemma zsmulMap_windingLoop (d n : ℤ) (t : I) : zsmulMap d (windingLoop n t) = windingLoop (d * n) t := by
  rw [zsmulMap_apply, windingLoop_apply, windingLoop_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  push_cast
  ring_nf

lemma fundamentalGroup_mul_comm (a b : FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))) :
    a * b = b * a :=
  ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.mul_comm_of_mulEquiv (AddCircle.fundamentalGroupMulEquivInt 1 one_ne_zero).symm
    (fun a b => mul_comm a b) a b

lemma fundamentalGroupMulEquivInt_windingLoop (n : ℤ) :
    AddCircle.fundamentalGroupMulEquivInt 1 one_ne_zero (FundamentalGroup.fromPath ⟦windingLoop n⟧) =
      Multiplicative.ofAdd n := by
  rw [windingLoop_eq_map_segmentPath]
  exact AddCircle.fundamentalGroupMulEquivInt_mk_map 1 one_ne_zero n (segmentPath n)

def fundamentalGroupMulEquivFirstHomology : FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) ≃*
    Multiplicative (firstHomology (AddCircle (1 : ℝ))) :=
  MulEquiv.ofBijective (fundamentalGroupToFirstHomology (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))) (by
    constructor
    · intro a b h
      have h' : fundamentalGroupModCommutatorToFirstHomology _ (0 : AddCircle (1 : ℝ)) (Abelianization.of a) =
          fundamentalGroupModCommutatorToFirstHomology _ (0 : AddCircle (1 : ℝ)) (Abelianization.of b) := by
        rw [fundamentalGroupModCommutatorToFirstHomology_of, fundamentalGroupModCommutatorToFirstHomology_of]; exact h
      exact ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.QuotientByCommutator.of_injective_of_comm fundamentalGroup_mul_comm
        (fundamentalGroupModCommutatorToFirstHomology_injective _ _ h')
    · intro ξ
      obtain ⟨g, hg⟩ := fundamentalGroupModCommutatorToFirstHomology_surjective (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) ξ
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      exact ⟨a, by rw [← fundamentalGroupModCommutatorToFirstHomology_of]; exact hg⟩)

@[simp] lemma fundamentalGroupMulEquivFirstHomology_apply
    (g : FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))) :
    fundamentalGroupMulEquivFirstHomology g = fundamentalGroupToFirstHomology _ _ g := rfl

def circleFundamentalClass : singularHomology IntModuleCategory integerCoefficients (TopCat.of (AddCircle (1 : ℝ))) 1 :=
  pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop 1)

lemma loopHomologyClass_windingLoop_one : pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop 1) = circleFundamentalClass := rfl

def firstHomologyAddEquivInt : firstHomology (AddCircle (1 : ℝ)) ≃+ ℤ :=
  AddEquiv.toMultiplicative.symm
    (fundamentalGroupMulEquivFirstHomology.symm.trans (AddCircle.fundamentalGroupMulEquivInt 1 one_ne_zero))

def firstHomologyLinearEquivInt : singularHomology IntModuleCategory integerCoefficients (TopCat.of (AddCircle (1 : ℝ))) 1 ≃ₗ[ℤ] ℤ :=
  firstHomologyAddEquivInt.toLinearEquiv fun c x => by
    have h1 := Int.cast_smul_eq_zsmul (R := ℤ) c x
    simp only [Int.cast_id] at h1
    rw [h1, map_zsmul]

lemma firstHomologyLinearEquivInt_apply (ξ : singularHomology IntModuleCategory integerCoefficients (TopCat.of (AddCircle (1 : ℝ))) 1) :
    firstHomologyLinearEquivInt ξ = Multiplicative.toAdd (AddCircle.fundamentalGroupMulEquivInt 1 one_ne_zero
      (fundamentalGroupMulEquivFirstHomology.symm (Multiplicative.ofAdd ξ))) := rfl

theorem firstHomologyLinearEquivInt_loopHomologyClass_windingLoop (n : ℤ) :
    firstHomologyLinearEquivInt (pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop n)) = n := by
  rw [firstHomologyLinearEquivInt_apply]
  have : fundamentalGroupMulEquivFirstHomology.symm (Multiplicative.ofAdd (pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop n))) =
      FundamentalGroup.fromPath ⟦windingLoop n⟧ := by
    rw [MulEquiv.symm_apply_eq, fundamentalGroupMulEquivFirstHomology_apply, fundamentalGroupToFirstHomology_fromPath]
  rw [this, fundamentalGroupMulEquivInt_windingLoop, toAdd_ofAdd]

theorem firstHomologyLinearEquivInt_fundamentalClass : firstHomologyLinearEquivInt circleFundamentalClass = 1 :=
  firstHomologyLinearEquivInt_loopHomologyClass_windingLoop 1

theorem loopHomologyClass_windingLoop (n : ℤ) :
    pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop n) = n • circleFundamentalClass :=
  firstHomologyLinearEquivInt.injective (by
    rw [firstHomologyLinearEquivInt_loopHomologyClass_windingLoop, map_zsmul, firstHomologyLinearEquivInt_fundamentalClass, smul_eq_mul, mul_one])

theorem firstHomologyLinearEquivInt_symm_apply (n : ℤ) : firstHomologyLinearEquivInt.symm n = n • circleFundamentalClass := by
  rw [LinearEquiv.symm_apply_eq, map_zsmul, firstHomologyLinearEquivInt_fundamentalClass, smul_eq_mul, mul_one]

section

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
open scoped Topology Topology.Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem loopHomologyClass_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    (singularHomologyMap (ModuleCat.{0} ℤ) integerCoefficients (TopCat.ofHom f) 1).hom (pathLoopHomologyClass X γ) = pathLoopHomologyClass Y (γ.map f.continuous) := by
  set p : ↑(Ω^ (Fin 1) X x) := (genLoopEquivOfUnique (Fin 1)).symm γ with hpdef
  have hp : genLoopEquivOfUnique (Fin 1) p = γ := Equiv.apply_symm_apply _ γ
  have h2 := homotopyGroupToIntegralHomology_map 1 le_rfl f (⟦p⟧ : HomotopyGroup.Pi 1 X x)
  rw [HomotopyGroup.map_mk, homotopyGroupToIntegralHomology_one_mk, homotopyGroupToIntegralHomology_one_mk, hp, map_zsmul] at h2
  have hq : genLoopEquivOfUnique (Fin 1) (GenLoop.map f p) = γ.map f.continuous := by
    ext t
    show f (p _) = f (γ t)
    rw [← hp]; rfl
  rw [hq] at h2
  have h3 := congrArg ((tautologicalClassSignUnit : ℤ) • ·) h2
  simp only [smul_smul, tautologicalClassSignUnit_val, tautologicalClassSign_mul_self, one_smul] at h3
  exact h3.symm

lemma loopHomologyClass_congr {x y : X} (γ : Path x x) (γ' : Path y y) (h : ∀ t, γ t = γ' t) :
    pathLoopHomologyClass X γ = pathLoopHomologyClass X γ' := by
  obtain rfl : x = y := by rw [← γ.source, ← γ'.source]; exact h 0
  have : γ = γ' := Path.ext (funext h)
  rw [this]

end

theorem singularHomologyMap_zsmulMap_fundamentalClass (d : ℤ) :
    (singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom (zsmulMap d)) 1).hom circleFundamentalClass = d • circleFundamentalClass := by
  show (singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom (zsmulMap d)) 1).hom
    (pathLoopHomologyClass (AddCircle (1 : ℝ)) (windingLoop 1)) = _
  rw [loopHomologyClass_map, loopHomologyClass_congr _ (windingLoop (d * 1)) (fun t => zsmulMap_windingLoop d 1 t),
    loopHomologyClass_windingLoop, mul_one]

theorem singularHomologyMap_zsmulMap_one_apply (d : ℤ) (ξ : singularHomology IntModuleCategory integerCoefficients (TopCat.of (AddCircle (1 : ℝ))) 1) :
    (singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom (zsmulMap d)) 1).hom ξ = d • ξ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, firstHomologyLinearEquivInt.symm m = ξ :=
    ⟨firstHomologyLinearEquivInt ξ, LinearEquiv.symm_apply_apply _ _⟩
  rw [firstHomologyLinearEquivInt_symm_apply, map_zsmul, singularHomologyMap_zsmulMap_fundamentalClass, smul_comm]

theorem singularHomologyMap_zsmulMap_one (d : ℤ) :
    singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom (zsmulMap d)) 1 =
      d • 𝟙 (singularHomology IntModuleCategory integerCoefficients (TopCat.of (AddCircle (1 : ℝ))) 1) := by
  ext ξ
  rw [singularHomologyMap_zsmulMap_one_apply]
  simp

section

open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap linearTorusMap_apply)

def funFinOneHomeomorph : (Fin 1 → AddCircle (1 : ℝ)) ≃ₜ AddCircle (1 : ℝ) :=
  Homeomorph.funUnique (Fin 1) (AddCircle (1 : ℝ))

lemma linearTorusMap_fin_one_eq (A : Matrix (Fin 1) (Fin 1) ℤ) :
    linearTorusMap (Fin 1) A =
      (funFinOneHomeomorph.symm : C(AddCircle (1 : ℝ), Fin 1 → AddCircle (1 : ℝ))).comp
      ((zsmulMap (A 0 0)).comp
        (funFinOneHomeomorph : C(Fin 1 → AddCircle (1 : ℝ), AddCircle (1 : ℝ)))) := by
  ext y i
  fin_cases i
  simp [linearTorusMap_apply, funFinOneHomeomorph]

theorem singularHomologyMap_linearTorusMap_fin_one (A : Matrix (Fin 1) (Fin 1) ℤ) :
    singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom (linearTorusMap (Fin 1) A)) 1 =
      A 0 0 • 𝟙 (singularHomology IntModuleCategory integerCoefficients (TopCat.of (Fin 1 → AddCircle (1 : ℝ))) 1) := by
  rw [linearTorusMap_fin_one_eq]
  change singularHomologyMap IntModuleCategory integerCoefficients (TopCat.ofHom
      (funFinOneHomeomorph : C(Fin 1 → AddCircle (1 : ℝ), AddCircle (1 : ℝ))) ≫
      TopCat.ofHom (zsmulMap (A 0 0)) ≫ TopCat.ofHom
      (funFinOneHomeomorph.symm : C(AddCircle (1 : ℝ), Fin 1 → AddCircle (1 : ℝ)))) 1 = _
  rw [singularHomologyMap_comp, singularHomologyMap_comp, singularHomologyMap_zsmulMap_one, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, ← singularHomologyMap_comp]
  have : TopCat.ofHom
      (funFinOneHomeomorph : C(Fin 1 → AddCircle (1 : ℝ), AddCircle (1 : ℝ))) ≫
      TopCat.ofHom
      (funFinOneHomeomorph.symm : C(AddCircle (1 : ℝ), Fin 1 → AddCircle (1 : ℝ))) =
        𝟙 (TopCat.of (Fin 1 → AddCircle (1 : ℝ))) := by
    ext y i
    change funFinOneHomeomorph.symm (funFinOneHomeomorph y) i = y i
    rw [Homeomorph.symm_apply_apply]
  rw [this, singularHomologyMap_id]

end

section

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap)

theorem OneTorusIntegralHomology.integralSingularHomology_map_linearTorusMap_fin_one (A : Matrix (Fin 1) (Fin 1) ℤ) :
    (integralSingularHomology 1).map (TopCat.ofHom (linearTorusMap (Fin 1) A)) = A 0 0 • 𝟙 (integralHomology (Fin 1 → AddCircle (1 : ℝ)) 1) :=
  singularHomologyMap_linearTorusMap_fin_one A

end

end CircleFirstHomology

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
