import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellularHomologyGenerators
set_option backward.isDefEq.respectTransparency false

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

def pointClass (Y : TopCat.{w}) (y : Y) : R ⟶ singularHomology C R Y 0 :=
  singularSimplexInclusion C R Y 0 (pointSimplex Y y) ≫ (singularChains C R Y).pOpcycles 0 ≫ (singularChains C R Y).isoHomologyι₀.inv

omit [Abelian C] [HasCoproducts C] in
lemma toSSet_map_pointSimplex {A B : TopCat.{w}} (f : A ⟶ B) (a : A) :
    (TopCat.toSSet.map f).app (op ⦋0⦌) (pointSimplex A a) = pointSimplex B (f a) := by
  apply SingularSimplex.Simplex.ext; ext p; rfl

@[reassoc]
theorem pointClass_comp_singularHomologyMap {Y Y' : TopCat.{w}} (f : Y ⟶ Y') (y : Y) :
    pointClass C R Y y ≫ singularHomologyMap C R f 0 = pointClass C R Y' (f y) := by
  have h := ChainComplex.isoHomologyι₀_inv_naturality (K := singularChains C R Y) (L := singularChains C R Y')
    (singularChainsMap C R f)
  rw [pointClass, pointClass, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ (singularChains C R Y).isoHomologyι₀.inv ≫ HomologicalComplex.homologyMap (singularChainsMap C R f) 0 = _
  rw [h, HomologicalComplex.p_opcyclesMap_assoc, simplexInclusion_singularChainsMap_f_assoc, toSSet_map_pointSimplex]

theorem pointClass_eq_of_joined (Y : TopCat.{w}) {y y' : Y} (h : Joined y y') :
    pointClass C R Y y = pointClass C R Y y' := by
  rw [pointClass, pointClass, ← Category.assoc, simplexInclusion_pointSimplex_pOpcycles_eq_of_joined C R Y h, Category.assoc]

theorem pointClass_eq_of_mk_eq (Y : TopCat.{w}) {y y' : Y}
    (h : (Quotient.mk (pathSetoid Y) y : ZerothHomotopy Y) = Quotient.mk (pathSetoid Y) y') :
    pointClass C R Y y = pointClass C R Y y' :=
  pointClass_eq_of_joined C R Y (Quotient.exact h)

theorem singularHomologyZeroIsoOfPathConnected_inv (Y : TopCat.{w}) [PathConnectedSpace Y] (y : Y) :
    (singularHomologyZeroIsoOfPathConnected C R Y).inv = pointClass C R Y y := by
  rw [singularHomologyZeroIsoOfPathConnected, Iso.trans_inv, pointClass_eq_of_joined C R Y (PathConnectedSpace.joined y (Classical.arbitrary Y)),
    pointClass, ← Category.assoc]
  rfl

theorem sigmaInclusion_homologyZeroIsoCoprodPathComponents_inv (Y : TopCat.{w}) (y : Y) :
    Sigma.ι (fun _ : ZerothHomotopy Y => R) (Quotient.mk (pathSetoid Y) y) ≫ (homologyZeroIsoCoprodPathComponents C R Y).inv =
      pointClass C R Y y := by
  rw [homologyZeroIsoCoprodPathComponents, Iso.trans_inv,
    pointClass_eq_of_mk_eq C R Y (Quotient.out_eq (Quotient.mk (pathSetoid Y) y)).symm, pointClass]
  change Sigma.ι (fun _ : ZerothHomotopy Y => R) _ ≫ (Sigma.desc fun c : ZerothHomotopy Y =>
    singularSimplexInclusion C R Y 0 (pointSimplex Y c.out) ≫ (singularChains C R Y).pOpcycles 0) ≫ _ = _
  rw [Sigma.ι_desc_assoc, Category.assoc]

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma relativeSingularHomologyOneIsoKernel_inv_comp_pairConnectingHom (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (A : Set Y) :
    (relativeSingularHomologyOneIsoKernel C R Y A).inv ≫ pairConnectingHom C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl =
      kernel.ι (singularHomologyMap C R (pairInclusion Y A) 0) := by
  haveI := mono_pairConnectingHom_one C R Y A
  exact IsLimit.conePointUniqueUpToIso_inv_comp
    (exact_pairConnectingHom_singularHomologyMap C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl).fIsKernel (limit.isLimit _)
    WalkingParallelPair.zero

lemma kernelHomologyMapZeroIsoOfTwoComponents_inv_comp_kernelInclusion {A X : TopCat.{0}} [PathConnectedSpace X] (f : A ⟶ X)
    (ε : ZerothHomotopy A ≃ Bool) :
    (kernelHomologyMapZeroIsoOfTwoComponents C R f ε).inv ≫ kernel.ι (singularHomologyMap C R f 0) =
      (Sigma.ι (fun _ : ZerothHomotopy A => R) (ε.symm true) - Sigma.ι (fun _ : ZerothHomotopy A => R) (ε.symm false)) ≫
        (homologyZeroIsoCoprodPathComponents C R A).inv := by
  rw [kernelHomologyMapZeroIsoOfTwoComponents, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Category.assoc, Category.assoc,
    Category.assoc, kernelIsoOfEq_inv_comp_ι, kernelIsIsoComp_inv, kernel.lift_ι, kernelCompMono_inv, kernel.lift_ι_assoc,
    kernelCodiagonalIso_inv_kernelInclusion_assoc, IsIso.inv_comp, IsIso.Iso.inv_hom, IsIso.Iso.inv_hom]
  change biprod.lift (𝟙 R) (-𝟙 R) ≫ biprod.desc (Sigma.ι (fun _ : ZerothHomotopy A => R) (ε.symm true))
    (Sigma.ι (fun _ : ZerothHomotopy A => R) (ε.symm false)) ≫ _ = _
  rw [biprod.lift_desc_assoc, Category.id_comp, Preadditive.neg_comp, Category.id_comp, sub_eq_add_neg]

theorem relativeSingularHomologyOneIsoOfTwoComponents_inv_comp_pairConnectingHom (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (A : Set Y)
    (ε : ZerothHomotopy ↥A ≃ Bool) (a₁ a₀ : ↥A) (h₁ : ε (Quotient.mk (pathSetoid ↥A) a₁) = true)
    (h₀ : ε (Quotient.mk (pathSetoid ↥A) a₀) = false) :
    (relativeSingularHomologyOneIsoOfTwoComponents C R Y A ε).inv ≫ pairConnectingHom C R (pairInclusion Y A) (subspaceInclusion_injective (TopCat.of Y) A) 1 0 rfl =
      pointClass C R (TopCat.of ↥A) a₁ - pointClass C R (TopCat.of ↥A) a₀ := by
  rw [relativeSingularHomologyOneIsoOfTwoComponents, Iso.trans_inv, Category.assoc, relativeSingularHomologyOneIsoKernel_inv_comp_pairConnectingHom,
    kernelHomologyMapZeroIsoOfTwoComponents_inv_comp_kernelInclusion, Preadditive.sub_comp,
    ← sigmaInclusion_homologyZeroIsoCoprodPathComponents_inv C R (TopCat.of ↥A) a₁, ← sigmaInclusion_homologyZeroIsoCoprodPathComponents_inv C R (TopCat.of ↥A) a₀]
  have e₁ : ε.symm true = Quotient.mk (pathSetoid ↥A) a₁ := by rw [← h₁, Equiv.symm_apply_apply]
  have e₀ : ε.symm false = Quotient.mk (pathSetoid ↥A) a₀ := by rw [← h₀, Equiv.symm_apply_apply]
  rw [e₁, e₀]

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def intervalBoundaryZero : ↥(Cube.boundary (Fin 1)) := ⟨fun _ => 0, 0, Or.inl rfl⟩

def intervalBoundaryOne : ↥(Cube.boundary (Fin 1)) := ⟨fun _ => 1, 0, Or.inr rfl⟩

@[simp] lemma intervalBoundaryZero_coe_apply (i : Fin 1) : ((intervalBoundaryZero.1 i : I) : ℝ) = 0 := rfl
@[simp] lemma intervalBoundaryOne_coe_apply (i : Fin 1) : ((intervalBoundaryOne.1 i : I) : ℝ) = 1 := rfl

lemma cubeFundamentalClass_one_eq :
    cubeFundamentalClass C R 1 = (relativeSingularHomologyOneIsoOfTwoComponents C R (I^ Fin 1) (Cube.boundary (Fin 1)) zerothHomotopyCubeBoundaryOneEquivBool).inv := rfl

omit C R in
lemma zerothHomotopyCubeBoundaryOneEquivBool_mk (x : ↥(Cube.boundary (Fin 1))) :
    zerothHomotopyCubeBoundaryOneEquivBool (Quotient.mk (pathSetoid _) x) =
      decide (cubeBoundaryHomeomorphUnitSphere 0 x = unitSphere.northPole 0) := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma singularHomologyMap_of_pair_eq {A B : TopCat.{0}} (f : A ⟶ B) (k : ℕ) : inclusionHomologyMap C R f k = singularHomologyMap C R f k := by
  have _h := @characteristicRelativeHomologyMap.eq_1.{v, u}
  rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
