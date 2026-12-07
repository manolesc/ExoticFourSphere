import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace SingularSimplex

variable (X : TopCat.{w})

abbrev Simplex (n : ℕ) : Type w := (TopCat.toSSet.obj X).obj (op ⦋n⦌)

variable {X}

abbrev Simplex.toContinuousMap {n : ℕ} (σ : Simplex X n) : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv X _ σ

abbrev Simplex.ofContinuousMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) : Simplex X n :=
  (TopCat.toSSetObjEquiv X (op ⦋n⦌)).symm f

@[simp] lemma Simplex.toContinuousMap_ofContinuousMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (Simplex.ofContinuousMap f).toContinuousMap = f := Equiv.apply_symm_apply _ _

@[simp] lemma Simplex.ofContinuousMap_toContinuousMap {n : ℕ} (σ : Simplex X n) :
    Simplex.ofContinuousMap σ.toContinuousMap = σ := Equiv.symm_apply_apply _ _

lemma Simplex.toContinuousMap_injective {n : ℕ} : Function.Injective (Simplex.toContinuousMap (X := X) (n := n)) :=
  (TopCat.toSSetObjEquiv X _).injective

@[ext] lemma Simplex.ext {n : ℕ} {σ τ : Simplex X n} (h : σ.toContinuousMap = τ.toContinuousMap) : σ = τ :=
  Simplex.toContinuousMap_injective h

lemma Simplex.toContinuousMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : Simplex X n)
    (p : stdSimplex ℝ (Fin (m + 1))) :
    Simplex.toContinuousMap ((TopCat.toSSet.obj X).map f.op σ) p = σ.toContinuousMap (stdSimplex.map f p) := by
  rfl

instance instSubsingletonStdSimplexZero : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

def Simplex.point (σ : Simplex X 0) : X := σ.toContinuousMap (stdSimplex.vertex 0)

variable (X) in
def pointSimplex (x : X) : Simplex X 0 := Simplex.ofContinuousMap (ContinuousMap.const _ x)

@[simp] lemma point_pointSimplex (x : X) : (pointSimplex X x).point = x := by
  simp [pointSimplex, Simplex.point]

@[simp] lemma pointSimplex_point (σ : Simplex X 0) : pointSimplex X σ.point = σ := by
  ext p
  obtain rfl : p = stdSimplex.vertex 0 := Subsingleton.elim _ _
  simp [pointSimplex, Simplex.point]

lemma Simplex.eq_pointSimplex_iff (σ : Simplex X 0) (x : X) : σ = pointSimplex X x ↔ σ.point = x := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

lemma Simplex.point_face (i : Fin 2) (σ : Simplex X 1) :
    Simplex.point ((TopCat.toSSet.obj X).δ i σ) = σ.toContinuousMap (stdSimplex.vertex (Fin.succAbove i 0)) := by
  simp only [Simplex.point, SimplicialObject.δ, Simplex.toContinuousMap_map]
  congr 1
  apply stdSimplex.ext
  change FunOnFinite.linearMap ℝ ℝ _ (Pi.single 0 1) = Pi.single _ 1
  rw [FunOnFinite.linearMap_piSingle]
  congr 1

def pathSimplex {x y : X} (γ : Path x y) : Simplex X 1 :=
  Simplex.ofContinuousMap (γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)

@[simp] lemma face_one_pathSimplex {x y : X} (γ : Path x y) :
    (TopCat.toSSet.obj X).δ 1 (pathSimplex γ) = pointSimplex X x := by
  rw [Simplex.eq_pointSimplex_iff, Simplex.point_face]
  have : Fin.succAbove (1 : Fin 2) 0 = 0 := rfl
  simp [pathSimplex, this]

@[simp] lemma face_zero_pathSimplex {x y : X} (γ : Path x y) :
    (TopCat.toSSet.obj X).δ 0 (pathSimplex γ) = pointSimplex X y := by
  rw [Simplex.eq_pointSimplex_iff, Simplex.point_face]
  have : Fin.succAbove (0 : Fin 2) 0 = 1 := rfl
  simp [pathSimplex, this]

end SingularSimplex

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w})

abbrev singularChains : ChainComplex C ℕ := ((singularChainComplexFunctor C).obj R).obj X

lemma singularChains_X (n : ℕ) :
    (singularChains C R X).X n = ∐ fun _ : Simplex X n => R := rfl

def singularSimplexInclusion (n : ℕ) (σ : Simplex X n) : R ⟶ (singularChains C R X).X n :=
  Sigma.ι (fun _ : Simplex X n => R) σ

variable {C R X} in
lemma singularChains_hom_ext {n : ℕ} {A : C} (f g : (singularChains C R X).X n ⟶ A)
    (h : ∀ σ : Simplex X n, singularSimplexInclusion C R X n σ ≫ f = singularSimplexInclusion C R X n σ ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun σ => h σ

def chainFaceMap (i : Fin 2) : (singularChains C R X).X 1 ⟶ (singularChains C R X).X 0 :=
  Sigma.map' ((TopCat.toSSet.obj X).δ i) (fun _ => 𝟙 R)

@[reassoc (attr := simp)]
lemma simplexInclusion_chainFaceMap (i : Fin 2) (σ : Simplex X 1) :
    singularSimplexInclusion C R X 1 σ ≫ chainFaceMap C R X i = singularSimplexInclusion C R X 0 ((TopCat.toSSet.obj X).δ i σ) :=
  (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

lemma singularChains_d_one_zero : (singularChains C R X).d 1 0 = chainFaceMap C R X 0 - chainFaceMap C R X 1 := by
  change (AlternatingFaceMapComplex.obj _).d 1 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg]
  rfl

@[reassoc]
lemma simplexInclusion_d_one_zero (σ : Simplex X 1) :
    singularSimplexInclusion C R X 1 σ ≫ (singularChains C R X).d 1 0 =
      singularSimplexInclusion C R X 0 ((TopCat.toSSet.obj X).δ 0 σ) - singularSimplexInclusion C R X 0 ((TopCat.toSSet.obj X).δ 1 σ) := by
  rw [singularChains_d_one_zero, Preadditive.comp_sub, simplexInclusion_chainFaceMap, simplexInclusion_chainFaceMap]

@[reassoc]
lemma simplexInclusion_pathSimplex_d {x y : X} (γ : Path x y) :
    singularSimplexInclusion C R X 1 (pathSimplex γ) ≫ (singularChains C R X).d 1 0 =
      singularSimplexInclusion C R X 0 (pointSimplex X y) - singularSimplexInclusion C R X 0 (pointSimplex X x) := by
  rw [simplexInclusion_d_one_zero, face_zero_pathSimplex, face_one_pathSimplex]

def augmentation : (singularChains C R X).X 0 ⟶ R :=
  Sigma.desc fun (_ : Simplex X 0) => 𝟙 R

@[reassoc (attr := simp)]
lemma simplexInclusion_augmentation (σ : Simplex X 0) :
    singularSimplexInclusion C R X 0 σ ≫ augmentation C R X = 𝟙 R :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma d_augmentation : (singularChains C R X).d 1 0 ≫ augmentation C R X = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [simplexInclusion_d_one_zero_assoc, Preadditive.sub_comp, simplexInclusion_augmentation, simplexInclusion_augmentation,
    sub_self, comp_zero]

end

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] (R : C) (X : TopCat.{w})

abbrev singularHomology (n : ℕ) : C := ((singularHomologyFunctor C n).obj R).obj X

lemma singularHomology_eq (n : ℕ) : singularHomology C R X n = (singularChains C R X).homology n := rfl

lemma simplexInclusion_pOpcycles_eq [PathConnectedSpace X] (σ τ : Simplex X 0) :
    singularSimplexInclusion C R X 0 σ ≫ (singularChains C R X).pOpcycles 0 =
      singularSimplexInclusion C R X 0 τ ≫ (singularChains C R X).pOpcycles 0 := by
  have h := (simplexInclusion_pathSimplex_d C R X (PathConnectedSpace.somePath σ.point τ.point)) =≫
    (singularChains C R X).pOpcycles 0
  rw [Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero, Preadditive.sub_comp,
    pointSimplex_point, pointSimplex_point] at h
  exact (sub_eq_zero.mp h.symm).symm

def opcyclesZeroIso [PathConnectedSpace X] (x₀ : X) :
    (singularChains C R X).opcycles 0 ≅ R where
  hom := (singularChains C R X).descOpcycles (augmentation C R X) 1 (by simp) (d_augmentation C R X)
  inv := singularSimplexInclusion C R X 0 (pointSimplex X x₀) ≫ (singularChains C R X).pOpcycles 0
  hom_inv_id := by
    rw [← cancel_epi ((singularChains C R X).pOpcycles 0),
      HomologicalComplex.p_descOpcycles_assoc, Category.comp_id]
    apply singularChains_hom_ext
    intro σ
    rw [simplexInclusion_augmentation_assoc]
    exact simplexInclusion_pOpcycles_eq C R X _ σ
  inv_hom_id := by
    rw [Category.assoc, HomologicalComplex.p_descOpcycles, simplexInclusion_augmentation]

def singularHomologyZeroIsoOfPathConnected [PathConnectedSpace X] : singularHomology C R X 0 ≅ R :=
  (singularChains C R X).isoHomologyι₀ ≪≫ opcyclesZeroIso C R X (Classical.arbitrary X)

end

section

theorem nonempty_singularHomologyZero_iso_int (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≅ ModuleCat.of ℤ ℤ) :=
  ⟨singularHomologyZeroIsoOfPathConnected (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of X)⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
