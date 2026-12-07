import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.PairExactSequence
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Subfunctor.Image
set_option backward.isDefEq.respectTransparency false

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (X : TopCat.{w}) {ι : Type*} (U : ι → Set X)

omit U in
lemma toSSetObjEquiv_map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (σ : (TopCat.toSSet.obj X).obj Δ) (p : stdSimplex ℝ (Fin (Δ'.unop.len + 1))) :
    TopCat.toSSetObjEquiv X Δ' ((TopCat.toSSet.obj X).map f σ) p =
      TopCat.toSSetObjEquiv X Δ σ (stdSimplex.map f.unop p) := rfl

def smallSubcomplex : (TopCat.toSSet.obj X).Subcomplex where
  obj Δ := {σ | ∃ j, Set.range (TopCat.toSSetObjEquiv X Δ σ) ⊆ U j}
  map f := by
    rintro σ ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hj ⟨stdSimplex.map f.unop p, rfl⟩

abbrev smallSimplicialSet : SSet.{w} := (smallSubcomplex X U).toSSet

abbrev smallSimplicialSetInclusion : smallSimplicialSet X U ⟶ TopCat.toSSet.obj X := (smallSubcomplex X U).ι

variable {X U} in
lemma mem_smallSubcomplex_iff {n : ℕ} (σ : Simplex X n) :
    σ ∈ (smallSubcomplex X U).obj (op ⦋n⦌) ↔ ∃ j, Set.range σ.toContinuousMap ⊆ U j := Iff.rfl

instance instMonoSmallSimplicialSetInclusion : Mono (smallSimplicialSetInclusion X U) := inferInstance

variable {X U} in
@[simp] lemma smallSimplicialSetInclusion_app_apply {Δ : SimplexCategoryᵒᵖ} (s : (smallSimplicialSet X U).obj Δ) :
    (smallSimplicialSetInclusion X U).app Δ s = s.val := rfl

end

namespace SingularSimplex

variable {X : TopCat.{w}} (A : Set X) {n : ℕ}

abbrev Simplex.ofSubspace (σ : Simplex (TopCat.of A) n) : Simplex X n :=
  (TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) σ

@[simp] lemma Simplex.toContinuousMap_ofSubspace_apply (σ : Simplex (TopCat.of A) n)
    (p : stdSimplex ℝ (Fin (n + 1))) : (Simplex.ofSubspace A σ).toContinuousMap p = (σ.toContinuousMap p : X) := rfl

lemma Simplex.range_ofSubspace_subset (σ : Simplex (TopCat.of A) n) :
    Set.range (Simplex.ofSubspace A σ).toContinuousMap ⊆ A := by
  rintro _ ⟨p, rfl⟩
  exact (σ.toContinuousMap p).prop

lemma Simplex.ofSubspace_injective : Function.Injective (Simplex.ofSubspace (n := n) A) :=
  toSSet_map_app_injective_of_injective (subspaceInclusion_injective X A) n

variable {A} in
def Simplex.toSubspace (τ : Simplex X n) (h : Set.range τ.toContinuousMap ⊆ A) : Simplex (TopCat.of A) n :=
  Simplex.ofContinuousMap ⟨Set.codRestrict τ.toContinuousMap A fun p => h ⟨p, rfl⟩,
    τ.toContinuousMap.continuous.codRestrict _⟩

@[simp] lemma Simplex.coe_toContinuousMap_toSubspace_apply (τ : Simplex X n) (h : Set.range τ.toContinuousMap ⊆ A)
    (p : stdSimplex ℝ (Fin (n + 1))) : ((Simplex.toSubspace τ h).toContinuousMap p : X) = τ.toContinuousMap p := by
  rw [Simplex.toSubspace, Simplex.toContinuousMap_ofContinuousMap]
  rfl

@[simp] lemma Simplex.ofSubspace_toSubspace (τ : Simplex X n) (h : Set.range τ.toContinuousMap ⊆ A) :
    Simplex.ofSubspace A (Simplex.toSubspace τ h) = τ := by
  ext p
  exact Simplex.coe_toContinuousMap_toSubspace_apply A τ h p

@[simp] lemma Simplex.toSubspace_ofSubspace (σ : Simplex (TopCat.of A) n)
    (h : Set.range (Simplex.ofSubspace A σ).toContinuousMap ⊆ A) : Simplex.toSubspace (Simplex.ofSubspace A σ) h = σ :=
  Simplex.ofSubspace_injective A (by simp)

end SingularSimplex

abbrev subspaceInclusionOfSubset {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

@[reassoc (attr := simp)] lemma subspaceInclusionOfSubset_subspaceInclusion {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B) :
    subspaceInclusionOfSubset h ≫ subspaceInclusion X B = subspaceInclusion X A := rfl

lemma SingularSimplex.Simplex.ofSubspace_map_subspaceInclusionOfSubset {X : TopCat.{w}} {A B : Set X} (h : A ⊆ B) {n : ℕ}
    (σ : Simplex (TopCat.of A) n) :
    Simplex.ofSubspace B ((TopCat.toSSet.map (subspaceInclusionOfSubset h)).app (op ⦋n⦌) σ) = Simplex.ofSubspace A σ := by
  rfl

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

@[reassoc]
lemma sigmaInclusion_singularChainComplexFunctor_map_f {S T : SSet.{w}} (φ : S ⟶ T) (n : ℕ)
    (s : S.obj (op ⦋n⦌)) :
    Sigma.ι (fun _ : S.obj (op ⦋n⦌) => R) s ≫
        ((((SSet.singularChainComplexFunctor C).obj R).map φ).f n :
          (∐ fun _ : S.obj (op ⦋n⦌) => R) ⟶ ∐ fun _ : T.obj (op ⦋n⦌) => R) =
      Sigma.ι (fun _ : T.obj (op ⦋n⦌) => R) (φ.app (op ⦋n⦌) s) :=
  (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

variable (X : TopCat.{w}) {ι : Type*} (U : ι → Set X)

lemma singularChains_eq_singularChainComplex :
    singularChains C R X =
      ((SSet.singularChainComplexFunctor C).obj R).obj (TopCat.toSSet.obj X) := rfl

abbrev smallChains : ChainComplex C ℕ :=
  ((SSet.singularChainComplexFunctor C).obj R).obj (smallSimplicialSet X U)

abbrev smallChainsInclusion : smallChains C R X U ⟶ singularChains C R X :=
  ((SSet.singularChainComplexFunctor C).obj R).map (smallSimplicialSetInclusion X U)

lemma smallChains_X (n : ℕ) :
    (smallChains C R X U).X n = ∐ fun _ : (smallSimplicialSet X U).obj (op ⦋n⦌) => R := rfl

def smallSimplexInclusion (n : ℕ) (s : (smallSimplicialSet X U).obj (op ⦋n⦌)) : R ⟶ (smallChains C R X U).X n :=
  Sigma.ι (fun _ : (smallSimplicialSet X U).obj (op ⦋n⦌) => R) s

variable {C R X U} in
lemma smallChains_hom_ext {n : ℕ} {A : C} (f g : (smallChains C R X U).X n ⟶ A)
    (h : ∀ s, smallSimplexInclusion C R X U n s ≫ f = smallSimplexInclusion C R X U n s ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun s => h s

@[reassoc (attr := simp)]
lemma smallSimplexInclusion_smallChainsInclusion_f (n : ℕ) (s : (smallSimplicialSet X U).obj (op ⦋n⦌)) :
    smallSimplexInclusion C R X U n s ≫ (smallChainsInclusion C R X U).f n = singularSimplexInclusion C R X n s.val :=
  sigmaInclusion_singularChainComplexFunctor_map_f C R _ n s

def subspaceToSmallSimplicialSet (A : Set X) (hA : ∃ j, A ⊆ U j) :
    TopCat.toSSet.obj (TopCat.of A) ⟶ smallSimplicialSet X U :=
  Subfunctor.lift (TopCat.toSSet.map (subspaceInclusion X A)) (by
    obtain ⟨j, hj⟩ := hA
    rintro Δ _ ⟨τ, rfl⟩
    refine ⟨j, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hj (TopCat.toSSetObjEquiv _ Δ τ p).prop)

@[reassoc (attr := simp)]
lemma subspaceToSmallSimplicialSet_smallSimplicialSetInclusion (A : Set X) (hA : ∃ j, A ⊆ U j) :
    subspaceToSmallSimplicialSet X U A hA ≫ smallSimplicialSetInclusion X U = TopCat.toSSet.map (subspaceInclusion X A) := rfl

@[simp] lemma subspaceToSmallSimplicialSet_app_val (A : Set X) (hA : ∃ j, A ⊆ U j) {n : ℕ}
    (σ : Simplex (TopCat.of A) n) :
    ((subspaceToSmallSimplicialSet X U A hA).app (op ⦋n⦌) σ).val = Simplex.ofSubspace A σ := rfl

@[reassoc (attr := simp)]
lemma toSSet_map_subspaceInclusionOfSubset_subspaceToSmallSimplicialSet {A B : Set X} (h : A ⊆ B)
    (hA : ∃ j, A ⊆ U j) (hB : ∃ j, B ⊆ U j) :
    TopCat.toSSet.map (subspaceInclusionOfSubset h) ≫ subspaceToSmallSimplicialSet X U B hB =
      subspaceToSmallSimplicialSet X U A hA := by
  rw [← cancel_mono (smallSimplicialSetInclusion X U), Category.assoc, subspaceToSmallSimplicialSet_smallSimplicialSetInclusion,
    subspaceToSmallSimplicialSet_smallSimplicialSetInclusion, ← Functor.map_comp]
  rfl

abbrev subspaceToSmallChains (A : Set X) (hA : ∃ j, A ⊆ U j) :
    singularChains C R (TopCat.of A) ⟶ smallChains C R X U :=
  ((SSet.singularChainComplexFunctor C).obj R).map (subspaceToSmallSimplicialSet X U A hA)

@[reassoc (attr := simp)]
lemma subspaceToSmallChains_smallChainsInclusion (A : Set X) (hA : ∃ j, A ⊆ U j) :
    subspaceToSmallChains C R X U A hA ≫ smallChainsInclusion C R X U =
      singularChainsMap C R (subspaceInclusion X A) := by
  change _ = ((SSet.singularChainComplexFunctor C).obj R).map
    (TopCat.toSSet.map (subspaceInclusion X A))
  rw [← subspaceToSmallSimplicialSet_smallSimplicialSetInclusion X U A hA, Functor.map_comp]

@[reassoc (attr := simp)]
lemma singularChainsMap_subspaceInclusionOfSubset_subspaceToSmallChains {A B : Set X} (h : A ⊆ B)
    (hA : ∃ j, A ⊆ U j) (hB : ∃ j, B ⊆ U j) :
    singularChainsMap C R (subspaceInclusionOfSubset h) ≫ subspaceToSmallChains C R X U B hB =
      subspaceToSmallChains C R X U A hA := by
  change ((SSet.singularChainComplexFunctor C).obj R).map
    (TopCat.toSSet.map (subspaceInclusionOfSubset h)) ≫ _ = _
  rw [← Functor.map_comp, toSSet_map_subspaceInclusionOfSubset_subspaceToSmallSimplicialSet]

@[reassoc (attr := simp)]
lemma simplexInclusion_subspaceToSmallChains_f (A : Set X) (hA : ∃ j, A ⊆ U j) (n : ℕ)
    (σ : Simplex (TopCat.of A) n) :
    singularSimplexInclusion C R (TopCat.of A) n σ ≫ (subspaceToSmallChains C R X U A hA).f n =
      smallSimplexInclusion C R X U n ((subspaceToSmallSimplicialSet X U A hA).app (op ⦋n⦌) σ) :=
  sigmaInclusion_singularChainComplexFunctor_map_f C R _ n σ

end

section

variable {X : TopCat.{w}} (U V : Set X)

abbrev pairCover : Fin 2 → Set X := ![U, V]

@[simp] lemma pairCover_zero : pairCover U V 0 = U := rfl
@[simp] lemma pairCover_one : pairCover U V 1 = V := rfl

lemma exists_subset_pairCover_left : ∃ j, U ⊆ pairCover U V j := ⟨0, subset_rfl⟩
lemma exists_subset_pairCover_right : ∃ j, V ⊆ pairCover U V j := ⟨1, subset_rfl⟩
lemma exists_inter_subset_pairCover : ∃ j, U ∩ V ⊆ pairCover U V j := ⟨0, Set.inter_subset_left⟩

variable {U V} in
lemma mem_smallSubcomplex_pairCover_iff {n : ℕ} (σ : Simplex X n) :
    σ ∈ (smallSubcomplex X (pairCover U V)).obj (op ⦋n⦌) ↔
      Set.range σ.toContinuousMap ⊆ U ∨ Set.range σ.toContinuousMap ⊆ V := by
  rw [mem_smallSubcomplex_iff, Fin.exists_fin_two]
  rfl

namespace SingularSimplex

variable {U V} {n : ℕ}

lemma Simplex.range_subset_right_of_not_subset_left (s : (smallSimplicialSet X (pairCover U V)).obj (op ⦋n⦌))
    (h : ¬ Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ U) :
    Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ V :=
  ((mem_smallSubcomplex_pairCover_iff s.val).mp s.prop).resolve_left h

lemma Simplex.map_subspaceInclusionOfSubset_toSubspace {A B : Set X} (hAB : A ⊆ B) (τ : Simplex X n)
    (h : Set.range τ.toContinuousMap ⊆ A) :
    (TopCat.toSSet.map (subspaceInclusionOfSubset hAB)).app (op ⦋n⦌) (Simplex.toSubspace τ h) =
      Simplex.toSubspace τ (h.trans hAB) :=
  Simplex.ofSubspace_injective B (by
    rw [Simplex.ofSubspace_map_subspaceInclusionOfSubset, Simplex.ofSubspace_toSubspace, Simplex.ofSubspace_toSubspace])

lemma Simplex.exists_map_inter_eq_of_range_ofSubspace_subset (τ : Simplex (TopCat.of V) n)
    (h : Set.range (Simplex.ofSubspace V τ).toContinuousMap ⊆ U) :
    ∃ σ : Simplex (TopCat.of ↥(U ∩ V)) n,
      (TopCat.toSSet.map (subspaceInclusionOfSubset Set.inter_subset_right)).app (op ⦋n⦌) σ = τ :=
  ⟨Simplex.toSubspace (Simplex.ofSubspace V τ) (Set.subset_inter h (Simplex.range_ofSubspace_subset V τ)), by
    rw [Simplex.map_subspaceInclusionOfSubset_toSubspace, Simplex.toSubspace_ofSubspace]⟩

lemma Simplex.range_ofSubspace_map_inter_subset_left (σ : Simplex (TopCat.of ↥(U ∩ V)) n) :
    Set.range (Simplex.ofSubspace V
      ((TopCat.toSSet.map (subspaceInclusionOfSubset Set.inter_subset_right)).app (op ⦋n⦌) σ)).toContinuousMap ⊆ U := by
  rw [Simplex.ofSubspace_map_subspaceInclusionOfSubset]
  exact (Simplex.range_ofSubspace_subset _ σ).trans Set.inter_subset_left

end SingularSimplex

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (U V : Set X)

abbrev subspaceChains (A : Set X) : ChainComplex C ℕ := singularChains C R (TopCat.of A)

variable {C R} in
omit [HasCoproducts C] in
@[reassoc]
lemma simplexInclusion_sigmaDesc [HasCoproducts.{w} C] {Y : TopCat.{w}} {n : ℕ} {A : C}
    (p : Simplex Y n → (R ⟶ A)) (σ : Simplex Y n) :
    singularSimplexInclusion C R Y n σ ≫ Sigma.desc p = p σ :=
  Sigma.ι_desc _ _

variable {C R} in
omit [HasCoproducts C] in
@[reassoc]
lemma smallSimplexInclusion_sigmaDesc [HasCoproducts.{w} C] {ι' : Type*} {U' : ι' → Set X} {n : ℕ}
    {A : C} (p : (smallSimplicialSet X U').obj (op ⦋n⦌) → (R ⟶ A)) (s : (smallSimplicialSet X U').obj (op ⦋n⦌)) :
    smallSimplexInclusion C R X U' n s ≫ Sigma.desc p = p s :=
  Sigma.ι_desc _ _

def interChainsToBiprod :
    subspaceChains C R (U ∩ V) ⟶ subspaceChains C R U ⊞ subspaceChains C R V :=
  biprod.lift (singularChainsMap C R (subspaceInclusionOfSubset Set.inter_subset_left))
    (-singularChainsMap C R (subspaceInclusionOfSubset Set.inter_subset_right))

def biprodChainsToSmallChains :
    subspaceChains C R U ⊞ subspaceChains C R V ⟶ smallChains C R X (pairCover U V) :=
  biprod.desc (subspaceToSmallChains C R X (pairCover U V) U (exists_subset_pairCover_left U V))
    (subspaceToSmallChains C R X (pairCover U V) V (exists_subset_pairCover_right U V))

@[reassoc (attr := simp)]
lemma interChainsToBiprod_biprodChainsToSmallChains : interChainsToBiprod C R U V ≫ biprodChainsToSmallChains C R U V = 0 := by
  simp [interChainsToBiprod, biprodChainsToSmallChains]

def coverChainsShortComplex : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (interChainsToBiprod C R U V) (biprodChainsToSmallChains C R U V) (interChainsToBiprod_biprodChainsToSmallChains C R U V)

variable {U V}

lemma simplexInclusion_interChainsToBiprod_f (n : ℕ) (σ : Simplex (TopCat.of ↥(U ∩ V)) n) :
    singularSimplexInclusion C R _ n σ ≫ (interChainsToBiprod C R U V).f n =
      singularSimplexInclusion C R (TopCat.of U) n
          ((TopCat.toSSet.map (subspaceInclusionOfSubset Set.inter_subset_left)).app (op ⦋n⦌) σ) ≫
          (biprod.inl : subspaceChains C R U ⟶ _).f n -
        singularSimplexInclusion C R (TopCat.of V) n
          ((TopCat.toSSet.map (subspaceInclusionOfSubset Set.inter_subset_right)).app (op ⦋n⦌) σ) ≫
          (biprod.inr : subspaceChains C R V ⟶ _).f n := by
  simp [interChainsToBiprod, biprod.lift_eq, sub_eq_add_neg]

def coverChainsSection (n : ℕ) :
    (smallChains C R X (pairCover U V)).X n ⟶ (subspaceChains C R U ⊞ subspaceChains C R V).X n :=
  Sigma.desc fun s => by
    classical
    exact
      if h : Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ U then
        singularSimplexInclusion C R (TopCat.of U) n (Simplex.toSubspace s.val h) ≫
          (biprod.inl : subspaceChains C R U ⟶ _).f n
      else
        singularSimplexInclusion C R (TopCat.of V) n
            (Simplex.toSubspace s.val (Simplex.range_subset_right_of_not_subset_left s h)) ≫
          (biprod.inr : subspaceChains C R V ⟶ _).f n

@[reassoc]
lemma smallSimplexInclusion_coverChainsSection_of_subset (n : ℕ) (s : (smallSimplicialSet X (pairCover U V)).obj (op ⦋n⦌))
    (h : Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ U) :
    smallSimplexInclusion C R X _ n s ≫ coverChainsSection C R n =
      singularSimplexInclusion C R (TopCat.of U) n (Simplex.toSubspace s.val h) ≫
        (biprod.inl : subspaceChains C R U ⟶ _).f n := by
  rw [coverChainsSection, smallSimplexInclusion_sigmaDesc, dif_pos h]

@[reassoc]
lemma smallSimplexInclusion_coverChainsSection_of_not_subset (n : ℕ) (s : (smallSimplicialSet X (pairCover U V)).obj (op ⦋n⦌))
    (h : ¬ Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ U) :
    smallSimplexInclusion C R X _ n s ≫ coverChainsSection C R n =
      singularSimplexInclusion C R (TopCat.of V) n (Simplex.toSubspace s.val (Simplex.range_subset_right_of_not_subset_left s h)) ≫
        (biprod.inr : subspaceChains C R V ⟶ _).f n := by
  rw [coverChainsSection, smallSimplexInclusion_sigmaDesc, dif_neg h]

lemma coverChainsSection_apply_left (n : ℕ) (σ : Simplex (TopCat.of U) n) :
    smallSimplexInclusion C R X _ n ((subspaceToSmallSimplicialSet X (pairCover U V) U (exists_subset_pairCover_left U V)).app _ σ) ≫
        coverChainsSection C R n =
      singularSimplexInclusion C R (TopCat.of U) n σ ≫ (biprod.inl : subspaceChains C R U ⟶ _).f n := by
  have h : Set.range (Simplex.toContinuousMap (n := n)
      ((subspaceToSmallSimplicialSet X (pairCover U V) U (exists_subset_pairCover_left U V)).app (op ⦋n⦌) σ).val) ⊆ U :=
    Simplex.range_ofSubspace_subset U σ
  rw [smallSimplexInclusion_coverChainsSection_of_subset C R n _ h,
    show Simplex.toSubspace _ h = σ from Simplex.toSubspace_ofSubspace U σ h]

lemma coverChainsSection_apply_right (n : ℕ) (τ : Simplex (TopCat.of V) n)
    (h : ¬ Set.range (Simplex.ofSubspace V τ).toContinuousMap ⊆ U) :
    smallSimplexInclusion C R X _ n ((subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app _ τ) ≫
        coverChainsSection C R n =
      singularSimplexInclusion C R (TopCat.of V) n τ ≫ (biprod.inr : subspaceChains C R V ⟶ _).f n := by
  have h' : ¬ Set.range (Simplex.toContinuousMap (n := n)
      ((subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app (op ⦋n⦌) τ).val) ⊆ U := h
  rw [smallSimplexInclusion_coverChainsSection_of_not_subset C R n _ h',
    show Simplex.toSubspace ((subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app
        (op ⦋n⦌) τ).val (Simplex.range_subset_right_of_not_subset_left _ h') = τ from
      Simplex.toSubspace_ofSubspace V τ _]

lemma coverChainsSection_apply_right_of_subset_left (n : ℕ) (τ : Simplex (TopCat.of V) n)
    (h : Set.range (Simplex.ofSubspace V τ).toContinuousMap ⊆ U) :
    smallSimplexInclusion C R X _ n ((subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app _ τ) ≫
        coverChainsSection C R n =
      singularSimplexInclusion C R (TopCat.of U) n (Simplex.toSubspace (Simplex.ofSubspace V τ) h) ≫
        (biprod.inl : subspaceChains C R U ⟶ _).f n := by
  have h' : Set.range (Simplex.toContinuousMap (n := n)
      ((subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app (op ⦋n⦌) τ).val) ⊆ U := h
  rw [smallSimplexInclusion_coverChainsSection_of_subset C R n _ h']
  rfl

def coverChainsRetraction (n : ℕ) :
    (subspaceChains C R U ⊞ subspaceChains C R V).X n ⟶ (subspaceChains C R (U ∩ V)).X n :=
  -((biprod.snd : _ ⟶ subspaceChains C R V).f n ≫
    singularChainsMapRetraction C R
      (i := subspaceInclusionOfSubset (Set.inter_subset_right : U ∩ V ⊆ V))
      (Set.inclusion_injective Set.inter_subset_right) n)

def coverChainsSplitting (n : ℕ) :
    ((coverChainsShortComplex C R U V).map (HomologicalComplex.eval C _ n)).Splitting where
  r := coverChainsRetraction C R n
  s := coverChainsSection C R n
  f_r := by
    change (interChainsToBiprod C R U V).f n ≫ coverChainsRetraction C R n = 𝟙 _
    simp [interChainsToBiprod, coverChainsRetraction]
  s_g := by
    change coverChainsSection C R n ≫ (biprodChainsToSmallChains C R U V).f n = 𝟙 _
    apply smallChains_hom_ext
    intro s
    rw [Category.comp_id]
    by_cases h : Set.range (Simplex.toContinuousMap (n := n) s.val) ⊆ U
    · rw [smallSimplexInclusion_coverChainsSection_of_subset_assoc C R n s h, biprodChainsToSmallChains,
        HomologicalComplex.biprod_inl_desc_f, simplexInclusion_subspaceToSmallChains_f,
        show (subspaceToSmallSimplicialSet X (pairCover U V) U (exists_subset_pairCover_left U V)).app _
          (Simplex.toSubspace _ h) = s from Subtype.ext (Simplex.ofSubspace_toSubspace U _ h)]
    · rw [smallSimplexInclusion_coverChainsSection_of_not_subset_assoc C R n s h, biprodChainsToSmallChains,
        HomologicalComplex.biprod_inr_desc_f, simplexInclusion_subspaceToSmallChains_f,
        show (subspaceToSmallSimplicialSet X (pairCover U V) V (exists_subset_pairCover_right U V)).app _
          (Simplex.toSubspace _ (Simplex.range_subset_right_of_not_subset_left s h)) = s from
            Subtype.ext (Simplex.ofSubspace_toSubspace V _ _)]
  id := by
    change coverChainsRetraction C R n ≫ (interChainsToBiprod C R U V).f n +
      (biprodChainsToSmallChains C R U V).f n ≫ coverChainsSection C R n = 𝟙 _
    apply HomologicalComplex.biprodX_ext_from
    · rw [Preadditive.comp_add, Category.comp_id, coverChainsRetraction, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        HomologicalComplex.biprod_inl_snd_f_assoc, zero_comp, neg_zero, zero_add, biprodChainsToSmallChains,
        HomologicalComplex.biprod_inl_desc_f_assoc]
      apply singularChains_hom_ext
      intro σ
      rw [simplexInclusion_subspaceToSmallChains_f_assoc, coverChainsSection_apply_left]
    · rw [Preadditive.comp_add, Category.comp_id, coverChainsRetraction, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.assoc,
        HomologicalComplex.biprod_inr_snd_f_assoc, biprodChainsToSmallChains,
        HomologicalComplex.biprod_inr_desc_f_assoc]
      apply singularChains_hom_ext
      intro τ
      rw [Preadditive.comp_add, Preadditive.comp_neg, simplexInclusion_subspaceToSmallChains_f_assoc]
      by_cases h : Set.range (Simplex.ofSubspace V τ).toContinuousMap ⊆ U
      · obtain ⟨σ, rfl⟩ := Simplex.exists_map_inter_eq_of_range_ofSubspace_subset τ h
        rw [coverChainsSection_apply_right_of_subset_left C R n _ h, ← simplexInclusion_singularChainsMap_f_assoc,
          singularChainsMap_f_singularChainsMapRetraction_assoc, simplexInclusion_interChainsToBiprod_f,
          show Simplex.toSubspace _ h = (TopCat.toSSet.map (subspaceInclusionOfSubset Set.inter_subset_left)).app
              (op ⦋n⦌) σ from Simplex.ofSubspace_injective U (by
            rw [Simplex.ofSubspace_toSubspace, Simplex.ofSubspace_map_subspaceInclusionOfSubset,
              Simplex.ofSubspace_map_subspaceInclusionOfSubset])]
        abel
      · rw [coverChainsSection_apply_right C R n τ h, ← Category.assoc (singularSimplexInclusion C R _ n τ),
          simplexInclusion_singularChainsMapRetraction, dif_neg,
          zero_comp, neg_zero, zero_add]
        rintro ⟨σ, rfl⟩
        exact h (Simplex.range_ofSubspace_map_inter_subset_left σ)

variable (U V) in
theorem coverChainsShortComplex_shortExact : (coverChainsShortComplex C R U V).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (coverChainsSplitting C R (U := U) (V := V) n).shortExact

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (U V : Set X)

instance instPreservesBinaryBiproductsHomologyFunctor (n : ℕ) :
    PreservesBinaryBiproducts (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

omit [HasCoproducts C] in
lemma down_rel_of_add_one_eq {n m : ℕ} (h : m + 1 = n) : (ComplexShape.down ℕ).Rel n m := by
  simpa [ComplexShape.down_Rel] using h

abbrev smallHomology (n : ℕ) : C := (smallChains C R X (pairCover U V)).homology n

abbrev interHomologyToBiprod (n : ℕ) :
    singularHomology C R (TopCat.of ↥(U ∩ V)) n ⟶ singularHomology C R (TopCat.of U) n ⊞ singularHomology C R (TopCat.of V) n :=
  biprod.lift
    (HomologicalComplex.homologyMap
      (singularChainsMap C R (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U))) n)
    (-HomologicalComplex.homologyMap
      (singularChainsMap C R (subspaceInclusionOfSubset (Set.inter_subset_right : U ∩ V ⊆ V))) n)

abbrev biprodHomologyToSmallHomology (n : ℕ) :
    singularHomology C R (TopCat.of U) n ⊞ singularHomology C R (TopCat.of V) n ⟶ smallHomology C R U V n :=
  biprod.desc
    (HomologicalComplex.homologyMap
      (subspaceToSmallChains C R X (pairCover U V) U (exists_subset_pairCover_left U V)) n)
    (HomologicalComplex.homologyMap
      (subspaceToSmallChains C R X (pairCover U V) V (exists_subset_pairCover_right U V)) n)

abbrev smallHomologyConnectingHom (n m : ℕ) (h : m + 1 = n) : smallHomology C R U V n ⟶ singularHomology C R (TopCat.of ↥(U ∩ V)) m :=
  (coverChainsShortComplex_shortExact C R U V).δ n m (down_rel_of_add_one_eq h)

def homologyBiprodIso (n : ℕ) :
    (subspaceChains C R U ⊞ subspaceChains C R V).homology n ≅
      singularHomology C R (TopCat.of U) n ⊞ singularHomology C R (TopCat.of V) n :=
  (HomologicalComplex.homologyFunctor C _ n).mapBiprod _ _

@[reassoc]
lemma homologyMap_interChainsToBiprod (n : ℕ) :
    HomologicalComplex.homologyMap (interChainsToBiprod C R U V) n ≫ (homologyBiprodIso C R U V n).hom =
      interHomologyToBiprod C R U V n := by
  have := biprod.map_lift_mapBiprod (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n)
    (f := singularChainsMap C R (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U)))
    (g := -singularChainsMap C R (subspaceInclusionOfSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
  rw [Functor.map_neg] at this
  exact this

@[reassoc]
lemma homologyBiprodIso_hom_biprodHomologyToSmallHomology (n : ℕ) :
    (homologyBiprodIso C R U V n).hom ≫ biprodHomologyToSmallHomology C R U V n =
      HomologicalComplex.homologyMap (biprodChainsToSmallChains C R U V) n :=
  biprod.mapBiprod_hom_desc (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n)
    (f := subspaceToSmallChains C R X (pairCover U V) U (exists_subset_pairCover_left U V))
    (g := subspaceToSmallChains C R X (pairCover U V) V (exists_subset_pairCover_right U V))

@[reassoc]
lemma interHomologyToBiprod_biprodHomologyToSmallHomology (n : ℕ) : interHomologyToBiprod C R U V n ≫ biprodHomologyToSmallHomology C R U V n = 0 := by
  rw [← homologyMap_interChainsToBiprod]
  erw [Category.assoc, homologyBiprodIso_hom_biprodHomologyToSmallHomology, ← HomologicalComplex.homologyMap_comp,
    interChainsToBiprod_biprodChainsToSmallChains, HomologicalComplex.homologyMap_zero]

lemma biprodHomologyToSmallHomology_smallHomologyConnectingHom (n m : ℕ) (h : m + 1 = n) :
    biprodHomologyToSmallHomology C R U V n ≫ smallHomologyConnectingHom C R U V n m h = 0 := by
  rw [← cancel_epi (homologyBiprodIso C R U V n).hom, comp_zero,
    homologyBiprodIso_hom_biprodHomologyToSmallHomology_assoc]
  exact (coverChainsShortComplex_shortExact C R U V).comp_δ n m _

lemma smallHomologyConnectingHom_interHomologyToBiprod (n m : ℕ) (h : m + 1 = n) :
    smallHomologyConnectingHom C R U V n m h ≫ interHomologyToBiprod C R U V m = 0 := by
  have h₁ : smallHomologyConnectingHom C R U V n m h ≫ HomologicalComplex.homologyMap (interChainsToBiprod C R U V) m = 0 :=
    (coverChainsShortComplex_shortExact C R U V).δ_comp n m _
  rw [← homologyMap_interChainsToBiprod]
  erw [reassoc_of% h₁, zero_comp]

theorem smallHomology_exact_at_biprod (n : ℕ) :
    (ShortComplex.mk (interHomologyToBiprod C R U V n) (biprodHomologyToSmallHomology C R U V n) (interHomologyToBiprod_biprodHomologyToSmallHomology C R U V n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((coverChainsShortComplex_shortExact C R U V).homology_exact₂ n)
  exact ShortComplex.isoMk (Iso.refl _) (homologyBiprodIso C R U V n) (Iso.refl _)
    (show 𝟙 _ ≫ interHomologyToBiprod C R U V n = HomologicalComplex.homologyMap (interChainsToBiprod C R U V) n ≫
        (homologyBiprodIso C R U V n).hom by rw [Category.id_comp, homologyMap_interChainsToBiprod])
    (show (homologyBiprodIso C R U V n).hom ≫ biprodHomologyToSmallHomology C R U V n =
        HomologicalComplex.homologyMap (biprodChainsToSmallChains C R U V) n ≫ 𝟙 _ by
      rw [Category.comp_id, homologyBiprodIso_hom_biprodHomologyToSmallHomology])

theorem smallHomology_exact_at_smallHomology (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (biprodHomologyToSmallHomology C R U V n) (smallHomologyConnectingHom C R U V n m h)
      (biprodHomologyToSmallHomology_smallHomologyConnectingHom C R U V n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((coverChainsShortComplex_shortExact C R U V).homology_exact₃ n m (down_rel_of_add_one_eq h))
  exact ShortComplex.isoMk (homologyBiprodIso C R U V n) (Iso.refl _) (Iso.refl _)
    (show (homologyBiprodIso C R U V n).hom ≫ biprodHomologyToSmallHomology C R U V n =
        HomologicalComplex.homologyMap (biprodChainsToSmallChains C R U V) n ≫ 𝟙 _ by
      rw [Category.comp_id, homologyBiprodIso_hom_biprodHomologyToSmallHomology])
    (show 𝟙 _ ≫ smallHomologyConnectingHom C R U V n m h = smallHomologyConnectingHom C R U V n m h ≫ 𝟙 _ by simp)

theorem smallHomology_exact_at_inter (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (smallHomologyConnectingHom C R U V n m h) (interHomologyToBiprod C R U V m)
      (smallHomologyConnectingHom_interHomologyToBiprod C R U V n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((coverChainsShortComplex_shortExact C R U V).homology_exact₁ n m (down_rel_of_add_one_eq h))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (homologyBiprodIso C R U V m)
    (show 𝟙 _ ≫ smallHomologyConnectingHom C R U V n m h = smallHomologyConnectingHom C R U V n m h ≫ 𝟙 _ by simp)
    (show 𝟙 _ ≫ interHomologyToBiprod C R U V m = HomologicalComplex.homologyMap (interChainsToBiprod C R U V) m ≫
        (homologyBiprodIso C R U V m).hom by rw [Category.id_comp, homologyMap_interChainsToBiprod])

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) (U V : Set X)

lemma homologyMap_subspaceToSmallChains_smallChainsInclusion {ι : Type*} (U' : ι → Set X) (A : Set X)
    (hA : ∃ j, A ⊆ U' j) (n : ℕ) :
    HomologicalComplex.homologyMap (subspaceToSmallChains C R X U' A hA) n ≫
        HomologicalComplex.homologyMap (smallChainsInclusion C R X U') n =
      HomologicalComplex.homologyMap (singularChainsMap C R (subspaceInclusion X A)) n := by
  rw [← HomologicalComplex.homologyMap_comp, subspaceToSmallChains_smallChainsInclusion]

variable [QuasiIso (smallChainsInclusion C R X (pairCover U V))]

abbrev smallHomologyIso (n : ℕ) : smallHomology C R U V n ≅ singularHomology C R X n :=
  isoOfQuasiIsoAt (smallChainsInclusion C R X (pairCover U V)) n

abbrev biprodHomologyToHomology (n : ℕ) : singularHomology C R (TopCat.of U) n ⊞ singularHomology C R (TopCat.of V) n ⟶ singularHomology C R X n :=
  biprod.desc (inclusionHomologyMap C R (subspaceInclusion X U) n) (inclusionHomologyMap C R (subspaceInclusion X V) n)

def coverConnectingHom (n m : ℕ) (h : m + 1 = n) : singularHomology C R X n ⟶ singularHomology C R (TopCat.of ↥(U ∩ V)) m :=
  (smallHomologyIso C R X U V n).inv ≫ smallHomologyConnectingHom C R U V n m h

@[reassoc (attr := simp)]
lemma smallHomologyIso_hom_coverConnectingHom (n m : ℕ) (h : m + 1 = n) :
    (smallHomologyIso C R X U V n).hom ≫ coverConnectingHom C R X U V n m h = smallHomologyConnectingHom C R U V n m h := by
  rw [coverConnectingHom, Iso.hom_inv_id_assoc]

@[reassoc]
lemma biprodHomologyToSmallHomology_smallHomologyIso_hom (n : ℕ) :
    biprodHomologyToSmallHomology C R U V n ≫ (smallHomologyIso C R X U V n).hom = biprodHomologyToHomology C R X U V n := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc, isoOfQuasiIsoAt_hom]
    exact homologyMap_subspaceToSmallChains_smallChainsInclusion C R X (pairCover U V) U (exists_subset_pairCover_left U V) n
  · rw [biprod.inr_desc_assoc, biprod.inr_desc, isoOfQuasiIsoAt_hom]
    exact homologyMap_subspaceToSmallChains_smallChainsInclusion C R X (pairCover U V) V (exists_subset_pairCover_right U V) n

@[reassoc]
lemma interHomologyToBiprod_biprodHomologyToHomology (n : ℕ) : interHomologyToBiprod C R U V n ≫ biprodHomologyToHomology C R X U V n = 0 := by
  rw [← biprodHomologyToSmallHomology_smallHomologyIso_hom, interHomologyToBiprod_biprodHomologyToSmallHomology_assoc, zero_comp]

@[reassoc]
lemma biprodHomologyToHomology_coverConnectingHom (n m : ℕ) (h : m + 1 = n) : biprodHomologyToHomology C R X U V n ≫ coverConnectingHom C R X U V n m h = 0 := by
  rw [← biprodHomologyToSmallHomology_smallHomologyIso_hom, Category.assoc, smallHomologyIso_hom_coverConnectingHom, biprodHomologyToSmallHomology_smallHomologyConnectingHom]

@[reassoc]
lemma coverConnectingHom_interHomologyToBiprod (n m : ℕ) (h : m + 1 = n) : coverConnectingHom C R X U V n m h ≫ interHomologyToBiprod C R U V m = 0 := by
  rw [coverConnectingHom, Category.assoc, smallHomologyConnectingHom_interHomologyToBiprod, comp_zero]

theorem homology_exact_at_biprod (n : ℕ) :
    (ShortComplex.mk (interHomologyToBiprod C R U V n) (biprodHomologyToHomology C R X U V n) (interHomologyToBiprod_biprodHomologyToHomology C R X U V n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (smallHomology_exact_at_biprod C R U V n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (smallHomologyIso C R X U V n)
    (show 𝟙 _ ≫ interHomologyToBiprod C R U V n = interHomologyToBiprod C R U V n ≫ 𝟙 _ by simp)
    (show 𝟙 _ ≫ biprodHomologyToHomology C R X U V n = biprodHomologyToSmallHomology C R U V n ≫ (smallHomologyIso C R X U V n).hom by
      rw [Category.id_comp, biprodHomologyToSmallHomology_smallHomologyIso_hom])

theorem homology_exact_at_space (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (biprodHomologyToHomology C R X U V n) (coverConnectingHom C R X U V n m h) (biprodHomologyToHomology_coverConnectingHom C R X U V n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (smallHomology_exact_at_smallHomology C R U V n m h)
  exact ShortComplex.isoMk (Iso.refl _) (smallHomologyIso C R X U V n) (Iso.refl _)
    (show 𝟙 _ ≫ biprodHomologyToHomology C R X U V n = biprodHomologyToSmallHomology C R U V n ≫ (smallHomologyIso C R X U V n).hom by
      rw [Category.id_comp, biprodHomologyToSmallHomology_smallHomologyIso_hom])
    (show (smallHomologyIso C R X U V n).hom ≫ coverConnectingHom C R X U V n m h = smallHomologyConnectingHom C R U V n m h ≫ 𝟙 _ by
      rw [Category.comp_id, smallHomologyIso_hom_coverConnectingHom])

theorem homology_exact_at_inter (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (coverConnectingHom C R X U V n m h) (interHomologyToBiprod C R U V m) (coverConnectingHom_interHomologyToBiprod C R X U V n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (smallHomology_exact_at_inter C R U V n m h)
  exact ShortComplex.isoMk (smallHomologyIso C R X U V n) (Iso.refl _) (Iso.refl _)
    (show (smallHomologyIso C R X U V n).hom ≫ coverConnectingHom C R X U V n m h = smallHomologyConnectingHom C R U V n m h ≫ 𝟙 _ by
      rw [Category.comp_id, smallHomologyIso_hom_coverConnectingHom])
    (show 𝟙 _ ≫ interHomologyToBiprod C R U V m = interHomologyToBiprod C R U V m ≫ 𝟙 _ by simp)

def coverConnectingIso (n m : ℕ) (h : m + 1 = n) (hUn : IsZero (singularHomology C R (TopCat.of U) n))
    (hVn : IsZero (singularHomology C R (TopCat.of V) n)) (hUm : IsZero (singularHomology C R (TopCat.of U) m))
    (hVm : IsZero (singularHomology C R (TopCat.of V) m)) : singularHomology C R X n ≅ singularHomology C R (TopCat.of ↥(U ∩ V)) m :=
  (smallHomologyIso C R X U V n).symm ≪≫
    (coverChainsShortComplex_shortExact C R U V).δIso n m (down_rel_of_add_one_eq h)
      (((biprod_isZero_iff _ _).mpr ⟨hUn, hVn⟩).of_iso (homologyBiprodIso C R U V n))
      (((biprod_isZero_iff _ _).mpr ⟨hUm, hVm⟩).of_iso (homologyBiprodIso C R U V m))

@[simp] lemma coverConnectingIso_hom (n m : ℕ) (h : m + 1 = n) (hUn : IsZero (singularHomology C R (TopCat.of U) n))
    (hVn : IsZero (singularHomology C R (TopCat.of V) n)) (hUm : IsZero (singularHomology C R (TopCat.of U) m))
    (hVm : IsZero (singularHomology C R (TopCat.of V) m)) :
    (coverConnectingIso C R X U V n m h hUn hVn hUm hVm).hom = coverConnectingHom C R X U V n m h := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
