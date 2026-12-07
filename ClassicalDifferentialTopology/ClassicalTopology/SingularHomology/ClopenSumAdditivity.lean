import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.PairExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace SingularSimplex

variable {X : TopCat.{w}} {n : ℕ}

lemma Simplex.toContinuousMap_map_apply {Y : TopCat.{w}} (i : Y ⟶ X) (σ : Simplex Y n)
    (p : stdSimplex ℝ (Fin (n + 1))) :
    Simplex.toContinuousMap ((TopCat.toSSet.map i).app (op ⦋n⦌) σ) p = i (σ.toContinuousMap p) := rfl

variable (A : Set X)

lemma Simplex.forall_mem_or_forall_mem_compl (hA : IsClopen A) (σ : Simplex X n) :
    (∀ p, σ.toContinuousMap p ∈ A) ∨ (∀ p, σ.toContinuousMap p ∈ Aᶜ) := by
  have hc : IsClopen (σ.toContinuousMap ⁻¹' A) := hA.preimage σ.toContinuousMap.continuous
  rcases isClopen_iff.mp hc with h | h
  · refine Or.inr fun p hp => ?_
    have : p ∈ σ.toContinuousMap ⁻¹' A := hp
    rw [h] at this
    exact this
  · refine Or.inl fun p => ?_
    have : p ∈ (Set.univ : Set (stdSimplex ℝ (Fin (n + 1)))) := Set.mem_univ p
    rw [← h] at this
    exact this

def Simplex.corestrict (σ : Simplex X n) (h : ∀ p, σ.toContinuousMap p ∈ A) : Simplex (TopCat.of A) n :=
  Simplex.ofContinuousMap ⟨fun p => ⟨σ.toContinuousMap p, h p⟩, σ.toContinuousMap.continuous.subtype_mk _⟩

@[simp]
lemma Simplex.map_subspaceInclusion_corestrict (σ : Simplex X n) (h : ∀ p, σ.toContinuousMap p ∈ A) :
    (TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) (σ.corestrict A h) = σ := by
  apply Simplex.ext; ext p
  rw [Simplex.toContinuousMap_map_apply]
  simp [Simplex.corestrict]

lemma Simplex.toContinuousMap_map_subspaceInclusion_mem (τ : Simplex (TopCat.of A) n) (p : stdSimplex ℝ (Fin (n + 1))) :
    Simplex.toContinuousMap ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ) p ∈ A := by
  rw [Simplex.toContinuousMap_map_apply]
  exact (τ.toContinuousMap p).2

lemma Simplex.not_forall_mem_compl_map_subspaceInclusion (τ : Simplex (TopCat.of A) n) :
    ¬ ∀ p, Simplex.toContinuousMap ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ) p ∈ Aᶜ := by
  intro h
  obtain ⟨p⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  exact h p (Simplex.toContinuousMap_map_subspaceInclusion_mem A τ p)

@[simp]
lemma Simplex.corestrict_map_subspaceInclusion (τ : Simplex (TopCat.of A) n)
    (h : ∀ p, Simplex.toContinuousMap ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ) p ∈ A) :
    Simplex.corestrict A ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ) h = τ :=
  toSSet_map_app_injective_of_injective (subspaceInclusion_injective X A) n (Simplex.map_subspaceInclusion_corestrict A _ h)

def Simplex.toSumOfIsClopen (hA : IsClopen A) (σ : Simplex X n) :
    Simplex (TopCat.of A) n ⊕ Simplex (TopCat.of ↥Aᶜ) n :=
  @dite _ (∀ p, σ.toContinuousMap p ∈ A) (Classical.dec _) (fun h => Sum.inl (σ.corestrict A h))
    (fun h => Sum.inr
      (σ.corestrict Aᶜ ((Simplex.forall_mem_or_forall_mem_compl A hA σ).resolve_left h)))

lemma Simplex.toSumOfIsClopen_of_forall_mem (hA : IsClopen A) (σ : Simplex X n) (h : ∀ p, σ.toContinuousMap p ∈ A) :
    Simplex.toSumOfIsClopen A hA σ = Sum.inl (σ.corestrict A h) := by
  unfold Simplex.toSumOfIsClopen; rw [dif_pos h]

lemma Simplex.toSumOfIsClopen_of_not_forall_mem (hA : IsClopen A) (σ : Simplex X n)
    (h : ¬ ∀ p, σ.toContinuousMap p ∈ A) :
    Simplex.toSumOfIsClopen A hA σ = Sum.inr
      (σ.corestrict Aᶜ ((Simplex.forall_mem_or_forall_mem_compl A hA σ).resolve_left h)) := by
  unfold Simplex.toSumOfIsClopen; rw [dif_neg h]

def Simplex.equivSumOfIsClopen (hA : IsClopen A) :
    Simplex X n ≃ Simplex (TopCat.of A) n ⊕ Simplex (TopCat.of ↥Aᶜ) n where
  toFun := Simplex.toSumOfIsClopen A hA
  invFun := Sum.elim ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌))
    ((TopCat.toSSet.map (subspaceInclusion X Aᶜ)).app (op ⦋n⦌))
  left_inv σ := by
    by_cases h : ∀ p, σ.toContinuousMap p ∈ A
    · rw [Simplex.toSumOfIsClopen_of_forall_mem A hA σ h]; simp
    · rw [Simplex.toSumOfIsClopen_of_not_forall_mem A hA σ h]; simp
  right_inv := by
    rintro (τ | τ)
    · simp only [Sum.elim_inl]
      rw [Simplex.toSumOfIsClopen_of_forall_mem A hA _ (Simplex.toContinuousMap_map_subspaceInclusion_mem A τ), Simplex.corestrict_map_subspaceInclusion]
    · have h : ¬ ∀ p,
          Simplex.toContinuousMap ((TopCat.toSSet.map (subspaceInclusion X Aᶜ)).app (op ⦋n⦌) τ) p ∈ A := by
        simpa using Simplex.not_forall_mem_compl_map_subspaceInclusion Aᶜ τ
      simp only [Sum.elim_inr]
      rw [Simplex.toSumOfIsClopen_of_not_forall_mem A hA _ h, Simplex.corestrict_map_subspaceInclusion]

@[simp]
lemma Simplex.equivSumOfIsClopen_symm_inl (hA : IsClopen A) (τ : Simplex (TopCat.of A) n) :
    (Simplex.equivSumOfIsClopen A hA).symm (Sum.inl τ) =
      (TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ := rfl

@[simp]
lemma Simplex.equivSumOfIsClopen_symm_inr (hA : IsClopen A) (τ : Simplex (TopCat.of ↥Aᶜ) n) :
    (Simplex.equivSumOfIsClopen A hA).symm (Sum.inr τ) =
      (TopCat.toSSet.map (subspaceInclusion X Aᶜ)).app (op ⦋n⦌) τ := rfl

@[simp]
lemma Simplex.equivSumOfIsClopen_map_subspaceInclusion (hA : IsClopen A) (τ : Simplex (TopCat.of A) n) :
    Simplex.equivSumOfIsClopen A hA ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ) = Sum.inl τ :=
  (Simplex.equivSumOfIsClopen A hA).apply_symm_apply (Sum.inl τ)

@[simp]
lemma Simplex.equivSumOfIsClopen_map_subspaceInclusion_compl (hA : IsClopen A) (τ : Simplex (TopCat.of ↥Aᶜ) n) :
    Simplex.equivSumOfIsClopen A hA ((TopCat.toSSet.map (subspaceInclusion X Aᶜ)).app (op ⦋n⦌) τ) = Sum.inr τ :=
  (Simplex.equivSumOfIsClopen A hA).apply_symm_apply (Sum.inr τ)

end SingularSimplex

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasCoproducts.{w} C] (R : C) (X : TopCat.{w}) (A : Set X)

def singularChainsXToBiprod (hA : IsClopen A) (n : ℕ) :
    (singularChains C R X).X n ⟶
      (singularChains C R (TopCat.of A)).X n ⊞ (singularChains C R (TopCat.of ↥Aᶜ)).X n :=
  Sigma.desc fun σ => Sum.elim (fun τ => singularSimplexInclusion C R (TopCat.of A) n τ ≫ biprod.inl)
    (fun τ => singularSimplexInclusion C R (TopCat.of ↥Aᶜ) n τ ≫ biprod.inr) (Simplex.equivSumOfIsClopen A hA σ)

@[reassoc]
lemma simplexInclusion_singularChainsXToBiprod (hA : IsClopen A) (n : ℕ) (σ : Simplex X n) :
    singularSimplexInclusion C R X n σ ≫ singularChainsXToBiprod C R X A hA n =
      Sum.elim (fun τ => singularSimplexInclusion C R (TopCat.of A) n τ ≫ biprod.inl)
        (fun τ => singularSimplexInclusion C R (TopCat.of ↥Aᶜ) n τ ≫ biprod.inr) (Simplex.equivSumOfIsClopen A hA σ) :=
  Sigma.ι_desc _ _

def singularChainsXBiprodDesc (n : ℕ) :
    (singularChains C R (TopCat.of A)).X n ⊞ (singularChains C R (TopCat.of ↥Aᶜ)).X n ⟶
      (singularChains C R X).X n :=
  biprod.desc ((singularChainsMap C R (subspaceInclusion X A)).f n)
    ((singularChainsMap C R (subspaceInclusion X Aᶜ)).f n)

@[reassoc (attr := simp)]
lemma singularChainsMap_f_singularChainsXToBiprod_left (hA : IsClopen A) (n : ℕ) :
    (singularChainsMap C R (subspaceInclusion X A)).f n ≫ singularChainsXToBiprod C R X A hA n = biprod.inl := by
  apply singularChains_hom_ext; intro τ
  rw [simplexInclusion_singularChainsMap_f_assoc, simplexInclusion_singularChainsXToBiprod, Simplex.equivSumOfIsClopen_map_subspaceInclusion]
  rfl

@[reassoc (attr := simp)]
lemma singularChainsMap_f_singularChainsXToBiprod_right (hA : IsClopen A) (n : ℕ) :
    (singularChainsMap C R (subspaceInclusion X Aᶜ)).f n ≫ singularChainsXToBiprod C R X A hA n = biprod.inr := by
  apply singularChains_hom_ext; intro τ
  rw [simplexInclusion_singularChainsMap_f_assoc, simplexInclusion_singularChainsXToBiprod, Simplex.equivSumOfIsClopen_map_subspaceInclusion_compl]
  rfl

@[reassoc (attr := simp)]
lemma singularChainsXBiprodDesc_singularChainsXToBiprod (hA : IsClopen A) (n : ℕ) :
    singularChainsXBiprodDesc C R X A n ≫ singularChainsXToBiprod C R X A hA n = 𝟙 _ := by
  apply biprod.hom_ext' <;> simp [singularChainsXBiprodDesc]

@[reassoc (attr := simp)]
lemma singularChainsXToBiprod_singularChainsXBiprodDesc (hA : IsClopen A) (n : ℕ) :
    singularChainsXToBiprod C R X A hA n ≫ singularChainsXBiprodDesc C R X A n = 𝟙 _ := by
  apply singularChains_hom_ext; intro σ
  rw [simplexInclusion_singularChainsXToBiprod_assoc, Category.comp_id]
  obtain ⟨τ, hτ⟩ | ⟨τ, hτ⟩ : (∃ τ, Simplex.equivSumOfIsClopen A hA σ = Sum.inl τ) ∨
      (∃ τ, Simplex.equivSumOfIsClopen A hA σ = Sum.inr τ) := by
    cases h : Simplex.equivSumOfIsClopen A hA σ with
    | inl τ => exact Or.inl ⟨τ, rfl⟩
    | inr τ => exact Or.inr ⟨τ, rfl⟩
  · have hσ : σ = (TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌) τ := by
      rw [← Simplex.equivSumOfIsClopen_symm_inl A hA, ← hτ, Equiv.symm_apply_apply]
    rw [hτ, hσ]
    simp [singularChainsXBiprodDesc]
  · have hσ : σ = (TopCat.toSSet.map (subspaceInclusion X Aᶜ)).app (op ⦋n⦌) τ := by
      rw [← Simplex.equivSumOfIsClopen_symm_inr A hA, ← hτ, Equiv.symm_apply_apply]
    rw [hτ, hσ]
    simp [singularChainsXBiprodDesc]

abbrev singularChainsBiprodDesc :
    singularChains C R (TopCat.of A) ⊞ singularChains C R (TopCat.of ↥Aᶜ) ⟶ singularChains C R X :=
  biprod.desc (singularChainsMap C R (subspaceInclusion X A)) (singularChainsMap C R (subspaceInclusion X Aᶜ))

lemma biprodXIso_inv_singularChainsBiprodDesc_f (n : ℕ) :
    (HomologicalComplex.biprodXIso _ _ n).inv ≫ (singularChainsBiprodDesc C R X A).f n =
      singularChainsXBiprodDesc C R X A n := by
  apply biprod.hom_ext' <;> simp [singularChainsXBiprodDesc]

theorem isIso_singularChainsBiprodDesc_f (hA : IsClopen A) (n : ℕ) :
    IsIso ((singularChainsBiprodDesc C R X A).f n) :=
  ⟨singularChainsXToBiprod C R X A hA n ≫ (HomologicalComplex.biprodXIso _ _ n).inv, by
    constructor
    · apply HomologicalComplex.biprodX_ext_from
      · simp
      · simp
    · rw [Category.assoc, biprodXIso_inv_singularChainsBiprodDesc_f, singularChainsXToBiprod_singularChainsXBiprodDesc]⟩

lemma isIso_singularChainsBiprodDesc (hA : IsClopen A) : IsIso (singularChainsBiprodDesc C R X A) := by
  have := isIso_singularChainsBiprodDesc_f C R X A hA
  exact HomologicalComplex.Hom.isIso_of_components _

def singularChainsBiprodIso (hA : IsClopen A) :
    singularChains C R (TopCat.of A) ⊞ singularChains C R (TopCat.of ↥Aᶜ) ≅ singularChains C R X :=
  have := isIso_singularChainsBiprodDesc C R X A hA
  asIso (singularChainsBiprodDesc C R X A)

@[simp]
lemma singularChainsBiprodIso_hom (hA : IsClopen A) :
    (singularChainsBiprodIso C R X A hA).hom = singularChainsBiprodDesc C R X A := rfl

variable [CategoryWithHomology C]

instance instPreservesBinaryBiproductsHomologyFunctorOfPreservesBiproducts (n : ℕ) :
    PreservesBinaryBiproducts (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

def singularHomologyIsoBiprodOfIsClopen (hA : IsClopen A) (n : ℕ) :
    singularHomology C R X n ≅ singularHomology C R (TopCat.of A) n ⊞ singularHomology C R (TopCat.of ↥Aᶜ) n :=
  ((HomologicalComplex.homologyFunctor C _ n).mapIso (singularChainsBiprodIso C R X A hA)).symm
    ≪≫ (HomologicalComplex.homologyFunctor C _ n).mapBiprod _ _

@[reassoc (attr := simp)]
lemma inl_singularHomologyIsoBiprodOfIsClopen_inv (hA : IsClopen A) (n : ℕ) :
    biprod.inl ≫ (singularHomologyIsoBiprodOfIsClopen C R X A hA n).inv = singularHomologyMap C R (subspaceInclusion X A) n := by
  change biprod.inl ≫ ((HomologicalComplex.homologyFunctor C _ n).mapBiprod _ _).inv ≫
    (HomologicalComplex.homologyFunctor C _ n).map (singularChainsBiprodDesc C R X A) = _
  rw [Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← Functor.map_comp, biprod.inl_desc]
  rfl

@[reassoc (attr := simp)]
lemma inr_singularHomologyIsoBiprodOfIsClopen_inv (hA : IsClopen A) (n : ℕ) :
    biprod.inr ≫ (singularHomologyIsoBiprodOfIsClopen C R X A hA n).inv = singularHomologyMap C R (subspaceInclusion X Aᶜ) n := by
  change biprod.inr ≫ ((HomologicalComplex.homologyFunctor C _ n).mapBiprod _ _).inv ≫
    (HomologicalComplex.homologyFunctor C _ n).map (singularChainsBiprodDesc C R X A) = _
  rw [Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← Functor.map_comp, biprod.inr_desc]
  rfl

@[reassoc (attr := simp)]
lemma singularHomologyMap_singularHomologyIsoBiprodOfIsClopen_hom_left (hA : IsClopen A) (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion X A) n ≫ (singularHomologyIsoBiprodOfIsClopen C R X A hA n).hom = biprod.inl := by
  rw [← inl_singularHomologyIsoBiprodOfIsClopen_inv C R X A hA n, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

@[reassoc (attr := simp)]
lemma singularHomologyMap_singularHomologyIsoBiprodOfIsClopen_hom_right (hA : IsClopen A) (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion X Aᶜ) n ≫ (singularHomologyIsoBiprodOfIsClopen C R X A hA n).hom = biprod.inr := by
  rw [← inr_singularHomologyIsoBiprodOfIsClopen_inv C R X A hA n, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

lemma singularHomologyIsoBiprodOfIsClopen_inv (hA : IsClopen A) (n : ℕ) :
    (singularHomologyIsoBiprodOfIsClopen C R X A hA n).inv =
      biprod.desc (singularHomologyMap C R (subspaceInclusion X A) n) (singularHomologyMap C R (subspaceInclusion X Aᶜ) n) := by
  apply biprod.hom_ext' <;> simp

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
