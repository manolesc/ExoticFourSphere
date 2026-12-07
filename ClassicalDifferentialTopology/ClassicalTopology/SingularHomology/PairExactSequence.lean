import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {A X : TopCat.{w}} (i : A ⟶ X)

abbrev singularChainsMap : singularChains C R A ⟶ singularChains C R X :=
  ((singularChainComplexFunctor C).obj R).map i

@[reassoc (attr := simp)]
lemma simplexInclusion_singularChainsMap_f (n : ℕ) (σ : Simplex A n) :
    singularSimplexInclusion C R A n σ ≫ (singularChainsMap C R i).f n =
      singularSimplexInclusion C R X n ((TopCat.toSSet.map i).app (op ⦋n⦌) σ) :=
  (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

variable {i}

omit [Preadditive C] [HasCoproducts C] in
lemma toSSet_map_app_injective_of_injective (hi : Function.Injective i) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map i).app (op ⦋n⦌) : Simplex A n → Simplex X n) := by
  intro σ τ h
  apply Simplex.ext
  ext p
  apply hi
  have := congrArg (fun ρ : Simplex X n => ρ.toContinuousMap p) h
  exact this

def singularChainsMapRetraction (_hi : Function.Injective i) (n : ℕ) :
    (singularChains C R X).X n ⟶ (singularChains C R A).X n :=
  Sigma.desc fun τ : Simplex X n =>
    @dite _ (∃ σ : Simplex A n, (TopCat.toSSet.map i).app (op ⦋n⦌) σ = τ) (Classical.dec _)
      (fun h => singularSimplexInclusion C R A n h.choose) (fun _ => 0)

lemma simplexInclusion_singularChainsMapRetraction (hi : Function.Injective i) (n : ℕ) (τ : Simplex X n) :
    singularSimplexInclusion C R X n τ ≫ singularChainsMapRetraction C R hi n =
      @dite _ (∃ σ : Simplex A n, (TopCat.toSSet.map i).app (op ⦋n⦌) σ = τ) (Classical.dec _)
        (fun h => singularSimplexInclusion C R A n h.choose) (fun _ => 0) :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
lemma singularChainsMap_f_singularChainsMapRetraction (hi : Function.Injective i) (n : ℕ) :
    (singularChainsMap C R i).f n ≫ singularChainsMapRetraction C R hi n = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [simplexInclusion_singularChainsMap_f_assoc, Category.comp_id, simplexInclusion_singularChainsMapRetraction]
  have h : ∃ σ' : Simplex A n, (TopCat.toSSet.map i).app (op ⦋n⦌) σ' =
      (TopCat.toSSet.map i).app (op ⦋n⦌) σ := ⟨σ, rfl⟩
  rw [dif_pos h, toSSet_map_app_injective_of_injective hi n h.choose_spec]

lemma mono_singularChainsMap_of_injective (hi : Function.Injective i) : Mono (singularChainsMap C R i) :=
  HomologicalComplex.mono_of_mono_f _ fun n => by
    have := singularChainsMap_f_singularChainsMapRetraction C R hi n
    exact (IsSplitMono.mk' ⟨_, this⟩).mono

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A X : TopCat.{w}} (i : A ⟶ X)

def relativeSingularChains : ChainComplex C ℕ := cokernel (singularChainsMap C R i)

abbrev pairShortComplex : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.cokernelSequence (singularChainsMap C R i)

lemma pairShortComplex_shortExact (hi : Function.Injective i) :
    (pairShortComplex C R i).ShortExact :=
  have : Mono (pairShortComplex C R i).f := mono_singularChainsMap_of_injective C R hi
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) this inferInstance

abbrev relativeSingularHomology (n : ℕ) : C := (relativeSingularChains C R i).homology n

abbrev inclusionHomologyMap (n : ℕ) : singularHomology C R A n ⟶ singularHomology C R X n :=
  HomologicalComplex.homologyMap (singularChainsMap C R i) n

abbrev toRelativeSingularHomology (n : ℕ) : singularHomology C R X n ⟶ relativeSingularHomology C R i n :=
  HomologicalComplex.homologyMap (pairShortComplex C R i).g n

abbrev pairConnectingHom (hi : Function.Injective i) (n m : ℕ) (h : m + 1 = n) :
    relativeSingularHomology C R i n ⟶ singularHomology C R A m :=
  (pairShortComplex_shortExact C R i hi).δ n m (by simpa [ComplexShape.down_Rel] using h)

theorem exact_pairConnectingHom_singularHomologyMap (hi : Function.Injective i) (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (pairConnectingHom C R i hi n m h) (inclusionHomologyMap C R i m)
      ((pairShortComplex_shortExact C R i hi).δ_comp n m _)).Exact :=
  (pairShortComplex_shortExact C R i hi).homology_exact₁ n m _

omit [HasCoproducts C] in
lemma homologyMap_comp_eq_zero_of_comp_eq_zero {K L M : ChainComplex C ℕ} (f : K ⟶ L) (g : L ⟶ M)
    (h : f ≫ g = 0) (n : ℕ) :
    HomologicalComplex.homologyMap f n ≫ HomologicalComplex.homologyMap g n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_zero]

lemma singularHomologyMap_toRelativeSingularHomology_eq_zero (n : ℕ) : inclusionHomologyMap C R i n ≫ toRelativeSingularHomology C R i n = 0 :=
  homologyMap_comp_eq_zero_of_comp_eq_zero C _ _ (pairShortComplex C R i).zero n

theorem exact_singularHomologyMap_toRelativeSingularHomology (hi : Function.Injective i) (n : ℕ) :
    (ShortComplex.mk (inclusionHomologyMap C R i n) (toRelativeSingularHomology C R i n)
      (singularHomologyMap_toRelativeSingularHomology_eq_zero C R i n)).Exact :=
  (pairShortComplex_shortExact C R i hi).homology_exact₂ n

theorem exact_toRelativeSingularHomology_pairConnectingHom (hi : Function.Injective i) (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (toRelativeSingularHomology C R i n) (pairConnectingHom C R i hi n m h)
      ((pairShortComplex_shortExact C R i hi).comp_δ n m _)).Exact :=
  (pairShortComplex_shortExact C R i hi).homology_exact₃ n m _

def pairConnectingIso (hi : Function.Injective i) (n m : ℕ) (h : m + 1 = n)
    (hn : IsZero (singularHomology C R X n)) (hm : IsZero (singularHomology C R X m)) : relativeSingularHomology C R i n ≅ singularHomology C R A m :=
  (pairShortComplex_shortExact C R i hi).δIso n m (by simpa [ComplexShape.down_Rel] using h) hn hm

end

section

variable (X : TopCat.{w}) (A : Set X)

abbrev subspaceInclusion : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma subspaceInclusion_injective : Function.Injective (subspaceInclusion X A) := Subtype.val_injective

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
