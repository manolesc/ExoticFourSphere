import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.AlternatingRankSum
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainsQuasiIso

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.HomologyAndMappingTori

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

universe u v w

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) (U V : Set X)

theorem epi_biprodHomologyToSmallHomology_zero : Epi (biprodHomologyToSmallHomology C R (X := X) U V 0) := by
  haveI : Epi ((biprodChainsToSmallChains C R (X := X) U V).f 0) := (coverChainsSplitting C R (U := U) (V := V) 0).shortExact.epi_g
  haveI : Epi (HomologicalComplex.homologyMap (biprodChainsToSmallChains C R (X := X) U V) 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (fun j => by simp)
  rw [← Iso.inv_hom_id_assoc (homologyBiprodIso C R (U := U) (V := V) 0) (biprodHomologyToSmallHomology C R U V 0),
    homologyBiprodIso_hom_biprodHomologyToSmallHomology]
  exact epi_comp _ _

variable [QuasiIso (smallChainsInclusion C R X (pairCover U V))]

theorem epi_biprodHomologyToHomology_zero : Epi (biprodHomologyToHomology C R X U V 0) := by
  haveI := epi_biprodHomologyToSmallHomology_zero C R X U V
  rw [← biprodHomologyToSmallHomology_smallHomologyIso_hom]
  exact epi_comp _ _

end

variable {X : Type} [TopologicalSpace X] {U V : Set X}

private abbrev integerCoefficients : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

theorem truncatedAlternatingRankSum_openCover_of_le (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {d : ℕ}
    (hU' : FiniteHomologyVanishingAbove ↥U d) (hV' : FiniteHomologyVanishingAbove ↥V d) (hI : FiniteHomologyVanishingAbove ↥(U ∩ V) d) :
    FiniteHomologyVanishingAbove X (d + 1) ∧ ∀ N, d + 2 ≤ N →
      truncatedAlternatingRankSum X N = truncatedAlternatingRankSum ↥U N + truncatedAlternatingRankSum ↥V N - truncatedAlternatingRankSum ↥(U ∩ V) N := by
  let X' : TopCat.{0} := TopCat.of X
  haveI hq := quasiIso_smallChainsInclusion_pairCover (X := X') U V (ModuleCat.{0} ℤ) integerCoefficients hU hV hUV
  let A : ℕ → ModuleCat.{0} ℤ := fun k => singularHomology (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥(U ∩ V)) k
  let B : ℕ → ModuleCat.{0} ℤ := fun k => singularHomology (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥U) k ⊞ singularHomology (ModuleCat.{0} ℤ) integerCoefficients (TopCat.of ↥V) k
  let C' : ℕ → ModuleCat.{0} ℤ := fun k => singularHomology (ModuleCat.{0} ℤ) integerCoefficients X' k
  let f : ∀ k, A k ⟶ B k := fun k => interHomologyToBiprod (ModuleCat.{0} ℤ) integerCoefficients (X := X') U V k
  let g : ∀ k, B k ⟶ C' k := fun k => biprodHomologyToHomology (ModuleCat.{0} ℤ) integerCoefficients X' U V k
  let δ : ∀ k, C' (k + 1) ⟶ A k := fun k => coverConnectingHom (ModuleCat.{0} ℤ) integerCoefficients X' U V (k + 1) k rfl
  have exfg : ∀ k, LinearMap.range (f k).hom = LinearMap.ker (g k).hom := fun k =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (homology_exact_at_biprod (ModuleCat.{0} ℤ) integerCoefficients X' U V k)
  have exgd : ∀ k, LinearMap.range (g (k + 1)).hom = LinearMap.ker (δ k).hom := fun k =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (homology_exact_at_space (ModuleCat.{0} ℤ) integerCoefficients X' U V (k + 1) k rfl)
  have exdf : ∀ k, LinearMap.range (δ k).hom = LinearMap.ker (f k).hom := fun k =>
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (homology_exact_at_inter (ModuleCat.{0} ℤ) integerCoefficients X' U V (k + 1) k rfl)
  have hg0 : Function.Surjective (g 0).hom :=
    (ModuleCat.epi_iff_surjective _).1 (epi_biprodHomologyToHomology_zero (ModuleCat.{0} ℤ) integerCoefficients X' U V)
  have finA : ∀ k, Module.Finite ℤ (A k) := fun k => hI.module_finite k
  have finB : ∀ k, Module.Finite ℤ (B k) := fun k => by
    haveI := hU'.module_finite k; haveI := hV'.module_finite k; exact ExactSequenceRank.finite_biprod _ _
  have finC : ∀ k, Module.Finite ℤ (C' k) := by
    intro k
    cases k with
    | zero => haveI := finB 0; exact Module.Finite.of_surjective (g 0).hom hg0
    | succ j => haveI := finB (j + 1); haveI := finA j; exact ExactSequenceRank.finite_middle_of_exact_of_wellFoundedSubmodules _ _ (exgd j)
  have zeroC : ∀ k, d + 1 < k → Subsingleton (C' k) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    haveI := hU'.subsingleton_of_lt (j + 1) (by omega); haveI := hV'.subsingleton_of_lt (j + 1) (by omega)
    haveI : Subsingleton (A j) := hI.subsingleton_of_lt j (by omega)
    haveI : Subsingleton (B (j + 1)) := (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.subsingleton
    exact ExactSequenceRank.subsingleton_of_exact _ _ (exgd j)
  have hX : FiniteHomologyVanishingAbove X (d + 1) := ⟨finC, zeroC⟩
  refine ⟨hX, fun N hN => ?_⟩
  have tel := ExactSequenceRank.truncatedAlternatingRankSum_sub_add_eq_zero_of_exact (R := ℤ) (fun k => A k) (fun k => B k) (fun k => C' k)
    (fun k => (f k).hom) (fun k => (g k).hom) (fun k => (δ k).hom) N
    (fun k _ => exfg k) (fun k _ => exdf k) (fun k _ => exgd k) (fun _ => hg0)
    (fun k _ => finA k) (fun k _ => finB k) (fun k _ => finC k) (hX.finrank_eq_zero (by omega))
  have hA : ExactSequenceRank.truncatedAlternatingRankSum ℤ (fun k => A k) N = truncatedAlternatingRankSum ↥(U ∩ V) N := rfl
  have hC : ExactSequenceRank.truncatedAlternatingRankSum ℤ (fun k => C' k) N = truncatedAlternatingRankSum X N := rfl
  have hB : ExactSequenceRank.truncatedAlternatingRankSum ℤ (fun k => B k) N = truncatedAlternatingRankSum ↥U N + truncatedAlternatingRankSum ↥V N := by
    simp only [ExactSequenceRank.truncatedAlternatingRankSum, truncatedAlternatingRankSum, ← Finset.sum_add_distrib, B]
    refine Finset.sum_congr rfl fun k _ => ?_
    haveI := hU'.module_finite k; haveI := hV'.module_finite k
    rw [ExactSequenceRank.finrank_biprod]; push_cast; ring
  rw [hA, hB, hC] at tel
  linarith

theorem truncatedAlternatingRankSum_openCover_succ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {d : ℕ}
    (hU' : FiniteHomologyVanishingAbove ↥U d) (hV' : FiniteHomologyVanishingAbove ↥V d) (hI : FiniteHomologyVanishingAbove ↥(U ∩ V) d) :
    FiniteHomologyVanishingAbove X (d + 1) ∧
      truncatedAlternatingRankSum X (d + 2) = truncatedAlternatingRankSum ↥U (d + 1) + truncatedAlternatingRankSum ↥V (d + 1) - truncatedAlternatingRankSum ↥(U ∩ V) (d + 1) := by
  obtain ⟨hX, h⟩ := truncatedAlternatingRankSum_openCover_of_le hU hV hUV hU' hV' hI
  refine ⟨hX, ?_⟩
  rw [h (d + 2) le_rfl, hU'.truncatedAlternatingRankSum_eq_of_lt (N := d + 2) (M := d + 1) (by omega) (by omega),
    hV'.truncatedAlternatingRankSum_eq_of_lt (N := d + 2) (M := d + 1) (by omega) (by omega),
    hI.truncatedAlternatingRankSum_eq_of_lt (N := d + 2) (M := d + 1) (by omega) (by omega)]

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

end
