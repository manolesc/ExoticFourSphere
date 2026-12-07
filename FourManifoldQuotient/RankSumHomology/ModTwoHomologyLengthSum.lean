import FourManifoldQuotient.RankSumHomology.TransferChainMap
import FourManifoldQuotient.CellHolonomy.AlternatingRankSum
import Mathlib.Algebra.Homology.HomologySequence

open CategoryTheory Simplicial Opposite
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.HomologyAndMappingTori

namespace FourManifoldQuotient
namespace DoubleCoverTransfer

section
attribute [-instance] AddCommGroup.toIntModule

noncomputable def integralHomologyIsoFinsuppHomology (X : Type) [TopologicalSpace X] (k : ℕ) : integralHomology X k ≅ (finsuppChainComplex X).homology k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (integralSingularChainsIsoFinsupp X)

theorem homologyMap_twoMulChainMap_hom (X : Type) [TopologicalSpace X] (k : ℕ) :
    (HomologicalComplex.homologyMap (twoMulChainMap X) k).hom = mulTwo ((finsuppChainComplex X).homology k) := by
  rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id]
  ext x
  simp [mulTwo, two_smul]

theorem alternatingLengthSum_modTwoHomology_eq (X : Type) [TopologicalSpace X] (d : ℕ) (hX : FiniteHomologyVanishingAbove X d) :
    (∀ k, HasFiniteIntLength ((modTwoChainComplex X).homology k)) ∧ (∀ k, d + 1 < k → intLengthToInt ((modTwoChainComplex X).homology k) = 0) ∧
      ∀ N, d + 1 < N → alternatingLengthSum (fun k => (modTwoChainComplex X).homology k) N = truncatedAlternatingRankSum X N := by
  have hS := reduceModTwoShortComplex_shortExact X
  have hEpi : Epi ((reduceModTwoChainMap X).f 0) := (reduceModTwoShortComplex_eval_shortExact X 0).epi_g
  have hfin : ∀ k, Module.Finite ℤ ((finsuppChainComplex X).homology k) := fun k =>
    haveI := hX.module_finite k; Module.Finite.equiv (integralHomologyIsoFinsuppHomology X k).toLinearEquiv
  have hz : ∀ k, d < k → Subsingleton ((finsuppChainComplex X).homology k) := fun k hk =>
    haveI := hX.subsingleton_of_lt k hk; (integralHomologyIsoFinsuppHomology X k).toLinearEquiv.symm.injective.subsingleton
  have h := alternatingLengthSum_modTwo_eq_sum_finrank (fun k => (finsuppChainComplex X).homology k) (fun k => (modTwoChainComplex X).homology k)
    (fun k => (HomologicalComplex.homologyMap (reduceModTwoChainMap X) k).hom)
    (fun k => (hS.δ (k + 1) k (by simp)).hom)
    (fun k => by
      have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₂ k)
      rw [← homologyMap_twoMulChainMap_hom]; exact e)
    (fun k => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₃ (k + 1) k (by simp)))
    (fun k => by
      have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₁ (k + 1) k (by simp))
      rw [← homologyMap_twoMulChainMap_hom]; exact e)
    ((ModuleCat.epi_iff_surjective _).1
      (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (reduceModTwoChainMap X) 0 (fun j => by simp)))
    hfin d hz
  refine ⟨h.1, h.2.1, fun N hN => ?_⟩
  rw [h.2.2 N hN, truncatedAlternatingRankSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(integralHomologyIsoFinsuppHomology X k).toLinearEquiv.finrank_eq]

end

end DoubleCoverTransfer
end FourManifoldQuotient
