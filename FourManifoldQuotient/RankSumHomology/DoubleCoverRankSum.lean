import FourManifoldQuotient.RankSumHomology.ModTwoHomologyLengthSum
import FourManifoldQuotient.RankSumHomology.AlternatingRankSumStatements

open CategoryTheory Simplicial Opposite
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.HomologyAndMappingTori

namespace FourManifoldQuotient
namespace DoubleCoverTransfer

section
attribute [-instance] AddCommGroup.toIntModule

theorem alternatingLengthSum_eq_two_mul_of_isCoveringMap {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] {p : Y → B}
    (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) (N : ℕ)
    (finY : ∀ k, HasFiniteIntLength ((modTwoChainComplex Y).homology k)) (finB : ∀ k, HasFiniteIntLength ((modTwoChainComplex B).homology k))
    (hBN : intLengthToInt ((modTwoChainComplex B).homology N) = 0) :
    alternatingLengthSum (fun k => (modTwoChainComplex Y).homology k) N = 2 * alternatingLengthSum (fun k => (modTwoChainComplex B).homology k) N := by
  have hS := transferShortComplex_shortExact hp hfib
  have hEpi : Epi ((projectionChainMap hp).f 0) := (transferShortComplex_map_eval_shortExact hp hfib 0).epi_g
  have tel := alternatingLengthSum_of_longExact (fun k => (modTwoChainComplex B).homology k) (fun k => (modTwoChainComplex Y).homology k)
    (fun k => (modTwoChainComplex B).homology k)
    (fun k => (HomologicalComplex.homologyMap (transferChainMap hp hfib) k).hom)
    (fun k => (HomologicalComplex.homologyMap (projectionChainMap hp) k).hom)
    (fun k => (hS.δ (k + 1) k (by simp)).hom) N
    (fun k _ => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 (hS.homology_exact₂ k))
    (fun k _ => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (hS.homology_exact₁ (k + 1) k (by simp)))
    (fun k _ => (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (hS.homology_exact₃ (k + 1) k (by simp)))
    (fun _ => (ModuleCat.epi_iff_surjective _).1
      (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (projectionChainMap hp) 0 (fun j => by simp)))
    (fun k _ => finB k) (fun k _ => finY k) (fun k _ => finB k) hBN
  linarith

end

end DoubleCoverTransfer

theorem doubleCoverAlternatingRankSum_holds : DoubleCoverAlternatingRankSum := by
  intro Y B _ _ p hp hfib hY c hB
  obtain ⟨dY, hdY⟩ := hY
  obtain ⟨dB, hdB, hc⟩ := hB
  have hYd := hdY.mono (le_max_left dY dB)
  have hBd := hdB.mono (le_max_right dY dB)
  have hle : dB ≤ max dY dB := le_max_right dY dB
  set d := max dY dB
  refine ⟨d, hYd, ?_⟩
  have sY := DoubleCoverTransfer.alternatingLengthSum_modTwoHomology_eq Y d hYd
  have sB := DoubleCoverTransfer.alternatingLengthSum_modTwoHomology_eq B d hBd
  have h2 := DoubleCoverTransfer.alternatingLengthSum_eq_two_mul_of_isCoveringMap hp hfib (d + 2) sY.1 sB.1 (sB.2.1 (d + 2) (by omega))
  rw [sY.2.2 (d + 2) (by omega), sB.2.2 (d + 2) (by omega)] at h2
  rw [hYd.truncatedAlternatingRankSum_eq_of_lt (N := d + 1) (M := d + 2) (by omega) (by omega), h2,
    hdB.truncatedAlternatingRankSum_eq_of_lt (N := d + 2) (M := dB + 1) (by omega) (by omega), hc]

instance instFactDoubleCoverAlternatingRankSum : Fact DoubleCoverAlternatingRankSum := ⟨doubleCoverAlternatingRankSum_holds⟩

end FourManifoldQuotient
