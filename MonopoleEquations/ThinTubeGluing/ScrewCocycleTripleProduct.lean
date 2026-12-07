import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.ScrewCocycleAverageSmoothness
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

section
variable [Fact CoverCoordinateDeckProperties] [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem screwCocycle_triple_mul_mem_unitary_and_norm_sub_le {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2}
    (hk : IsSmoothUnitaryGauge univ k) (hN : IsPeriodicNormalForm L ρ h c G a) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {h' b0 : GaugeAmbientAlgebra 2 2}
    (hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : ∀ u, star (k u) * h' * k (cubeRootOfUnity * u) = b0) {ε : ℝ}
    (hsm : ∀ x ∈ tube ρ, ‖a x - h'‖ ≤ ε) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    screwCocycle k a x * screwCocycle k a (L.screwMotion x) * screwCocycle k a (L.screwMotion (L.screwMotion x)) ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
    bifundamentalDoubletFirstRep.groupAction (screwCocycle k a x * screwCocycle k a (L.screwMotion x) * screwCocycle k a (L.screwMotion (L.screwMotion x))) = -1 ∧
    ‖screwCocycle k a x * screwCocycle k a (L.screwMotion x) * screwCocycle k a (L.screwMotion (L.screwMotion x)) - b0 * b0 * b0‖ ≤ 3 * ε := by
  have hdz : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube L 1 0 hx
  have hdz2 : L.screwMotion (L.screwMotion x) ∈ tube ρ := deckTransform_mem_tube L 1 0 hdz
  have hn := norm_mul_mul_sub_cube_le (screwCocycle_mem_unitary hk hN hh hx) (screwCocycle_mem_unitary hk hN hh hdz) (screwCocycle_mem_unitary hk hN hh hdz2) hb0u
  rw [norm_screwCocycle_sub hk hb, norm_screwCocycle_sub hk hb, norm_screwCocycle_sub hk hb] at hn
  refine ⟨?_, ?_, by linarith [hsm x hx, hsm _ hdz, hsm _ hdz2]⟩
  · obtain ⟨γ3, hγ3u, -, h3⟩ := hN.exists_threefold_transition_product_eq
    rw [screwCocycle_mul_mul_screwMotion_eq_conj hk h3 hx]
    exact mul_mem (mul_mem (Unitary.star_mem (hk.mem_unitary _ (mem_univ _))) hγ3u) (hk.mem_unitary _ (mem_univ _))
  · obtain ⟨γ3, -, hγ3a, h3⟩ := hN.exists_threefold_transition_product_eq
    rw [screwCocycle_mul_mul_screwMotion_eq_conj hk h3 hx]
    exact groupAction_star_mul_mul_eq_neg_one (hk.mem_unitary _ (mem_univ _)) hγ3a

theorem eventually_screwCocycle_triple_mul_eq_cube {ι : Type} {l : Ultrafilter ι} {L : ι → DeckLattice} {ρ : ι → ℝ} {hh : ι → GaugeAmbientAlgebra 2 2}
    {c : ι → RealFourSpace → FieldSpace} {G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2} {h' b0 : GaugeAmbientAlgebra 2 2}
    (hk : IsSmoothUnitaryGauge univ k) (hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : ∀ u, star (k u) * h' * k (cubeRootOfUnity * u) = b0)
    (hE : ∀ᶠ n in (l : Filter ι), IsPeriodicNormalForm (L n) (ρ n) (hh n) (c n) (G n) (a n) ∧ hh n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      0 < ρ n)
    (hsmall : ∀ ε > 0, ∀ᶠ n in (l : Filter ι), ∀ x ∈ tube (ρ n), ‖a n x - h'‖ ≤ ε) :
    ∀ᶠ n in (l : Filter ι), ∀ x ∈ tube (ρ n),
      screwCocycle k (a n) x * screwCocycle k (a n) ((L n).screwMotion x) * screwCocycle k (a n) ((L n).screwMotion ((L n).screwMotion x)) = b0 * b0 * b0 := by
  have key := hE.and (hsmall (1 / 4) (by norm_num))
  obtain ⟨n1, hn1⟩ := key.exists
  have hx1 : ofCoords 0 0 0 ∈ tube (ρ n1) := ofCoords_zero_mem_tube hn1.1.2.2 0 0
  have hs0 := screwCocycle_triple_mul_mem_unitary_and_norm_sub_le hk hn1.1.1 hn1.1.2.1 hb0u hb hn1.2 hx1
  set s0 := screwCocycle k (a n1) (ofCoords 0 0 0) * screwCocycle k (a n1) ((L n1).screwMotion (ofCoords 0 0 0)) *
    screwCocycle k (a n1) ((L n1).screwMotion ((L n1).screwMotion (ofCoords 0 0 0))) with hs0def
  have heq : ∀ᶠ n in (l : Filter ι), ∀ x ∈ tube (ρ n),
      screwCocycle k (a n) x * screwCocycle k (a n) ((L n).screwMotion x) * screwCocycle k (a n) ((L n).screwMotion ((L n).screwMotion x)) = s0 := by
    filter_upwards [key] with n hn x hx
    have hP := screwCocycle_triple_mul_mem_unitary_and_norm_sub_le hk hn.1.1 hn.1.2.1 hb0u hb hn.2 hx
    refine eq_of_groupAction_eq_neg_one_of_norm_sub_lt_two hP.1 hs0.1 hP.2.1 hs0.2.1 ?_
    have e := norm_sub_le_norm_sub_add_norm_sub
      (screwCocycle k (a n) x * screwCocycle k (a n) ((L n).screwMotion x) * screwCocycle k (a n) ((L n).screwMotion ((L n).screwMotion x))) (b0 * b0 * b0) s0
    rw [norm_sub_rev (b0 * b0 * b0) s0] at e
    linarith [hP.2.2, hs0.2.2]
  have hs0b : s0 = b0 * b0 * b0 := by
    by_contra hne
    have hpos : 0 < ‖s0 - b0 * b0 * b0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := ((heq.and key).and (hsmall (‖s0 - b0 * b0 * b0‖ / 6) (by positivity))).exists
    have hx : ofCoords 0 0 0 ∈ tube (ρ n) := ofCoords_zero_mem_tube hn.1.2.1.2.2 0 0
    have hP := screwCocycle_triple_mul_mem_unitary_and_norm_sub_le hk hn.1.2.1.1 hn.1.2.1.2.1 hb0u hb hn.2 hx
    rw [hn.1.1 _ hx] at hP
    linarith [hP.2.2]
  filter_upwards [heq] with n hn x hx
  rw [hn x hx, hs0b]

theorem isSmoothUnitaryOn_star_normalizedCocycleAverage {L : DeckLattice} {ρ J : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2}
    (hN : IsPeriodicNormalForm L ρ h c G a) (hJ : J ≤ ρ) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hk : IsSmoothUnitaryGauge univ k) {b0 : GaugeAmbientAlgebra 2 2}
    (hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) (hsm : ∀ x ∈ tube ρ, ‖screwCocycle k a x - b0‖ ≤ 1 / 4) :
    IsSmoothUnitaryOn (fun x => star (normalizedCocycleAverage k b0 L a x)) (tube J) := by
  obtain ⟨-, -, -, hnrm, hnu, -, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2
  have hsub := tube_mono (ρ := ρ) hJ
  have hKt1 := norm_cocycleAverage_sub_one_le hk hN hh hb0u hsm
  have hnb : ∀ x ∈ tube ρ, cocycleAverage k b0 L a x ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 :=
    fun x hx => ⟨1, one_mem _, by linarith [hKt1 x hx]⟩
  have hKs : ContDiffOn ℝ ∞ (normalizedCocycleAverage k b0 L a) (tube J) :=
    (hnrm.comp ((contDiffOn_cocycleAverage hk hN b0).mono hsub) (fun x hx => hnb x (hsub hx))).congr (fun _ _ => rfl)
  exact ⟨starCLM.contDiff.comp_contDiffOn hKs, fun x hx => Unitary.star_mem (hnu _ (hnb x (hsub hx)))⟩
end

end ScrewMotionCocycle
end MonopoleEquations
