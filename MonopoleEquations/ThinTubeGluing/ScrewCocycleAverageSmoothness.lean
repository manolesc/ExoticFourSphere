import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.ScrewCocycleUnitarity
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

section
variable [Fact CoverCoordinateDeckProperties] [Fact FactorwiseNormalizeIsSmoothRetraction]
variable {L : DeckLattice} {ρ J : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace} {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} {k : ℂ → GaugeAmbientAlgebra 2 2}

theorem tube_mono (hJ : J ≤ ρ) : tube J ⊆ tube ρ := fun _ hx => lt_of_lt_of_le hx hJ

theorem contDiffOn_tube_of_isPeriodicNormalForm (hN : IsPeriodicNormalForm L ρ h c G a) : ContDiffOn ℝ ∞ a (tube ρ) := by
  have hGs := hN.isSmoothUnitaryOn.contDiffOn
  have hGdz : ContDiffOn ℝ ∞ (fun x => G (L.screwMotion x)) (tube ρ) :=
    hGs.comp (contDiff_deckTransform L 1 0).contDiffOn (fun x hx => deckTransform_mem_tube L 1 0 hx)
  have hs : ContDiffOn ℝ ∞ (fun x => G x * h * starCLM (G (L.screwMotion x))) (tube ρ) :=
    (hGs.mul contDiffOn_const).mul (starCLM.contDiff.comp_contDiffOn hGdz)
  exact hs.congr (fun x hx => hN.transition_eq_mul_mul_star_screwMotion x hx)

theorem contDiff_comp_complexCoord (hk : IsSmoothUnitaryGauge univ k) : ContDiff ℝ ∞ (fun x => k (planeComplexCoord x)) := (contDiff_of_isSmoothUnitaryGauge hk).comp contDiff_complexCoord

theorem contDiff_comp_cubeRootOfUnity_mul_complexCoord (hk : IsSmoothUnitaryGauge univ k) : ContDiff ℝ ∞ (fun x => k (cubeRootOfUnity * planeComplexCoord x)) :=
  (contDiff_of_isSmoothUnitaryGauge hk).comp (contDiff_const.mul contDiff_complexCoord)

theorem contDiffOn_screwCocycle (hk : IsSmoothUnitaryGauge univ k) (hN : IsPeriodicNormalForm L ρ h c G a) : ContDiffOn ℝ ∞ (screwCocycle k a) (tube ρ) :=
  (((starCLM.contDiff.comp (contDiff_comp_complexCoord hk)).contDiffOn.mul (contDiffOn_tube_of_isPeriodicNormalForm hN)).mul
    (contDiff_comp_cubeRootOfUnity_mul_complexCoord hk).contDiffOn).congr (fun _ _ => rfl)

theorem contDiffOn_cocycleAverage (hk : IsSmoothUnitaryGauge univ k) (hN : IsPeriodicNormalForm L ρ h c G a) (b0 : GaugeAmbientAlgebra 2 2) :
    ContDiffOn ℝ ∞ (cocycleAverage k b0 L a) (tube ρ) := by
  have h1 := contDiffOn_screwCocycle hk hN
  have h2 : ContDiffOn ℝ ∞ (fun x => screwCocycle k a (L.screwMotion x)) (tube ρ) :=
    h1.comp (contDiff_deckTransform L 1 0).contDiffOn (fun x hx => deckTransform_mem_tube L 1 0 hx)
  have hs : ContDiffOn ℝ ∞ (fun x => (3 : ℝ)⁻¹ • (1 + screwCocycle k a x * star b0 +
      screwCocycle k a x * screwCocycle k a (L.screwMotion x) * (star b0 * star b0))) (tube ρ) :=
    ((contDiffOn_const.add (h1.mul contDiffOn_const)).add ((h1.mul h2).mul contDiffOn_const)).const_smul _
  exact hs.congr (fun _ _ => rfl)

theorem norm_cocycleAverage_sub_one_le (hk : IsSmoothUnitaryGauge univ k) (hN : IsPeriodicNormalForm L ρ h c G a) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {b0 : GaugeAmbientAlgebra 2 2}
    (hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2)) {ε : ℝ} (hsm : ∀ x ∈ tube ρ, ‖screwCocycle k a x - b0‖ ≤ ε) :
    ∀ x ∈ tube ρ, ‖cocycleAverage k b0 L a x - 1‖ ≤ ε := by
  intro x hx
  have := norm_average_sub_one_le (p := screwCocycle k a x) (q := screwCocycle k a (L.screwMotion x)) (screwCocycle_mem_unitary hk hN hh (deckTransform_mem_tube L 1 0 hx)) hb0u
  have h1 := hsm x hx
  have h2 := hsm (L.screwMotion x) (deckTransform_mem_tube L 1 0 hx)
  simp only [cocycleAverage]; linarith

theorem isDeckGaugeIntertwiner_intertwinedGauge (hN : IsPeriodicNormalForm L ρ h c G a) (hJ : J ≤ ρ) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hk : IsSmoothUnitaryGauge univ k)
    {h'' γ0 b0 : GaugeAmbientAlgebra 2 2} (hγ0 : γ0 ∈ ineffectiveKernel) (hh'' : h'' ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb0 : b0 = γ0 * h'')
    (h3 : ∀ x ∈ tube ρ, screwCocycle k a x * screwCocycle k a (L.screwMotion x) * screwCocycle k a (L.screwMotion (L.screwMotion x)) = b0 * b0 * b0)
    (hsm : ∀ x ∈ tube ρ, ‖screwCocycle k a x - b0‖ ≤ 1 / 4) :
    IsDeckGaugeIntertwiner L J h h'' (intertwinedGauge k b0 L a G) := by
  have hb0u : b0 ∈ unitary (GaugeAmbientAlgebra 2 2) := hb0 ▸ mul_mem hγ0.1 hh''
  obtain ⟨-, -, -, hnrm, hnu, hnm, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2
  have hsub := tube_mono (ρ := ρ) hJ
  have hKt1 := norm_cocycleAverage_sub_one_le hk hN hh hb0u hsm
  have hnb : ∀ x ∈ tube ρ, cocycleAverage k b0 L a x ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 :=
    fun x hx => ⟨1, one_mem _, by linarith [hKt1 x hx]⟩
  have hKu : ∀ x ∈ tube ρ, normalizedCocycleAverage k b0 L a x ∈ unitary (GaugeAmbientAlgebra 2 2) := fun x hx => hnu _ (hnb x hx)
  have hKid : ∀ x ∈ tube ρ, screwCocycle k a x * normalizedCocycleAverage k b0 L a (L.screwMotion x) = normalizedCocycleAverage k b0 L a x * b0 := by
    intro x hx
    have hu := screwCocycle_mem_unitary hk hN hh hx
    have e := mul_average_eq_average_mul_of_mul_mul_eq_cube hb0u (h3 x hx)
    simp only [normalizedCocycleAverage]
    have e1 : screwCocycle k a x * GaugeAmbientAlgebra.factorwiseNormalize (cocycleAverage k b0 L a (L.screwMotion x)) = GaugeAmbientAlgebra.factorwiseNormalize (screwCocycle k a x * cocycleAverage k b0 L a (L.screwMotion x) * 1) := by
      rw [hnm _ hu 1 (one_mem _), mul_one]
    have e2 : GaugeAmbientAlgebra.factorwiseNormalize (cocycleAverage k b0 L a x) * b0 = GaugeAmbientAlgebra.factorwiseNormalize (1 * cocycleAverage k b0 L a x * b0) := by
      rw [hnm 1 (one_mem _) _ hb0u, one_mul]
    rw [e1, e2, mul_one, one_mul]
    congr 1
  have hKs : ContDiffOn ℝ ∞ (normalizedCocycleAverage k b0 L a) (tube J) :=
    (hnrm.comp ((contDiffOn_cocycleAverage hk hN b0).mono hsub) (fun x hx => hnb x (hsub hx))).congr (fun _ _ => rfl)
  have hGp : ContDiffOn ℝ ∞ (intertwinedGauge k b0 L a G) (tube J) :=
    (((starCLM.contDiff.comp_contDiffOn hKs).mul (starCLM.contDiff.comp (contDiff_comp_complexCoord hk)).contDiffOn).mul
      (hN.isSmoothUnitaryOn.contDiffOn.mono hsub)).congr (fun _ _ => rfl)
  obtain ⟨γm, hγm, hGm⟩ := hN.exists_mem_ineffectiveKernel_eq_mul_translation
  refine ⟨⟨hGp, fun x hx => mul_mem (mul_mem (Unitary.star_mem (hKu x (hsub hx)))
    (Unitary.star_mem (hk.mem_unitary _ (mem_univ _)))) (hN.isSmoothUnitaryOn.mem_unitary x (hsub hx))⟩, γ0, hγ0, γm, hγm,
    fun x hx => ⟨?_, ?_⟩⟩
  · have hxρ := hsub hx
    have hdz : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube L 1 0 hxρ
    have hk2u : k (cubeRootOfUnity * planeComplexCoord x) ∈ unitary (GaugeAmbientAlgebra 2 2) := hk.mem_unitary _ (mem_univ _)
    have eA : star (k (planeComplexCoord x)) * a x = screwCocycle k a x * star (k (cubeRootOfUnity * planeComplexCoord x)) := by
      simp only [screwCocycle]; rw [mul_assoc _ (k _), Unitary.mul_star_self_of_mem hk2u, mul_one]
    have eB : screwCocycle k a x = normalizedCocycleAverage k b0 L a x * b0 * star (normalizedCocycleAverage k b0 L a (L.screwMotion x)) := by
      rw [← hKid x hxρ, mul_assoc, Unitary.mul_star_self_of_mem (hKu _ hdz), mul_one]
    calc intertwinedGauge k b0 L a G x * h = star (normalizedCocycleAverage k b0 L a x) * (star (k (planeComplexCoord x)) * a x * G (L.screwMotion x)) := by
          simp only [intertwinedGauge]; rw [mul_assoc (star (k (planeComplexCoord x))) (a x), mul_apply_screwMotion_eq_of_isPeriodicNormalForm hN hxρ]; noncomm_ring
      _ = star (normalizedCocycleAverage k b0 L a x) * (normalizedCocycleAverage k b0 L a x * b0 * star (normalizedCocycleAverage k b0 L a (L.screwMotion x)) *
            star (k (cubeRootOfUnity * planeComplexCoord x)) * G (L.screwMotion x)) := by rw [eA, eB]
      _ = b0 * (star (normalizedCocycleAverage k b0 L a (L.screwMotion x)) * star (k (cubeRootOfUnity * planeComplexCoord x)) * G (L.screwMotion x)) := by
          rw [show star (normalizedCocycleAverage k b0 L a x) * (normalizedCocycleAverage k b0 L a x * b0 * star (normalizedCocycleAverage k b0 L a (L.screwMotion x)) *
            star (k (cubeRootOfUnity * planeComplexCoord x)) * G (L.screwMotion x)) = (star (normalizedCocycleAverage k b0 L a x) * normalizedCocycleAverage k b0 L a x) *
            (b0 * (star (normalizedCocycleAverage k b0 L a (L.screwMotion x)) * star (k (cubeRootOfUnity * planeComplexCoord x)) * G (L.screwMotion x))) by noncomm_ring,
            Unitary.star_mul_self_of_mem (hKu x hxρ), one_mul]
      _ = γ0 * h'' * intertwinedGauge k b0 L a G (L.screwMotion x) := by rw [hb0]; simp only [intertwinedGauge, complexCoord_screwMotion]
  · have hxρ := hsub hx
    have hdz : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube L 1 0 hxρ
    have ha1m : ∀ y ∈ tube ρ, screwCocycle k a (L.translation y) = screwCocycle k a y := fun y hy => by
      simp only [screwCocycle, complexCoord_translation, (hN.transition_periodic y hy).2]
    have hKm : normalizedCocycleAverage k b0 L a (L.translation x) = normalizedCocycleAverage k b0 L a x := by
      simp only [normalizedCocycleAverage, cocycleAverage]; rw [ha1m x hxρ, screwMotion_translation_comm, ha1m _ hdz]
    calc intertwinedGauge k b0 L a G x = star (normalizedCocycleAverage k b0 L a x) * star (k (planeComplexCoord x)) * (γm * G (L.translation x)) := by
          simp only [intertwinedGauge]; rw [← hGm x hxρ]
      _ = γm * (star (normalizedCocycleAverage k b0 L a x) * star (k (planeComplexCoord x)) * G (L.translation x)) := by
          rw [← mul_assoc, ← mul_comm_of_mem_ineffectiveKernel hγm, mul_assoc]
      _ = γm * intertwinedGauge k b0 L a G (L.translation x) := by simp only [intertwinedGauge, complexCoord_translation, hKm]
end

end ScrewMotionCocycle
end MonopoleEquations
