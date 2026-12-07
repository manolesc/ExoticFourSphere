import MonopoleEquations.ThinTubeGluing.IneffectiveKernelSubgroup
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval

theorem threeHalvesRadius_deckTransform_of_coveringHypothesis [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) : threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x :=
  (((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.1 a b x).1

theorem deckTransform_mem_tube [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) : L.deckTransform a b x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform a b x) < ρ
  rw [threeHalvesRadius_deckTransform_of_coveringHypothesis]; exact hx

theorem continuous_deckTransform [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (a b : ℤ) : Continuous (L.deckTransform a b) :=
  (((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.1 a b).1.continuous

theorem convex_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : Convex ℝ (tube ρ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).2

theorem exists_eq_const_of_continuousOn_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {f : RealFourSpace → GaugeAmbientAlgebra 2 2} (hf : ContinuousOn f (tube ρ))
    (hG : ∀ x ∈ tube ρ, f x ∈ ineffectiveKernel) : ∃ γ ∈ ineffectiveKernel, ∀ x ∈ tube ρ, f x = γ := by
  rcases (tube ρ).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨1, one_mem_ineffectiveKernel, fun x hx => by rw [he] at hx; simp at hx⟩
  · refine ⟨f x₀, hG x₀ hx₀, fun x hx => ?_⟩
    have : PreconnectedSpace (tube ρ) :=
      Subtype.preconnectedSpace (convex_tube ρ).isPreconnected
    have := eq_of_continuous_of_mem_ineffectiveKernel (X := tube ρ) (f := fun p => f p.1) (continuousOn_iff_continuous_domRestrict.mp hf) (fun p => hG p.1 p.2) ⟨x, hx⟩ ⟨x₀, hx₀⟩
    exact this

theorem isDeckGaugeIntertwiner_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {h h' : GaugeAmbientAlgebra 2 2} {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hu' : h' ∈ unitary (GaugeAmbientAlgebra 2 2)) (hU : IsSmoothUnitaryOn H (tube ρ)) (hc : ContinuousOn H (tube ρ))
    (hz : ∀ x ∈ tube ρ, H x * h * star (H (L.screwMotion x)) * star h' ∈ ineffectiveKernel)
    (hm : ∀ x ∈ tube ρ, H x * star (H (L.translation x)) ∈ ineffectiveKernel) : IsDeckGaugeIntertwiner L ρ h h' H := by
  have hd : ∀ a b : ℤ, ContinuousOn (fun x => H (L.deckTransform a b x)) (tube ρ) := fun a b =>
    hc.comp (continuous_deckTransform L a b).continuousOn (fun x hx => deckTransform_mem_tube hx a b)
  obtain ⟨γ, hγ, e1⟩ := exists_eq_const_of_continuousOn_tube (f := fun x => H x * h * star (H (L.screwMotion x)) * star h')
    (((hc.mul continuousOn_const).mul (hd 1 0).star).mul continuousOn_const) hz
  obtain ⟨γ', hγ', e2⟩ := exists_eq_const_of_continuousOn_tube (f := fun x => H x * star (H (L.translation x))) (hc.mul (hd 0 1).star) hm
  refine ⟨hU, γ, hγ, γ', hγ', fun x hx => ⟨?_, ?_⟩⟩
  · have u : H (L.screwMotion x) ∈ unitary (GaugeAmbientAlgebra 2 2) := hU.mem_unitary (L.screwMotion x) (deckTransform_mem_tube hx 1 0)
    rw [← e1 x hx]
    calc H x * h = H x * h * (star (H (L.screwMotion x)) * (star h' * h') * H (L.screwMotion x)) := by
          rw [Unitary.star_mul_self_of_mem hu', mul_one, Unitary.star_mul_self_of_mem u, mul_one]
      _ = _ := by simp only [mul_assoc]
  · have u : H (L.translation x) ∈ unitary (GaugeAmbientAlgebra 2 2) := hU.mem_unitary (L.translation x) (deckTransform_mem_tube hx 0 1)
    rw [← e2 x hx]
    calc H x = H x * (star (H (L.translation x)) * H (L.translation x)) := by rw [Unitary.star_mul_self_of_mem u, mul_one]
      _ = _ := by simp only [mul_assoc]

end UnitarizingGaugeMap
end MonopoleEquations
