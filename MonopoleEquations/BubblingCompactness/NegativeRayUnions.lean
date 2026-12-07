import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtensionAcrossRays

theorem negRay_zero : negRay 0 = {0} := by
  ext y; simp only [negRay, smul_zero, neg_zero, mem_setOf_eq, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, le_rfl, h⟩⟩

theorem mem_shadowRays_singleton_iff (q p y : RealFourSpace) : y ∈ shadowRays q {p} ↔ y - p ∈ negRay (q - p) := by
  simp only [shadowRays, negRay, mem_setOf_eq, mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, by module⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    rw [← sub_add_cancel y p, h]; module

theorem isClosed_negRay [Fact ShadowRaysGeometry] (w : RealFourSpace) : IsClosed (negRay w) := by
  have h := (((Fact.out : ShadowRaysGeometry) univ {0} isOpen_univ convex_univ univ_nonempty
    (finite_singleton 0)).1 w).1
  convert h using 1
  ext y; rw [mem_shadowRays_singleton_iff]; simp

theorem dense_compl_of_eq_or_shadowRays [Fact ShadowRaysGeometry] {S Z : Set RealFourSpace} (hS : S.Finite)
    (hZ : Z = S ∨ ∃ q, IsGenericCenter q S ∧ Z = shadowRays q S) : Dense Zᶜ := by
  have hR := fun q => ((Fact.out : ShadowRaysGeometry) univ S isOpen_univ convex_univ univ_nonempty hS).1 q
  rcases hZ with rfl | ⟨q, -, rfl⟩
  · exact (hR 0).2.1.mono (compl_subset_compl.2 (hR 0).2.2.1)
  · exact (hR q).2.1

theorem exists_eq_union_negRay_disjoint {S Z : Set RealFourSpace} (hZ : Z = S ∨ ∃ q, IsGenericCenter q S ∧ Z = shadowRays q S) :
    ∃ v : RealFourSpace → RealFourSpace, (∀ y, y ∈ Z ↔ ∃ p ∈ S, y - p ∈ negRay (v p)) ∧
      (∀ p ∈ S, ∀ p' ∈ S, ∀ y, y - p ∈ negRay (v p) → y - p' ∈ negRay (v p') → p = p') := by
  rcases hZ with rfl | ⟨q, hq, rfl⟩
  · refine ⟨fun _ => 0, fun y => ?_, fun p _ p' _ y h h' => ?_⟩
    · refine ⟨fun h => ⟨y, h, by simp [negRay_zero]⟩, fun ⟨p, hp, h⟩ => ?_⟩
      rw [negRay_zero, mem_singleton_iff, sub_eq_zero] at h; exact h ▸ hp
    · rw [negRay_zero, mem_singleton_iff, sub_eq_zero] at h h'; exact h ▸ h'
  · refine ⟨fun p => q - p, fun y => ?_, fun p hp p' hp' y h h' => ?_⟩
    · show (∃ p ∈ S, ∃ σ : ℝ, 0 ≤ σ ∧ y = p + σ • (p - q)) ↔ _
      refine exists_congr fun p => and_congr_right fun _ => ?_
      rw [← mem_shadowRays_singleton_iff]; simp [shadowRays]
    · by_contra hne
      exact Set.disjoint_left.1 (hq.2 p hp p' hp' hne) ((mem_shadowRays_singleton_iff q p y).2 h)
        ((mem_shadowRays_singleton_iff q p' y).2 h')

theorem exists_ball_disjoint_or_single_negRay [Fact ShadowRaysGeometry] {U Z S : Set RealFourSpace} (hU : IsOpen U) (hS : S.Finite) (v : RealFourSpace → RealFourSpace)
    (hZ : ∀ y, y ∈ Z ↔ ∃ p ∈ S, y - p ∈ negRay (v p))
    (hdisj : ∀ p ∈ S, ∀ p' ∈ S, ∀ y, y - p ∈ negRay (v p) → y - p' ∈ negRay (v p') → p = p')
    {x : RealFourSpace} (hx : x ∈ U) : ∃ ρ > 0, ball x ρ ⊆ U ∧ ((∀ y ∈ ball x ρ, y ∉ Z) ∨
      ∃ p w, ∀ y ∈ ball x ρ, (y ∈ Z ↔ y - p ∈ negRay w)) := by
  have hC : ∀ p, IsClosed {y : RealFourSpace | y - p ∈ negRay (v p)} := fun p =>
    (isClosed_negRay (v p)).preimage (continuous_id.sub continuous_const)
  by_cases hxZ : x ∈ Z
  · obtain ⟨p, hp, hxp⟩ := (hZ x).1 hxZ
    have hO : IsOpen (U ∩ ⋂ p' ∈ S \ {p}, {y : RealFourSpace | y - p' ∈ negRay (v p')}ᶜ) :=
      hU.inter ((hS.subset sdiff_subset).isOpen_biInter fun p' _ => (hC p').isOpen_compl)
    have hxO : x ∈ U ∩ ⋂ p' ∈ S \ {p}, {y : RealFourSpace | y - p' ∈ negRay (v p')}ᶜ :=
      ⟨hx, mem_iInter₂.2 fun p' hp' hx' => hp'.2 (mem_singleton_iff.2 (hdisj p' hp'.1 p hp x hx' hxp))⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO x hxO
    refine ⟨ρ, hρ, fun y hy => (hball hy).1, Or.inr ⟨p, v p, fun y hy => ?_⟩⟩
    rw [hZ]
    constructor
    · rintro ⟨p', hp', hy'⟩
      by_contra hne
      have hmem : p' ∈ S \ {p} := ⟨hp', fun h => hne (by rw [mem_singleton_iff] at h; exact h ▸ hy')⟩
      exact (mem_iInter₂.1 (hball hy).2 p' hmem) hy'
    · exact fun h => ⟨p, hp, h⟩
  · have hZc : IsClosed Z := by
      have : Z = ⋃ p ∈ S, {y : RealFourSpace | y - p ∈ negRay (v p)} := by ext y; simp [hZ y]
      rw [this]; exact hS.isClosed_biUnion fun p _ => hC p
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hU.inter hZc.isOpen_compl) x ⟨hx, hxZ⟩
    exact ⟨ρ, hρ, fun y hy => (hball hy).1, Or.inl fun y hy => (hball hy).2⟩

theorem eqOn_limUnder_nhdsWithin_compl {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Z B : Set RealFourSpace} (hd : Dense Zᶜ)
    (f h : RealFourSpace → W) (hB : IsOpen B) (hh : ContinuousOn h B) (hhf : EqOn h f (B \ Z)) :
    EqOn (fun y => limUnder (𝓝[Zᶜ] y) f) h B := by
  intro y hy
  have : (𝓝[Zᶜ] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd y)
  have h1 : Tendsto h (𝓝[Zᶜ] y) (𝓝 (h y)) :=
    ((hh.continuousAt (hB.mem_nhds hy)).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : h =ᶠ[𝓝[Zᶜ] y] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hy), self_mem_nhdsWithin] with z hz1 hz2
    exact hhf ⟨hz1, hz2⟩
  exact (h1.congr' h2).limUnder_eq

theorem mem_ball_sub_iff (x p y : RealFourSpace) (ρ : ℝ) : y ∈ ball (x - p) ρ ↔ y + p ∈ ball x ρ := by
  simp only [mem_ball, dist_eq_norm, show y + p - x = y - (x - p) by abel]

theorem gaugeTransform_comp_add {r s : ℕ} (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (p y : RealFourSpace) :
    gaugeTransform (fun z => e (z + p)) (fun z => g (z + p)) (fun z => A (z + p)) y =
      gaugeTransform e g A (y + p) := by
  simp only [gaugeTransform, Frame.directionalDeriv, Frame.basisVector, fderiv_comp_add_right]

theorem gaugeTransform_congr_of_eventuallyEq {r s : ℕ} (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : g =ᶠ[𝓝 x] g') : gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

end ExtensionAcrossRays
end MonopoleEquations
