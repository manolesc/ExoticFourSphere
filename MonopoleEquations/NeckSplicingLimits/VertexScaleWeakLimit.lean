import MonopoleEquations.NeckSplicingLimits.MassConcentrationNearPoint
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeMeasureConvergence

lemma forestDensityProfiles_abs {ι J : Type} {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace}
    {z : J → ι → RealFourSpace} {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ}
    {u' : J → RealFourSpace → ℝ} (hD : ForestDensityProfiles l par att base z lam L u u') (hpos : ∀ v n, 0 < lam v n) :
    ForestDensityProfiles l par att base z lam L (fun w n x => |u w n x|) (fun w y => |u' w y|) where
  density_eq_of_parent v w h := by simp only [hD.density_eq_of_parent v w h]
  exists_continuousOn_ball v := by
    obtain ⟨ρ, hρ, h⟩ := hD.exists_continuousOn_ball v
    exact ⟨ρ, hρ, h.mono fun n hn => hn.abs⟩
  tendstoUniformlyOn_rescaledDensity v K hK hKc := by
    have h := hD.tendstoUniformlyOn_rescaledDensity v K hK hKc
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn y hy
    have := hn y hy
    rw [Real.dist_eq] at this ⊢
    rw [show lam v n ^ 4 * |u v n (affineRescale (z v n) (lam v n) (L v n) y)| =
      |lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) y)| by
        rw [abs_mul, abs_of_pos (by have := hpos v n; positivity : 0 < lam v n ^ 4)]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt this
  integrable_profile v := (hD.integrable_profile v).abs
  no_mass_on_neck v := by
    intro η hη
    obtain ⟨R, hR, δ, hδ, h⟩ := hD.no_mass_on_neck v η hη
    exact ⟨R, hR, δ, hδ, h.mono fun n hn => ⟨hn.1.abs, by simpa only [abs_abs] using hn.2⟩⟩

end BubbleTreeMeasureConvergence

open BubbleTreeMeasureConvergence in
theorem vertexScaleWeakLimit_holds [Fact SubtreeMassConcentration] : VertexScaleWeakLimit := by
  intro ι J _ _ l par att base z lam L L₀ hT u u' hD v φ hφ hφs
  have hTB : SubtreeMassConcentration := Fact.out
  have hpos : ∀ w n, 0 < lam w n := fun w n => (hT.shrinkingAffineChart w).scale_pos n
  have hDa := forestDensityProfiles_abs hD hpos
  set C : Finset J := Finset.univ.filter (fun c => par c = some v) with hCdef
  have hCm : ∀ c, c ∈ C ↔ par c = some v := fun c => by simp [hCdef]
  rw [← Finset.sum_filter]
  set tm := subtreeMass par (fun w => ∫ y, u' w y) with htm
  set tm' := subtreeMass par (fun w => ∫ y, |u' w y|) with htm'
  set D := |(L₀ v).det| with hDdef
  refine tendsto_integral_mul_of_concentration C att ?_ _ (u' v) tm (∑ c ∈ C, |2 / D * (D * tm' c + 1)|) φ hφ hφs (hD.integrable_profile v)
    ?_ ?_ ?_
  · intro c hc d hd hcd
    by_contra hne
    exact hT.attachment_ne_of_siblings c d v hne ((hCm c).1 hc) ((hCm d).1 hd) hcd
  · intro K hK hKc
    refine hD.tendstoUniformlyOn_rescaledDensity v K ?_ hKc
    intro y hy hy'
    obtain ⟨c, hc, rfl⟩ := hy'
    exact hK hy ⟨c, (hCm c).2 hc, rfl⟩
  · intro c hc η hη r hr
    have hpc := (hCm c).1 hc
    obtain ⟨_, hdeq, _, yc, hyc, hzc⟩ := hT.compatible_of_parent c v hpc
    have hpl : parentScale par lam c = lam v := by funext n; simp [parentScale, hpc]
    have hC1 := (hTB ι J l par att base z lam L L₀ hT u u' hD c).1
    have hC2 := (hTB ι J l par att base z lam L L₀ hT _ _ hDa c).1
    rw [hpl, hdeq, hD.density_eq_of_parent c v hpc] at hC1
    rw [hpl, hdeq] at hC2
    have hC2' : MassConcentratesAt (l : Filter ι) (fun n x => |u v n x|) (z c) (lam v) (D * tm' c) := by
      have := hC2
      simp only [hD.density_eq_of_parent c v hpc] at this
      exact this
    obtain ⟨s, hs, hev⟩ := exists_set_mass_near_of_massConcentratesAt (z v) (lam v) (L v) (L₀ v) (hT.shrinkingAffineChart v).tendsto_linearPart (hT.shrinkingAffineChart v).isInvertible_limitLinearPart (hpos v)
      (z c) yc (att c) hyc hzc (u v) (tm c) (tm' c) hC1 hC2' η hη r hr
    refine ⟨s, hs, hev.mono fun n ⟨S, h1, h2, h3, h4, h5⟩ => ⟨S, h1, h2, h3, h4, h5.trans ?_⟩⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |2 / D * (D * tm' c + 1)|)
      (fun _ _ => abs_nonneg _) hc)
  · obtain ⟨ρ, hρ, hc⟩ := hD.exists_continuousOn_ball v
    exact fun R => eventually_integrableOn_rescaled_closedBall (z v) (lam v) (L v) (base v) (L₀ v) (hT.shrinkingAffineChart v) (u v) ρ hρ hc R

instance instFactVertexScaleWeakLimit [Fact SubtreeMassConcentration] : Fact VertexScaleWeakLimit := ⟨vertexScaleWeakLimit_holds⟩

end MonopoleEquations
