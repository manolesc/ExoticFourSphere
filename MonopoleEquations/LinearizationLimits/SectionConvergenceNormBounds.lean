import MonopoleEquations.LinearizationLimits.SectionConvergenceGaugeAction
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionConvergenceModGauge
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {ι : Type} {l : Ultrafilter ι} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem norm_apply_le_of_tendsto (hρ : IsQuotientOrthogonalRep P ρ) {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W}
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a)) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTargetOver (↑S)ᶜ a) {C : ℝ} (hC : ∀ᶠ n in (l : Filter ι), ‖u n a x‖ ≤ C) : ‖u' a x‖ ≤ C := by
  have ht := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hc a) x hx
  obtain ⟨δ, hδ, hev⟩ := hU a x hx
  refine le_of_tendsto ht.norm ?_
  filter_upwards [hev, hC] with n h1 h2
  rw [norm_gaugeAction hρ (h1.mem_unitary x (mem_ball_self hδ))]; exact h2

section
variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [Fact AtlasPropertiesHold]

theorem isNormBoundedBy_of_tendsto (hρ : IsQuotientOrthogonalRep P ρ) (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W} (hu' : 𝒜.IsSmooth u') (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    {C : ℝ} (h : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C) : 𝒜.IsNormBoundedBy u' C := by
  intro a
  refine norm_le_of_forall_notMem_finite ((‹Fact AtlasPropertiesHold›.out 𝒜).isOpen_chartTarget a) (S.finite_toSet.image (𝒜.chart a)) (hu' a).continuousOn
    (fun x hx hxF => ?_)
  exact norm_apply_le_of_tendsto hρ hc hU (mem_chartTargetOver_compl_of_notMem_image hx hxF) (h.mono fun n hn => hn a x hx)

theorem vanishesOn_of_tendsto (hρ : IsQuotientOrthogonalRep P ρ) (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W} (hu' : 𝒜.IsSmooth u') (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    {O : Set X} (hO : IsOpen O) (h : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn O (u n)) : 𝒜.VanishesOn O u' := by
  intro a x hx
  have hA := ‹Fact AtlasPropertiesHold›.out 𝒜
  have := norm_le_of_forall_notMem_finite (hA.isOpen_chartImage O hO a) (S.finite_toSet.image (𝒜.chart a))
    ((hu' a).continuousOn.mono inter_subset_left) (C := 0)
    (fun y hy hyF => norm_apply_le_of_tendsto hρ hc hU (mem_chartTargetOver_compl_of_notMem_image hy.1 hyF)
      (h.mono fun n hn => by rw [hn a y hy, norm_zero])) x hx
  exact norm_le_zero_iff.1 this

theorem exists_isNormBoundedBy_of_vanishesOn (hρ : IsQuotientOrthogonalRep P ρ) (hU : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    {Bn : ι → LiftedPrincipalBundle P 𝒜} {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W}
    (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).associatedCocycle ρ).IsSection (u n)) (hu' : 𝒜.IsSmooth u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') {O : Set X} (hO : IsOpen O) (hSO : ↑S ⊆ O)
    (h : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn O (u n)) : ∃ C, ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C := by
  have hA := ‹Fact AtlasPropertiesHold›.out 𝒜
  have hOc : ∃ C, ∀ᶠ n in (l : Filter ι), ∀ b, ∀ y ∈ 𝒜.chartTarget b, (𝒜.chart b).symm y ∈ Oᶜ → ‖u n b y‖ ≤ C := by
    refine (hO.isClosed_compl.isCompact).induction_on
      (p := fun T => ∃ C, ∀ᶠ n in (l : Filter ι), ∀ b, ∀ y ∈ 𝒜.chartTarget b, (𝒜.chart b).symm y ∈ T → ‖u n b y‖ ≤ C)
      ?_ ?_ ?_ ?_
    · exact ⟨0, Eventually.of_forall fun n b y hy hys => by simp at hys⟩
    · rintro T T' hst ⟨C, hC⟩; exact ⟨C, hC.mono fun n hn b y hy hys => hn b y hy (hst hys)⟩
    · rintro T T' ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨max C D, (hC.and hD).mono fun n hn b y hy hys => ?_⟩
      rcases hys with h1 | h1
      · exact (hn.1 b y hy h1).trans (le_max_left _ _)
      · exact (hn.2 b y hy h1).trans (le_max_right _ _)
    · intro p hp
      have hpS : p ∉ (↑S : Set X) := fun h => hp (hSO h)
      have hpa : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := hA.mem_chart_chartIndex_source p
      have hxU : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart (𝒜.chartIndex p)).map_source hpa
      have hxS : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTargetOver (↑S)ᶜ (𝒜.chartIndex p) := by
        refine ⟨hxU, ?_⟩
        show (𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p) ∈ (↑S : Set X)ᶜ
        rw [(𝒜.chart (𝒜.chartIndex p)).left_inv hpa]; exact hpS
      obtain ⟨ρ1, hρ1, hconv⟩ := (hc (𝒜.chartIndex p)).tendsto_iteratedFDeriv _ hxS 0
      obtain ⟨ρ2, hρ2, hun⟩ := hU (𝒜.chartIndex p) _ hxS
      have hct : ContinuousAt (u' (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p) :=
        (hu' (𝒜.chartIndex p)).continuousOn.continuousAt ((hA.isOpen_chartTarget _).mem_nhds hxU)
      obtain ⟨ρ3, hρ3, hδ⟩ := Metric.continuousAt_iff.1 hct 1 one_pos
      have hδpos : 0 < min ρ1 (min ρ2 ρ3) := lt_min hρ1 (lt_min hρ2 hρ3)
      refine ⟨(𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (min ρ1 (min ρ2 ρ3)),
        mem_nhdsWithin_of_mem_nhds ((((𝒜.chart (𝒜.chartIndex p)).isOpen_inter_preimage isOpen_ball).mem_nhds
          ⟨hpa, mem_ball_self hδpos⟩)), ‖u' (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)‖ + 2, ?_⟩
      filter_upwards [hconv 1 one_pos, hun, hu] with n hn1 hn2 hn3 b y hy hyN
      have hyov : y ∈ 𝒜.overlap b (𝒜.chartIndex p) := ⟨hy, hyN.1⟩
      rw [norm_apply_eq_norm_transition_of_isSection hρ hn3 hyov]
      have hz : 𝒜.transition b (𝒜.chartIndex p) y ∈ ball (𝒜.chart (𝒜.chartIndex p) p) (min ρ1 (min ρ2 ρ3)) := hyN.2
      have hz1 := ball_subset_ball (min_le_left _ _) hz
      have hz2 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
      have hz3 := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
      have e1 := hn1.2 0 le_rfl _ hz1
      rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq] at e1
      have e2 := norm_gaugeAction hρ (hn2.mem_unitary _ hz2) (u n (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) y))
      have e3 := hδ (mem_ball.1 hz3)
      rw [dist_eq_norm] at e3
      have f1 := norm_sub_norm_le (gaugeAction ρ (g n (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) y))
        (u n (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) y))) (u' (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) y))
      have f2 := norm_sub_norm_le (u' (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) y)) (u' (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p))
      linarith
  obtain ⟨C, hC⟩ := hOc
  refine ⟨max 0 C, (hC.and h).mono fun n hn a x hx => ?_⟩
  by_cases hxO : (𝒜.chart a).symm x ∈ O
  · rw [hn.2 a x ⟨hx, hxO⟩, norm_zero]; exact le_max_left _ _
  · exact (hn.1 a x hx hxO).trans (le_max_right _ _)
end

end SectionConvergenceModGauge
end MonopoleEquations
