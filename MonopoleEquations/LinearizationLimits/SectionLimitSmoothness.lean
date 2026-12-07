import MonopoleEquations.LinearizationLimits.ExtendedTransportConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionLimitModGauge
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem mem_chartTargetOver_compl_of_not_mem_image {S : Finset X} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hxF : x ∉ (𝒜.chart a) '' (↑S : Set X)) :
    x ∈ 𝒜.chartTargetOver (↑S)ᶜ a :=
  ⟨hx, fun hS => hxF ⟨_, hS, (𝒜.chart a).right_inv hx⟩⟩

theorem finite_image_chart (S : Finset X) (a : Fin 𝒜.numCharts) : ((𝒜.chart a) '' (↑S : Set X)).Finite := S.finite_toSet.image _

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem isSmoothSection_and_unique_of_tendstoSectionsModGauge [Fact TendstoSmoothLocallyProperties] (hA : 𝒜.IsAdmissible) {B : LiftedPrincipalBundle P 𝒜}
    {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hρ : IsQuotientOrthogonalRep P ρ) {ι : Type} {l : Ultrafilter ι} (Bn : ι → B.EquivalentOffFinite) (B' : B.EquivalentOffFinite)
    (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hunit : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
    (hk : ∀ a b, TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (SpinGaugeMonoid.gaugePart (B'.1.liftedTransition a b)))
    (u : ι → 𝒜.LocalFamily W) (u' : 𝒜.LocalFamily W) (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n))
    (hu' : 𝒜.IsSmooth u') (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') :
    (B'.1.associatedCocycle ρ).IsSmoothSection u' ∧ ∀ u'', 𝒜.IsSmooth u'' → TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u'' → 𝒜.EqOnTargets u'' u' := by
  refine ⟨⟨hu', fun a b x hx => ?_⟩, fun u'' hu'' hc'' a => ?_⟩
  · have hov := hA.overlap_subset a b
    have hcg : ContinuousOn (fun x => (B'.1.associatedCocycle ρ) a b x (u' b (𝒜.transition a b x))) (𝒜.overlap a b) :=
      (hρ.contDiff.continuous.comp_continuousOn (B'.1.contDiffOn_liftedTransition a b).continuousOn).clm_apply
        ((hu' b).continuousOn.comp (hA.contDiffOn_transition a b).continuousOn
          fun y hy => hA.overlap_subset b a (hA.transition_mem_overlap a b y hy))
    refine eqOn_of_eq_off_finite (hA.isOpen_overlap a b) (finite_image_chart S a) ((hu' a).continuousOn.mono hov) hcg
      (fun x hx hxF => ?_) hx
    have hxS := mem_chartTargetOver_compl_of_not_mem_image (hov hx) hxF
    obtain ⟨hyS, -⟩ := transition_mem_chartTargetOver (Ω := (↑S)ᶜ) hx hxS.2
    set y := 𝒜.transition a b x with hy
    have t1 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hc a) x hxS
    have t2 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hc b) y hyS
    have t3 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hk a b) x ⟨hx, hxS⟩
    have tT : Tendsto (fun n => (((B'.1.liftedTransition a b x).1, (B'.1.liftedTransition a b x).2.1,
        g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b y)) : SpinGaugeMonoid r s)) (l : Filter ι)
        (𝓝 (B'.1.liftedTransition a b x)) := by
      have := tendsto_const_nhds (x := (B'.1.liftedTransition a b x).1) |>.prodMk_nhds
        (tendsto_const_nhds (x := (B'.1.liftedTransition a b x).2.1) |>.prodMk_nhds t3)
      simpa [SpinGaugeMonoid.gaugePart] using this
    have hbil := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((hρ.contDiff.continuous.tendsto _).comp tT).prodMk_nhds t2)
    obtain ⟨ρ1, hρ1, hU1⟩ := hunit a x hxS
    obtain ⟨ρ2, hρ2, hU2⟩ := hunit b y hyS
    have hev : ∀ᶠ n in (l : Filter ι), gaugeAction ρ (g n a x) (u n a x) = ρ (((B'.1.liftedTransition a b x).1, (B'.1.liftedTransition a b x).2.1,
        g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b y)) : SpinGaugeMonoid r s) (gaugeAction ρ (g n b y) (u n b y)) := by
      filter_upwards [hu, hU1, hU2] with n hn h1 h2
      have hga : g n a x ∈ unitary (GaugeAmbientAlgebra r s) := h1.mem_unitary x (mem_ball_self hρ1)
      have hgb : g n b y ∈ unitary (GaugeAmbientAlgebra r s) := h2.mem_unitary y (mem_ball_self hρ2)
      have hsb : star (g n b y) ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem hgb
      have hkn := (Bn n).1.liftedTransition_mem_unitary a b x hx
      have e0 : ρ (1, 1, star (g n b y)) (ρ (1, 1, g n b y) (u n b y)) = u n b y := by
        rw [← ContinuousLinearMap.mul_apply, ← hρ.map_mul _ (mk_one_one_mem_unitary hsb) _ (mk_one_one_mem_unitary hgb)]
        have : ((1, 1, star (g n b y)) : SpinGaugeMonoid r s) * (1, 1, g n b y) = 1 :=
          Prod.ext (by simp) (Prod.ext (by simp) (Unitary.star_mul_self_of_mem hgb))
        rw [this, hρ.map_one]; rfl
      have e1 := hρ.map_mul _ hkn _ (mk_one_one_mem_unitary hsb)
      have e2 := hρ.map_mul _ (mk_one_one_mem_unitary hga) _ (mul_mem hkn (mk_one_one_mem_unitary hsb))
      have hs1 := (Bn n).2.1 a b x hx
      have hs2 := B'.2.1 a b x hx
      have hsec : u n a x = ρ ((Bn n).1.liftedTransition a b x) (u n b y) := hn.2 a b x hx
      show ρ (1, 1, g n a x) (u n a x) = ρ (((B'.1.liftedTransition a b x).1, (B'.1.liftedTransition a b x).2.1,
        g n a x * SpinGaugeMonoid.gaugePart ((Bn n).1.liftedTransition a b) x * star (g n b y)) : SpinGaugeMonoid r s) (ρ (1, 1, g n b y) (u n b y))
      calc ρ (1, 1, g n a x) (u n a x)
          = ρ (1, 1, g n a x) (ρ ((Bn n).1.liftedTransition a b x) (ρ (1, 1, star (g n b y))
              (ρ (1, 1, g n b y) (u n b y)))) := by rw [hsec, e0]
        _ = ρ (((1, 1, g n a x) : SpinGaugeMonoid r s) * ((Bn n).1.liftedTransition a b x * (1, 1, star (g n b y))))
              (ρ (1, 1, g n b y) (u n b y)) := by rw [e2, e1]; rfl
        _ = _ := ?_
      congr 2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [hs1.1, hs2.1]
      · simp [hs1.2, hs2.2]
      · simp [SpinGaugeMonoid.gaugePart, mul_assoc]
    exact tendsto_nhds_unique t1 (hbil.congr' (hev.mono fun n hn => hn.symm))
  · refine eqOn_of_eq_off_finite (hA.isOpen_chartTarget a) (finite_image_chart S a) (hu'' a).continuousOn (hu' a).continuousOn
      fun x hx hxF => ?_
    have hxS := mem_chartTargetOver_compl_of_not_mem_image hx hxF
    exact tendsto_nhds_unique (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hc'' a) x hxS) (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hc a) x hxS)

end SectionLimitModGauge

theorem limitIsSmoothSection [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] : LimitIsSmoothSection := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP _ ι l Bn tn cn B' t' c' S g hR _ W _ _ _ ρ hρ u u' hu hu' hc
  exact SectionLimitModGauge.isSmoothSection_and_unique_of_tendstoSectionsModGauge ((@Fact.out AtlasPropertiesHold _) 𝒜) hρ Bn B' S g hR.eventuallyUnitary hR.tendsto_transition u u' hu hu' hc

instance instFactSectionLimits [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] : Fact LimitIsSmoothSection :=
  ⟨limitIsSmoothSection⟩

end MonopoleEquations
