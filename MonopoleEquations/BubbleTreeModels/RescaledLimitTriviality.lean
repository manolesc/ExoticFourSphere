import MonopoleEquations.BubbleTreeModels.AntiSelfDualEnergyConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open AntiSelfDualEnergyConvergence OffFiniteEquivalenceConvergence in
theorem rescaledLimit_isTrivial [Fact EnergyLossQuantizedAtFinitePoints] [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold]
    [Fact LeftRightMulIsDoubleCover] : TendstoTreeOfConvergesWithoutBubbles := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p k ι l z χ z₀ χ₀ hcfg hR hχ ch'
  have hP : P.IsQuaternionicUnitary := hSet.isAdmissible
  have hadm : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hfr : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric z₀.time).frame a) :=
    fun a => tendstoSmoothLocally_comp_tendsto (hadm.isOpen_chartTarget a) (fun q : ℝ × RealFourSpace => (𝒟.metric q.1).frame a q.2) (𝒟.isSmoothFamily_metric a)
      (fun n => (z n).time) z₀.time hR.tendsto_time
  have hGC : ∀ a, ConvergesAfterGauge P (l : Filter ι) (fun n => (𝒟.metric (z n).time).localConfiguration (z n).configuration a)
      (fun _ _ => (1 : GaugeAmbientAlgebra r s))
      ⟨𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a, (𝒟.metric z₀.time).frame a, z₀.configuration.potential a, z₀.configuration.matterField a⟩ := fun a => by
    have hU := chartDomain_compl_empty_eq 𝒜 a
    refine ⟨?_, ?_, hR.eventuallyUnitary a, ?_, hR.tendsto_potential a, hR.tendsto_matterField a⟩
    · show Frame.IsSmoothOn _ (𝒜.chartTargetOver _ a); rw [hU]; exact (𝒟.metric z₀.time).frame_isSmoothOn a
    · intro x hx
      have hx' : x ∈ 𝒜.chartTarget a := by rw [← hU]; exact hx
      obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (hadm.isOpen_chartTarget a) x hx'
      exact ⟨ρ, hρ, hcfg.mono fun n hn =>
        ⟨isSmoothOn_mono ((𝒟.metric (z n).time).frame_isSmoothOn a) isOpen_ball hb, (hn.isConnection.smooth a).mono hb,
          (hn.isSmoothSection.1 a).mono hb⟩⟩
    · show TendstoSmoothLocally _ (𝒜.chartTargetOver _ a) _ _; rw [hU]; exact hfr a
  have hconv : ConvergesChartwiseOff (l : Filter ι) (𝒟.metric z₀.time) (Bn := fun _ => B) (fun n => 𝒟.metric (z n).time)
      (fun n => (z n).configuration) (↑(∅ : Finset X)) (fun _ _ _ => 1) z₀.configuration :=
    ⟨⟨hfr, hcfg.mono fun n hn => ⟨⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩, hn⟩⟩,
      Finset.finite_toSet _, hR.limit_isConfiguration.isConnection.smooth, hR.limit_isConfiguration.isSmoothSection.1, hGC⟩
  obtain ⟨m, -, -, hlim, -⟩ := (Fact.out : EnergyLossQuantizedAtFinitePoints) X r s V P 𝒜 B ι l (𝒟.metric z₀.time) (fun _ => B)
    (fun n => 𝒟.metric (z n).time) (fun n => (z n).configuration) hP ∅ (fun _ _ _ => 1) z₀.configuration B (𝒟.metric z₀.time) hconv rfl
    hR.limit_isConfiguration (fun q hq => absurd hq (Finset.notMem_empty q))
  refine
    { tendsto_base := hR
      energy_atoms := ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun φ hφ f => ?_⟩
      mem_iff_exists_vertex := fun x => ⟨fun hx => absurd hx (Finset.notMem_empty x), fun ⟨v, _⟩ => v.elim0⟩
      scale_pos_and_tendsto := fun v => v.elim0
      child_scale_and_centre := fun v => v.elim0
      gauge_unitNear := fun v => v.elim0
      tendsto_rescaled_potential := fun v => v.elim0
      tendsto_rescaled_energy := fun v => v.elim0
      root_energy_eq_sum_multiplicities := fun v => v.elim0
      exists_single_atom_of_far := ?_
      tendsto_base_sections := fun i => ⟨?_, (hχ i).2⟩
      tendsto_bubble_sections := fun _ v => v.elim0
      tendsto_neck_transport := fun v => v.elim0
      tendsto_root_neck_transport := fun v => v.elim0 }
  · obtain ⟨h1, h2⟩ := hlim φ hφ f
    refine ⟨h1, ?_⟩
    simp only [Finset.sum_empty, add_zero] at h2 ⊢
    exact h2
  · intro l' hl' a y μ y₀ hy₀ hy hμ0 hμ _
    refine ⟨0, 0, fun φ hφc hφs => ?_⟩
    rw [zero_mul]
    have hy₀' : y₀ ∈ 𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a := by rw [chartDomain_compl_empty_eq]; exact hy₀
    have hfac := ((Fact.out : GaugeInvariantsConverge) r s V P 0 hP ι l _ _ _ (hGC a)).2.2.2.2.2.1
    have hEf : ∀ f, ∃ C, ∀ᶠ q in 𝓝 y₀ ×ˢ (l : Filter ι),
        ‖factorNormSq f (antiSelfDualFieldStrength ((𝒟.metric (z q.2).time).frame a) ((z q.2).configuration.potential a) q.1)‖ ≤ C :=
      fun f => exists_eventually_norm_le_of_smoothConv (hfac f).2 hy₀'
    choose Cf hCf using hEf
    have hE : ∀ᶠ q in 𝓝 y₀ ×ˢ (l' : Filter ι),
        antiSelfDualEnergyDensity ((𝒟.metric (z q.2).time).frame a) ((z q.2).configuration.potential a) q.1 ≤ ∑ f, Cf f := by
      filter_upwards [Filter.prod_mono le_rfl hl' (Filter.eventually_all.2 hCf)] with q hq
      rw [antiSelfDualEnergyDensity_eq_sum_factor]
      exact Finset.sum_le_sum fun f _ => (Real.le_norm_self _).trans (hq f)
    obtain ⟨C', hC'⟩ := exists_eventually_norm_le_of_smoothConv (hfr a) hy₀
    have hF : ∀ᶠ n in (l' : Filter ι), ‖(𝒟.metric (z n).time).frame a (y n)‖ ≤ C' :=
      (hy.prodMk (tendsto_id.mono_right hl')).eventually hC'
    exact tendsto_integral_rescaledEnergy_zero (fun n => (𝒟.metric (z n).time).frame a) (fun n => (z n).configuration.potential a) y μ y₀ _ _ hE hF hy hμ0 hμ
      (Fact.out : LeftRightMulIsDoubleCover).2.1 φ hφc hφs
  · intro a
    have h := (hχ i).1 a
    simp only [hP.groupAction_one]
    exact h

instance instFactTrivializationsConverge
    [Fact EnergyLossQuantizedAtFinitePoints] [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] :
    Fact TendstoTreeOfConvergesWithoutBubbles := ⟨rescaledLimit_isTrivial⟩

end MonopoleEquations
