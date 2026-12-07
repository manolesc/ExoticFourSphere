import MonopoleEquations.BubblingCompactness.PartitionAveragedGaugeSmoothness
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open PartitionAveragedGauge

theorem nearbyBundlesGaugeIsomorphic [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] :
    NearbyBundlesGaugeIsomorphic := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M' Bn M c hP S g B' hS hsib hB' hun hT Ω hΩo hΩc
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  obtain ⟨-, hN1, hNo, hNs, hNmem, hNmul, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have hSo : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  have hΩS : Ω ⊆ Sᶜ := subset_closure.trans hΩc
  set C : Fin 𝒜.numCharts → Set RealFourSpace := fun o => 𝒜.chart o '' (closure Ω ∩ tsupport (χ o)) with hCdef
  have hC : ∀ o, IsCompact (C o) ∧ C o ⊆ 𝒜.chartTargetOver Sᶜ o := by
    intro o
    have hsub : closure Ω ∩ tsupport (χ o) ⊆ (𝒜.chart o).source := inter_subset_right.trans (hχ.tsupport_subset o)
    refine ⟨(hA.isCompact_image_chart o _ (isClosed_closure.inter (isClosed_tsupport _)) hsub).1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(𝒜.chart o).map_source (hsub hp), by
      rw [mem_preimage, (𝒜.chart o).left_inv (hsub hp)]; exact hΩc hp.1⟩
  choose G hGo hCG hGev using fun o => exists_open_eventually_isSmoothUnitaryOn_of_isCompact (hun o) (hC o).2 (hC o).1
  have hHu : ∀ o, ∀ᶠ n in (l : Filter ι), ∀ y ∈ C o, dist 1 (partitionAveragedAdjointGauge χ B' (Bn n) (g n) o y) < 1 := by
    intro o
    have hu := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (GaugeAmbientAlgebra r s) (𝒜.chartTargetOver Sᶜ o) _ (fun _ => 1)).1 l
      (tendstoSmoothLocally_partitionAveragedAdjointGauge hA hχ hSo hT o)).2.2.2.1 (C o) (hC o).2 (hC o).1).1
    exact Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos
  have hnb1 : (1 : GaugeAmbientAlgebra r s) ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := ⟨1, one_mem _, by simp⟩
  set u : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun n a x => GaugeAmbientAlgebra.factorwiseNormalize (partitionAveragedGauge χ B' (Bn n) (g n) a x) with hu
  refine ⟨u, ?_, fun a => ?_⟩
  · filter_upwards [hsib, Filter.eventually_all.2 hGev, Filter.eventually_all.2 hHu]
      with n h1 h2 h3
    have hnb : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, partitionAveragedGauge χ B' (Bn n) (g n) a x ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := by
      intro a x hx
      have hsum : ∑ o, χ o ((𝒜.chart a).symm x) ≠ 0 := by rw [hχ.sum_eq_one]; exact one_ne_zero
      obtain ⟨o₀, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have hp0 : (𝒜.chart a).symm x ∈ tsupport (χ o₀) := subset_tsupport _ h0
      have hx0 : x ∈ 𝒜.overlap a o₀ := ⟨hx.1, hχ.tsupport_subset o₀ hp0⟩
      have hyC : 𝒜.transition a o₀ x ∈ C o₀ := ⟨_, ⟨subset_closure hx.2, hp0⟩, rfl⟩
      have hgu := (h2 o₀).mem_unitary _ (hCG o₀ hyC)
      rw [partitionAveragedGauge_eq_of_mem_overlap hA hχ h1 hB' hx0 hgu]
      exact mul_mul_mul_star_mem_unitaryThickening (gaugePart_mem_unitary (B'.liftedTransition_mem_unitary a o₀ x hx0)) hgu (gaugePart_mem_unitary ((Bn n).liftedTransition_mem_unitary a o₀ x hx0))
        (h3 o₀ _ hyC)
    refine ⟨fun a => ⟨?_, fun x hx => hNmem _ (hnb a x hx)⟩, ?_⟩
    · exact hNs.comp (contDiffOn_partitionAveragedGauge hA hχ hGo hCG (fun o => (h2 o).contDiffOn) a) (hnb a)
    · rintro a b x ⟨hb, -⟩
      exact factorwiseNormalize_partitionAveragedGauge_intertwines hA hχ h1 hB' hb
  · have hUo : IsOpen (𝒜.chartTargetOver Ω a) := hA.isOpen_chartImage _ hΩo a
    have hsub : 𝒜.chartTargetOver Ω a ⊆ 𝒜.chartTargetOver Sᶜ a := fun x hx => ⟨hx.1, hΩS hx.2⟩
    have hH := tendstoSmoothLocally_mono (tendstoSmoothLocally_partitionAveragedAdjointGauge hA hχ hSo hT a) hUo hsub
    have hNH := (hH.comp_contDiffOn (hNo 1) hNs (fun _ _ => hnb1)).congr_of_forall_eq (fun _ _ => rfl)
      (fun _ => (hN1 1 (one_mem _)).2.1)
    refine tendstoSmoothLocally_of_local hUo fun x hx => ?_
    obtain ⟨ρ, hρ, hev⟩ := hun a x (hsub hx)
    refine ⟨ball x ρ ∩ 𝒜.chartTargetOver Ω a, isOpen_ball.inter hUo, ⟨mem_ball_self hρ, hx⟩, _,
      tendstoSmoothLocally_mono hNH (isOpen_ball.inter hUo) inter_subset_right, hev.mono fun n hn y hy => ?_⟩
    have hgu := hn.mem_unitary y hy.1
    have e := hNmul 1 (one_mem _) (star (g n a y)) (Unitary.star_mem hgu)
      (partitionAveragedGauge χ B' (Bn n) (g n) a y)
    rw [one_mul, one_mul, partitionAveragedGauge_mul_star] at e
    exact e.symm

instance instFactNearbyBundlesGaugeIsomorphic
    [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] :
    Fact NearbyBundlesGaugeIsomorphic := ⟨nearbyBundlesGaugeIsomorphic⟩

end MonopoleEquations
