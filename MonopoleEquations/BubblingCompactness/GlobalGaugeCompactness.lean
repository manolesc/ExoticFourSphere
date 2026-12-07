import MonopoleEquations.BubblingCompactness.GlobalGaugeGluing
open scoped ContDiff Topology Manifold
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open GlobalGaugeGluing LocalSmoothConvergence

theorem globalGaugeLimitExists [Fact LocalLimitCoverExists] [Fact LimitBundleExists] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] : GlobalGaugeLimitExists := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M M' c hP S hfam
  obtain ⟨𝒜', τ, g, c', hcov⟩ := (Fact.out : LocalLimitCoverExists) X r s V P 𝒜 B ι l M M' c hP S hfam
  obtain ⟨B', hB', hT⟩ := (Fact.out : LimitBundleExists) X r s V P 𝒜 B ι l M M' c hP S 𝒜' τ g c' hcov
  have hatlasAdm : 𝒜'.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜'
  obtain ⟨χ, hχ⟩ := hatlasAdm.exists_isPartitionOfUnity
  obtain ⟨-, hN1, hNo, hNs, hN_mem, hNmul, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have href := hcov.refines
  have hSo : IsOpen Sᶜ := hfam.finite_singularSet.isClosed.isOpen_compl
  set k : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s := fun j m => SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) with hk
  set T : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s := fun j m => SpinGaugeMonoid.gaugePart (B'.liftedTransition j m) with hTd
  have kU : ∀ j m, IsSmoothUnitaryOn (k j m) (𝒜'.overlap j m) := fun j m =>
    ⟨((B.contDiffOn_liftedTransition _ _).mono (overlap_subset_of_refines href j m)).snd.snd,
      fun x hx => snd_snd_mem_unitary (B.liftedTransition_mem_unitary _ _ x (overlap_subset_of_refines href j m hx))⟩
  have TU : ∀ j m, IsSmoothUnitaryOn (T j m) (𝒜'.overlap j m) := fun j m =>
    ⟨(B'.contDiffOn_liftedTransition j m).snd.snd, fun x hx => snd_snd_mem_unitary (B'.liftedTransition_mem_unitary j m x hx)⟩
  have hz : ∀ j m o, ∀ x ∈ 𝒜'.overlap j m, x ∈ 𝒜'.overlap j o → x ∈ 𝒜'.chartTargetOver Sᶜ j → ∃ z : GaugeAmbientAlgebra r s,
      (∀ a, z * a = a * z) ∧ k j m x * k m o (𝒜'.transition j m x) = z * k j o x ∧
        T j m x * T m o (𝒜'.transition j m x) = z * T j o x := by
    intro j m o x hm ho hx
    obtain ⟨z, hzK, hev⟩ := B.exists_isIneffectiveCentral_mul_eq (τ j) (τ m) (τ o) x ⟨overlap_subset_of_refines href j m hm, overlap_subset_of_refines href j o ho⟩
    have h1 := hev.self_of_nhds
    rw [transition_eq_of_refines href] at h1
    have hk1 : k j m x * k m o (𝒜'.transition j m x) = z.2.2 * k j o x :=
      congrArg (fun a : SpinGaugeMonoid r s => a.2.2) h1
    have hc := snd_snd_mul_comm_of_central hzK.2.1
    refine ⟨z.2.2, hc, hk1, ?_⟩
    have hy := transition_mem_chartTargetOver 𝒜' hm hx
    have t1 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT j m) x ⟨hm, hx⟩
    have t2 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT m o) _ ⟨hatlasAdm.transition_mem_overlap_of_mem_inter j m o x ⟨hm, ho⟩, hy⟩
    have t3 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT j o) x ⟨ho, hx⟩
    obtain ⟨ρ, hρ, hun⟩ := (hcov.convergesAfterGauge m).eventuallyUnitaryLocally _ hy
    refine tendsto_nhds_unique_of_eventuallyEq (t1.mul t2) (t3.const_mul z.2.2) ?_
    filter_upwards [hun] with n hn
    rw [hatlasAdm.transition_transition j m o x hm]
    exact mul_star_mul_mul_eq_central_mul hc (hn.mem_unitary _ (mem_ball_self hρ)) hk1
  set W : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s := fun j n x =>
    ∑ o, χ o ((𝒜'.chart j).symm x) • (T j o x * g o n (𝒜'.transition j o x) * star (k j o x)) with hW
  set u : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s := fun j n x => GaugeAmbientAlgebra.factorwiseNormalize (W j n x) with hu
  have hinter : ∀ n j m, ∀ x ∈ 𝒜'.overlap j m, x ∈ 𝒜'.chartTargetOver Sᶜ j →
      u j n x * k j m x = T j m x * u m n (𝒜'.transition j m x) := by
    intro n j m x hm hx
    have e : W j n x * k j m x = T j m x * W m n (𝒜'.transition j m x) := by
      simp only [hW, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [chart_symm_transition 𝒜' hm, smul_mul_assoc, mul_smul_comm]
      by_cases h0 : χ o ((𝒜'.chart j).symm x) = 0
      · rw [h0, zero_smul, zero_smul]
      · have ho : x ∈ 𝒜'.overlap j o := ⟨hm.1, hχ.tsupport_subset o (subset_tsupport _ h0)⟩
        obtain ⟨z, hc, h1, h2⟩ := hz j m o x hm ho hx
        rw [hatlasAdm.transition_transition j m o x hm, intertwine_of_mul_eq_central_mul hc ((kU m o).mem_unitary _ (hatlasAdm.transition_mem_overlap_of_mem_inter j m o x ⟨hm, ho⟩))
          ((kU j o).mem_unitary x ho) h1 h2]
    have a1 := hNmul 1 (one_mem _) _ ((kU j m).mem_unitary x hm) (W j n x)
    have a2 := hNmul _ ((TU j m).mem_unitary x hm) 1 (one_mem _) (W m n (𝒜'.transition j m x))
    rw [one_mul, one_mul] at a1
    rw [mul_one, mul_one] at a2
    exact a1.symm.trans (e ▸ a2)
  have hconv : ∀ j, ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) (τ j)) (u j)
      ⟨𝒜'.chartTargetOver Sᶜ j, M'.frame (τ j), c'.potential j, c'.matterField j⟩ := by
    intro j
    have hUo : IsOpen (𝒜'.chartTargetOver Sᶜ j) := hatlasAdm.isOpen_chartImage _ hSo j
    refine convergesAfterGauge_factorwiseNormalize_mul hP (H := fun n x => ∑ o, χ o ((𝒜'.chart j).symm x) •
      (T j o x * star (g j n x * k j o x * star (g o n (𝒜'.transition j o x))))) (hcov.convergesAfterGauge j) ?_ ?_
    · refine tendstoSmoothLocally_of_eqOn_limit (TendstoSmoothLocally.sum Finset.univ
        (g := fun o x => χ o ((𝒜'.chart j).symm x) • (1 : GaugeAmbientAlgebra r s)) hUo fun o _ => ?_)
        (fun x _ => by simp only [← Finset.sum_smul, hχ.sum_eq_one, one_smul])
      refine tendstoSmoothLocally_cutoff_smul (O := 𝒜'.overlap j o) (Z := 𝒜'.chartTargetOver (tsupport (χ o))ᶜ j) hUo
        (hatlasAdm.isOpen_chartImage _ (isClosed_tsupport _).isOpen_compl j)
        ((hatlasAdm.isSmooth_localize (hχ.contMDiff o) j).mono fun y hy => hy.1)
        (fun y hy => image_eq_zero_of_notMem_tsupport hy.2) (fun y hy => ?_) ?_
      · by_cases h : (𝒜'.chart j).symm y ∈ tsupport (χ o)
        · exact Or.inl ⟨hy.1, hχ.tsupport_subset o h⟩
        · exact Or.inr ⟨hy.1, h⟩
      · have h1 := hT j o
        refine tendstoSmoothLocally_of_eqOn_limit ((tendstoSmoothLocally_const h1.isOpen h1.contDiffOn).bilinear
          (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (h1.continuousLinearMap (starCLM r s))) fun y hy => ?_
        exact (Unitary.mul_star_self_of_mem ((TU j o).mem_unitary y hy.1)).symm
    · intro n y hy
      have a := hNmul 1 (one_mem _) _ hy (∑ o, χ o ((𝒜'.chart j).symm y) •
        (T j o y * star (g j n y * k j o y * star (g o n (𝒜'.transition j o y)))))
      rw [one_mul, one_mul] at a
      rw [← a]
      simp only [hu, hW, Finset.sum_mul, smul_mul_assoc, star_mul, star_star, mul_assoc,
        Unitary.star_mul_self_of_mem hy, mul_one]
  set good : ι → Set (Set X) := fun n =>
    {N | IsOpen N ∧ N ⊆ Sᶜ ∧ ∀ j, IsSmoothUnitaryOn (u j n) (𝒜'.chartTargetOver N j)} with hgood
  refine ⟨𝒜', τ, B', u, c', fun n => ⋃₀ good n,
    ⟨hcov.globalCompactnessHypotheses, hcov.refines, hcov.chart_eq_of_mem_singularSet, hcov.isSmooth_potential, hcov.isSmooth_matterField, hconv, hcov.chart_eq_ball_of_mem_singularSet⟩, hB',
    fun n => ⟨isOpen_sUnion fun N hN => hN.1, sUnion_subset fun N hN => hN.2.1⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨m, hm⟩ := 𝒜'.exists_mem_chart_source p
    have hx : 𝒜'.chart m p ∈ 𝒜'.chartTargetOver Sᶜ m :=
      ⟨(𝒜'.chart m).map_source hm, by rw [mem_preimage, (𝒜'.chart m).left_inv hm]; exact hp⟩
    obtain ⟨ρ, hρ, hun⟩ := (hconv m).eventuallyUnitaryLocally _ hx
    set N : Set X := ((𝒜'.chart m).source ∩ 𝒜'.chart m ⁻¹' ball (𝒜'.chart m p) ρ) ∩ Sᶜ with hN
    have hNo' : IsOpen N := ((𝒜'.chart m).isOpen_inter_preimage isOpen_ball).inter hSo
    refine ⟨N, hNo'.mem_nhds ⟨⟨hm, mem_ball_self hρ⟩, hp⟩, hun.mono fun n hn => ?_⟩
    refine subset_sUnion_of_mem ⟨hNo', inter_subset_right, fun j => ?_⟩
    have hov : 𝒜'.chartTargetOver N j ⊆ 𝒜'.overlap j m := fun y hy => ⟨hy.1, hy.2.1.1⟩
    have hmap : MapsTo (𝒜'.transition j m) (𝒜'.chartTargetOver N j) (ball (𝒜'.chart m p) ρ) := fun y hy => hy.2.1.2
    have heq : ∀ y ∈ 𝒜'.chartTargetOver N j, u j n y = T j m y * u m n (𝒜'.transition j m y) * star (k j m y) := by
      intro y hy
      rw [← hinter n j m y (hov hy) ⟨hy.1, hy.2.2⟩, mul_assoc,
        Unitary.mul_star_self_of_mem ((kU j m).mem_unitary y (hov hy)), mul_one]
    refine ⟨ContDiffOn.congr ?_ heq, fun y hy => ?_⟩
    · exact (((TU j m).contDiffOn.mono hov).mul (hn.contDiffOn.comp ((hatlasAdm.contDiffOn_transition j m).mono hov) hmap)).mul
        ((starCLM r s).contDiff.comp_contDiffOn ((kU j m).contDiffOn.mono hov))
    · rw [heq y hy]
      exact mul_mem (mul_mem ((TU j m).mem_unitary y (hov hy)) (hn.mem_unitary _ (hmap hy)))
        (Unitary.star_mem ((kU j m).mem_unitary y (hov hy)))
  · intro n j
    refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨N, hN, hxN⟩ := hx.2
      exact ⟨_, hatlasAdm.isOpen_chartImage N hN.1 j, ⟨hx.1, hxN⟩, (hN.2.2 j).contDiffOn.mono inter_subset_right⟩
    · obtain ⟨N, hN, hxN⟩ := hx.2
      exact (hN.2.2 j).mem_unitary x ⟨hx.1, hxN⟩
  · rintro n j m x ⟨hm, hx, N, hN, hxN⟩
    exact hinter n j m x hm ⟨hx, hN.2.1 hxN⟩

instance instFactGlobalGaugeCompactness
    [Fact LocalLimitCoverExists] [Fact LimitBundleExists] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] : Fact GlobalGaugeLimitExists := ⟨globalGaugeLimitExists⟩

end MonopoleEquations
