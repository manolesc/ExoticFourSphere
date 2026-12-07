import MonopoleEquations.BubbleTreeModels.PerturbedSectionNondegenerate
open scoped ContDiff Topology
open Metric Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy
namespace ChartBumpFamily

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O) {a : ℝ}

theorem perturbedSectionInChart_chart_eq (w : Fin D.card → StandardInnerSpace r) (b : Fin D.card) (y : Y) (hys : y ∈ (K.chart (D.chartIndex b)).source)
    (ht : K.time y = a) : D.perturbedSectionInChart a b w (K.chart (D.chartIndex b) y).2 = K.localSection (D.chartIndex b) y + D.perturbation w (D.chartIndex b) y := by
  have hsy : (K.chart (D.chartIndex b)).symm (a, (K.chart (D.chartIndex b) y).2) = y := by
    rw [← chart_eq_mk_of_time_eq K a _ hys ht, (K.chart _).left_inv hys]
  simp only [perturbedSectionInChart, hsy]

theorem sliceDetFDeriv_perturb_eq (w : Fin D.card → StandardInnerSpace r) (b : Fin D.card) (y : Y) (ht : K.time y = a) :
    (K.perturb (D.perturbation w) (D.isCompactSupportSection_perturbation w)).sliceDetFDeriv (D.chartIndex b) y = (fderiv ℝ (D.perturbedSectionInChart a b w) (K.chart (D.chartIndex b) y).2).det := by
  have e : (K.perturb (D.perturbation w) (D.isCompactSupportSection_perturbation w)).time y = a := ht
  unfold FibredBundleSection.sliceDetFDeriv
  rw [e]; rfl

theorem isRegularSlice_perturb (hB : ChartIndependentSignAndContinuity) (hZ : IsCompact (K.sliceZeros a)) (hZP : K.sliceZeros a ⊆ ⋃ b, D.plateau b)
    {η : ℝ}
    (hη : ∀ y, K.time y = a → y ∈ ⋃ b, tsupport (D.bump b) → y ∉ ⋃ b, D.plateau b → η ≤ ‖K.localSection (K.chartIndexAt y) y‖)
    (w : Fin D.card → StandardInnerSpace r) (hw : ∑ b, ‖w b‖ < η) (hgood : ∀ b, w ∉ D.badParameterMap a b '' D.criticalSet a b) :
    (K.perturb (D.perturbation w) (D.isCompactSupportSection_perturbation w)).IsRegularSlice a := by
  set Kp := K.perturb (D.perturbation w) (D.isCompactSupportSection_perturbation w) with hKp
  have hidx : ∀ y, y ∈ (K.chart (K.chartIndexAt y)).source := fun y => (K.exists_mem_chart_source y).choose_spec
  have hpiece : ∀ y ∈ Kp.sliceZeros a, ∃ b, y ∈ D.plateau b ∧ Kp.localSection (D.chartIndex b) y = 0 := by
    intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 (D.mem_plateau_of_mem_sliceZeros_perturb hZP hη w hw y hy)
    refine ⟨b, hb, ?_⟩
    rw [Kp.localSection_eq_transition_apply (D.chartIndex b) (Kp.chartIndexAt y) y ⟨D.plateau_subset_chart_source b hb, hidx y⟩]
    rw [show Kp.localSection (Kp.chartIndexAt y) y = 0 from hy.2, map_zero]
  have hnd : ∀ y ∈ Kp.sliceZeros a, ∀ b, y ∈ D.plateau b → Kp.localSection (D.chartIndex b) y = 0 →
      (fderiv ℝ (D.perturbedSectionInChart a b w) (K.chart (D.chartIndex b) y).2).det ≠ 0 := fun y hy b hb h0 =>
    D.det_fderiv_perturbedSectionInChart_ne_zero hB w hgood b y hy.1 hb (by rw [D.perturbedSectionInChart_chart_eq w b y (D.plateau_subset_chart_source b hb) hy.1]; exact h0)
  have hiso : ∀ y ∈ Kp.sliceZeros a, ∃ N ∈ 𝓝 y, ∀ z ∈ N, z ∈ Kp.sliceZeros a → z = y := by
    intro y hy
    obtain ⟨b, hb, h0⟩ := hpiece y hy
    set i := D.chartIndex b
    have hys : y ∈ (K.chart i).source := D.plateau_subset_chart_source b hb
    set u0 := (K.chart i y).2
    have hu0 : u0 ∈ D.chartSliceDomain a b := by
      show (a, u0) ∈ (K.chart i).target
      rw [← chart_eq_mk_of_time_eq K a i hys hy.1]; exact (K.chart i).map_source hys
    have hdet := hnd y hy b hb h0
    have hker : LinearMap.ker (fderiv ℝ (D.perturbedSectionInChart a b w) u0 : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) = ⊥ := by
      by_contra hne
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
    obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
    have hev : ∀ᶠ u in 𝓝[≠] u0, D.perturbedSectionInChart a b w u ≠ 0 :=
      (D.differentiableAt_perturbedSectionInChart a b w hu0).hasFDerivAt.eventually_ne ⟨C, hC⟩
    have hV := eventually_nhdsWithin_iff.1 hev
    refine ⟨(K.chart i).source ∩ K.chart i ⁻¹' (Prod.snd ⁻¹' {u | u ∈ ({u0}ᶜ : Set (StandardInnerSpace r)) → D.perturbedSectionInChart a b w u ≠ 0}),
      inter_mem ((K.chart i).open_source.mem_nhds hys)
        (((K.chart i).continuousAt hys).preimage_mem_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds hV)), ?_⟩
    rintro z ⟨hzs, hzV⟩ hz
    have hz0 : Kp.localSection i z = 0 := by
      rw [Kp.localSection_eq_transition_apply i (Kp.chartIndexAt z) z ⟨hzs, hidx z⟩, show Kp.localSection (Kp.chartIndexAt z) z = 0 from hz.2, map_zero]
    have hG : D.perturbedSectionInChart a b w (K.chart i z).2 = 0 := by rw [D.perturbedSectionInChart_chart_eq w b z hzs hz.1]; exact hz0
    have huz : (K.chart i z).2 = u0 := by
      by_contra hne
      exact hzV hne hG
    have : K.chart i z = K.chart i y := by
      rw [chart_eq_mk_of_time_eq K a i hzs hz.1, chart_eq_mk_of_time_eq K a i hys hy.1, huz]
    exact (K.chart i).injOn hzs hys this
  have hcpt : IsCompact (Kp.sliceZeros a) := by
    have hcl : IsClosed (Kp.sliceZeros a) := by
      have e : Kp.sliceZeros a = {y | Kp.time y = a} ∩ {y | ‖Kp.localSection (Kp.chartIndexAt y) y‖ = 0} := by
        ext y; simp [FibredBundleSection.sliceZeros]
      rw [e]
      exact (isClosed_eq (hB r Y Kp).1 continuous_const).inter
        (isClosed_eq (hB r Y Kp).2.1 continuous_const)
    refine ((isCompact_iUnion D.isCompact_tsupport_bump).union hZ).of_isClosed_subset hcl fun y hy => ?_
    by_cases hT : y ∈ ⋃ b, tsupport (D.bump b)
    · exact Or.inl hT
    · refine Or.inr ⟨hy.1, ?_⟩
      have h := hy.2
      change K.localSection (K.chartIndexAt y) y + D.perturbation w (K.chartIndexAt y) y = 0 at h
      rwa [D.perturbation_eq_zero_of_not_mem_tsupport w _ y hT, add_zero] at h
  refine ⟨?_, fun y hy => ?_⟩
  · choose! N hN hNz using hiso
    obtain ⟨t, ht⟩ := hcpt.elim_nhds_subcover' (fun y _ => N y) (fun y hy => hN y hy)
    refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht hz)
    exact ⟨y, hyt, (hNz y y.2 z hzy hz).symm⟩
  · obtain ⟨b, hb, h0⟩ := hpiece y hy
    have h1 := (hB r Y Kp).2.2.2.1 (D.chartIndex b) (Kp.chartIndexAt y) y ⟨D.plateau_subset_chart_source b hb, hidx y⟩ h0
    rw [D.sliceDetFDeriv_perturb_eq w b y hy.1] at h1
    intro hj
    rw [hj, sign_zero, sign_eq_zero_iff] at h1
    exact hnd y hy b hb h0 h1

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
