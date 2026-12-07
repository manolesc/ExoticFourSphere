import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorLimit
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem tendsto_continuousLinearMap_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : Filter ι} {f : ι → E →L[ℝ] F} {g : ι → E} {f0 : E →L[ℝ] F} {g0 : E}
    (hf : Tendsto f l (𝓝 f0)) (hg : Tendsto g l (𝓝 g0)) :
    Tendsto (fun n => f n (g n)) l (𝓝 (f0 g0)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (f0, g0)).comp (hf.prodMk_nhds hg)

theorem exists_bound_integral_norm_sq_of_weighted (l : Filter ι) (U : Set RealFourSpace) (u : ι → RealFourSpace → W) (μ : RealFourSpace → ℝ) (E : ℝ)
    (hμc : ContinuousOn μ U) (hμp : ∀ x ∈ U, 0 < μ x)
    (hE : ∀ Q ⊆ U, IsCompact Q → ∀ η > 0, ∀ᶠ n in l, (∫ y in Q, ‖u n y‖ ^ 2 * μ y) ≤ E + η) :
    ∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, (∫ x in K, ‖u n x‖ ^ 2) ≤ C := by
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, Eventually.of_forall fun n => by simp⟩
  obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn hne (hμc.mono hK)
  have hm : 0 < μ x0 := hμp x0 (hK hx0)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hμc.mono hK)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  refine ⟨max 0 ((E + 1) / μ x0), ?_⟩
  filter_upwards [hE K hK hKc 1 one_pos] with n hn
  by_cases hint : IntegrableOn (fun x => ‖u n x‖ ^ 2) K
  · have hmeas : AEStronglyMeasurable μ (volume.restrict K) :=
      (hμc.mono hK).aestronglyMeasurable hKm
    have hint2 : IntegrableOn (fun x => ‖u n x‖ ^ 2 * μ x) K := by
      have := Integrable.bdd_mul (c := M) hint hmeas
        (by filter_upwards [ae_restrict_mem hKm] with x hx using hM x hx)
      rw [IntegrableOn]; simpa [mul_comm] using this
    have h1 : (∫ x in K, ‖u n x‖ ^ 2) ≤ ∫ x in K, ‖u n x‖ ^ 2 * μ x / μ x0 :=
      setIntegral_mono_on hint (hint2.div_const _) hKm fun x hx => by
        rw [le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left (hmin hx) (sq_nonneg _)
    rw [integral_div] at h1
    calc _ ≤ _ := h1
      _ ≤ (E + 1) / μ x0 := div_le_div_of_nonneg_right hn hm.le
      _ ≤ _ := le_max_right _ _
  · rw [integral_undef hint]; exact le_max_left _ _

theorem sq_le_sq_add_two_mul_mul_of_le_add (a c B d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcB : c ≤ B) (hd0 : 0 ≤ d) (hd : c ≤ a + d) :
    c ^ 2 ≤ a ^ 2 + 2 * B * d := by
  rcases le_total c a with h | h
  · nlinarith
  · nlinarith

theorem integral_norm_sq_mul_le_of_tendstoUniformlyOn (l : Filter ι) [l.NeBot] (V : Set RealFourSpace) (u : ι → RealFourSpace → W) (u0 : RealFourSpace → W)
    (μ : RealFourSpace → ℝ) (E : ℝ) (hμc : ContinuousOn μ V) (hμp : ∀ x ∈ V, 0 ≤ μ x)
    (hu0 : ContinuousOn u0 V)
    (hconv : ∀ K ⊆ V, IsCompact K → TendstoUniformlyOn u u0 l K ∧ ∀ᶠ n in l, ContinuousOn (u n) K)
    (hE : ∀ Q ⊆ V, IsCompact Q → ∀ η > 0, ∀ᶠ n in l, (∫ y in Q, ‖u n y‖ ^ 2 * μ y) ≤ E + η) :
    ∀ Q ⊆ V, IsCompact Q → IntegrableOn (fun y => ‖u0 y‖ ^ 2 * μ y) Q ∧
      (∫ y in Q, ‖u0 y‖ ^ 2 * μ y) ≤ E := by
  intro Q hQ hQc
  have hmQ := hQc.isClosed.measurableSet
  have hgc : ContinuousOn (fun y => ‖u0 y‖ ^ 2 * μ y) Q :=
    ((hu0.mono hQ).norm.pow 2).mul (hμc.mono hQ)
  refine ⟨hgc.integrableOn_compact hQc, ?_⟩
  obtain ⟨B, hB⟩ := hQc.exists_bound_of_continuousOn (hu0.mono hQ)
  obtain ⟨M, hM⟩ := hQc.exists_bound_of_continuousOn (hμc.mono hQ)
  set B' := max B 0
  set M' := max M 0
  have hB' : 0 ≤ B' := le_max_right _ _
  have hM' : 0 ≤ M' := le_max_right _ _
  set vQ := volume.real Q
  have hvQ : 0 ≤ vQ := measureReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2 / (vQ + 1)
  have hδ : 0 < δ := by positivity
  set δ' := δ / (2 * B' * M' + 1)
  have hδ' : 0 < δ' := by positivity
  have hδδ : 2 * B' * M' * δ' ≤ δ := by
    have : δ' * (2 * B' * M' + 1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨hU, hC⟩ := hconv Q hQ hQc
  obtain ⟨n, hn1, hn2, hn3⟩ := ((Metric.tendstoUniformlyOn_iff.1 hU δ' hδ').and
    (hC.and (hE Q hQ hQc (ε / 2) (by positivity)))).exists
  have hfc : ContinuousOn (fun y => ‖u n y‖ ^ 2 * μ y) Q := (hn2.norm.pow 2).mul (hμc.mono hQ)
  have hfi := hfc.integrableOn_compact (μ := volume) hQc
  have hci : IntegrableOn (fun _ : RealFourSpace => δ) Q := continuousOn_const.integrableOn_compact (μ := volume) hQc
  have key : ∀ y ∈ Q, ‖u0 y‖ ^ 2 * μ y ≤ ‖u n y‖ ^ 2 * μ y + δ := by
    intro y hy
    have h1 := hn1 y hy
    rw [dist_eq_norm] at h1
    have h2 : ‖u0 y‖ ≤ ‖u n y‖ + δ' := by
      linarith [norm_le_norm_add_norm_sub' (u0 y) (u n y)]
    have h3 : ‖u0 y‖ ≤ B' := (hB y hy).trans (le_max_left _ _)
    have h4 : μ y ≤ M' := (le_abs_self _).trans (((Real.norm_eq_abs _) ▸ hM y hy).trans (le_max_left _ _))
    have h5 : 0 ≤ μ y := hμp y (hQ hy)
    have hsq := sq_le_sq_add_two_mul_mul_of_le_add _ _ _ _ (norm_nonneg (u n y)) (norm_nonneg (u0 y)) h3 hδ'.le h2
    have h6 : 2 * B' * δ' * μ y ≤ 2 * B' * M' * δ' := by
      have : 0 ≤ 2 * B' * δ' := by positivity
      nlinarith
    nlinarith
  have hvd : vQ * δ ≤ ε / 2 := by
    have : vQ * δ = ε / 2 * (vQ / (vQ + 1)) := by simp only [δ]; field_simp
    rw [this]
    have : vQ / (vQ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  calc (∫ y in Q, ‖u0 y‖ ^ 2 * μ y) ≤ ∫ y in Q, (‖u n y‖ ^ 2 * μ y + δ) :=
        setIntegral_mono_on (hgc.integrableOn_compact hQc) (hfi.add hci) hmQ key
    _ = (∫ y in Q, ‖u n y‖ ^ 2 * μ y) + vQ * δ := by
        rw [integral_add hfi hci, setIntegral_const, smul_eq_mul]
    _ ≤ E + ε := by linarith

end FirstOrderOperatorLimit
end MonopoleEquations
