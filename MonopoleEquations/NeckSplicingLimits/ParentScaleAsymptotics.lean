import MonopoleEquations.NeckSplicingLimits.RescaledIntegralLimit
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration
variable {ι J : Type}

lemma forestDensityProfiles_abs {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ}
    (h : ForestDensityProfiles l par att base z lam L u u') :
    ForestDensityProfiles l par att base z lam L (fun v n x => |u v n x|) (fun v x => |u' v x|) where
  density_eq_of_parent v w hvw := by simp [h.density_eq_of_parent v w hvw]
  exists_continuousOn_ball v := by
    obtain ⟨ρ, hρ, hc⟩ := h.exists_continuousOn_ball v
    exact ⟨ρ, hρ, hc.mono fun n hn => continuous_abs.comp_continuousOn hn⟩
  tendstoUniformlyOn_rescaledDensity v K hK hKc := by
    have := Real.uniformContinuous_abs.comp_tendstoUniformlyOn (h.tendstoUniformlyOn_rescaledDensity v K hK hKc)
    refine this.congr (Eventually.of_forall fun n x _ => ?_)
    simp only [Function.comp, abs_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ lam v n ^ 4)]
  integrable_profile v := (h.integrable_profile v).abs
  no_mass_on_neck v := by
    intro η hη
    obtain ⟨R, hR, δ, hδ, hn⟩ := h.no_mass_on_neck v η hη
    exact ⟨R, hR, δ, hδ, hn.mono fun n hn' => ⟨hn'.1.abs, by simpa using hn'.2⟩⟩

lemma density_eq_of_isDescendant {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ}
    (h : ForestDensityProfiles l par att base z lam L u u') {v v₀ : J} (hb : IsDescendant par v v₀) : u v = u v₀ := by
  unfold IsDescendant at hb
  induction hb with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (h.density_eq_of_parent _ _ hbc)

lemma base_eq_of_isDescendant {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}
    (h : AffineChartForest l par att base z lam L L₀) {v v₀ : J} (hb : IsDescendant par v v₀) : base v = base v₀ := by
  unfold IsDescendant at hb
  induction hb with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (h.compatible_of_parent _ _ hbc).1

lemma parentScale_pos {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}
    (h : AffineChartForest l par att base z lam L L₀) (v : J) (n : ι) : 0 < parentScale par lam v n := by
  unfold parentScale
  cases hp : par v with
  | none => simp
  | some w => simpa using (h.shrinkingAffineChart w).scale_pos n

lemma eventually_parentScale_le_one {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}
    (h : AffineChartForest l par att base z lam L L₀) (v : J) : ∀ᶠ n in l, parentScale par lam v n ≤ 1 := by
  unfold parentScale
  cases hp : par v with
  | none => simp
  | some w =>
    exact ((h.shrinkingAffineChart w).tendsto_scale_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono fun n hn => by
      simpa using hn.le

lemma tendsto_div_parentScale_zero {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace}
    (h : AffineChartForest l par att base z lam L L₀) (v : J) :
    Tendsto (fun n => lam v n / parentScale par lam v n) l (𝓝 0) := by
  unfold parentScale
  cases hp : par v with
  | none => simpa using (h.shrinkingAffineChart v).tendsto_scale_zero
  | some w => simpa using (h.compatible_of_parent v w hp).2.2.1

lemma eventually_le_or_tendsto_atTop (l : Ultrafilter ι) (s : ι → ℝ) :
    (∃ C, ∀ᶠ n in (l : Filter ι), s n ≤ C) ∨ Tendsto s (l : Filter ι) atTop := by
  by_cases h : ∃ C, ∀ᶠ n in (l : Filter ι), s n ≤ C
  · exact Or.inl h
  · right
    push Not at h
    refine tendsto_atTop.2 fun C => ?_
    filter_upwards [h C] with n hn
    exact hn.le

lemma tendsto_zero_or_eventually_le_abs (l : Ultrafilter ι) (s : ι → ℝ) :
    Tendsto s (l : Filter ι) (𝓝 0) ∨ ∃ κ > 0, ∀ᶠ n in (l : Filter ι), κ ≤ |s n| := by
  by_cases h : Tendsto s (l : Filter ι) (𝓝 0)
  · exact Or.inl h
  · right
    rw [Metric.tendsto_nhds] at h
    push Not at h
    obtain ⟨ε, hε, hn⟩ := h
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hn] with n hn'
    simpa [Real.dist_eq] using hn'

lemma exists_tendsto_of_eventually_norm_le (l : Ultrafilter ι) (v : ι → RealFourSpace) (C : ℝ) (h : ∀ᶠ n in (l : Filter ι), ‖v n‖ ≤ C) :
    ∃ a, Tendsto v (l : Filter ι) (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : RealFourSpace) C).ultrafilter_le_nhds (l.map v) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun n hn => mem_closedBall_zero_iff.2 hn)
  exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩

lemma concentratesNear_of_integral_abs_le (l : Filter ι) (f : ι → RealFourSpace → ℝ) (y : ι → RealFourSpace) (μ : ι → ℝ) (hμ : ∀ n, 0 < μ n)
    (h : ∀ R > 0, ∀ η > 0, ∀ᶠ n in l, IntegrableOn (f n) (ball (y n) (R * μ n)) ∧
      (∫ x in ball (y n) (R * μ n), |f n x|) ≤ η) : ConcentratesNear l f y μ := by
  refine ⟨y, 0, 0, 0, by simpa using tendsto_const_nhds, fun η hη R hR => ⟨fun _ => -1, fun ε hε =>
    Eventually.of_forall fun n => ?_, ?_⟩⟩
  · have := hμ n; nlinarith
  · filter_upwards [h R hR η hη] with n hn
    obtain ⟨h1, h2⟩ := hn
    have he : closedBall (y n) (-1) = ∅ := closedBall_eq_empty.2 (by norm_num)
    simp only [he, sdiff_empty, integrableOn_empty, Measure.restrict_empty, integral_zero_measure,
      sub_zero, abs_zero, le_refl, true_and]
    exact ⟨h1, hη.le, h2⟩

lemma exists_integrableOn_closedBall_base {l : Filter ι} {par : J → Option J} {att base : J → RealFourSpace} {z : J → ι → RealFourSpace}
    {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ}
    (h : ForestDensityProfiles l par att base z lam L u u') (v : J) :
    ∃ τ > 0, ∀ᶠ n in l, IntegrableOn (u v n) (closedBall (base v) τ) := by
  obtain ⟨ρ, hρ, hc⟩ := h.exists_continuousOn_ball v
  refine ⟨ρ / 2, by positivity, hc.mono fun n hn => ?_⟩
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    (hn.mono (closedBall_subset_ball (by linarith)))

lemma eventually_closedBall_subset_closedBall (l : Filter ι) {c : ι → RealFourSpace} {x₀ : RealFourSpace} {s : ι → ℝ} {τ : ℝ}
    (hc : Tendsto c l (𝓝 x₀)) (hτ : 0 < τ) (hs : ∀ᶠ n in l, s n ≤ τ / 2) :
    ∀ᶠ n in l, closedBall (c n) (s n) ⊆ closedBall x₀ τ := by
  filter_upwards [hs, (Metric.tendsto_nhds.1 hc) (τ / 2) (by positivity)] with n h1 h2
  intro x hx
  rw [mem_closedBall] at hx ⊢
  linarith [dist_triangle x (c n) x₀]

lemma eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) {a b : ι → ℝ} (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => a n / b n) l (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ n in l, a n < k * b n := by
  filter_upwards [h.eventually_lt_const hk] with n hn
  exact (div_lt_iff₀ (hb n)).1 hn

lemma eventually_mul_lt_of_tendsto_div_atTop (l : Filter ι) {a b : ι → ℝ} (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n => a n / b n) l atTop) (k : ℝ) :
    ∀ᶠ n in l, k * b n < a n := by
  filter_upwards [tendsto_atTop.1 h (k + 1)] with n hn
  have := (le_div_iff₀ (hb n)).1 hn
  nlinarith [hb n]

end BubbleTreeConcentration
end MonopoleEquations
