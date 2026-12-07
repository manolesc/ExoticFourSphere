import MonopoleEquations.BubbleTreeModels.UniformConvergenceOnCompacts
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem uniformConvergence_of_continuousConvergence : TendstoIntegralOfContinuousConvergence := by
  intro ι Θ E _ _ _ _ _ _ _ _ _ μ _ l K G f f₀ C hK hG hKG hf₀ hbd hconv
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKGm : MeasurableSet (K ∩ G) := hKm.inter hG.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hres : μ.restrict (K ∩ G) = μ.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x (hx : x ∈ (K ∩ G) \ K) => (hx.2 hx.1.1).elim) measure_empty,
      measure_mono_null (fun x (hx : x ∈ K \ (K ∩ G)) => (⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩ : x ∈ K \ G)) hKG⟩
  have hconv' : ∀ (θ : ι → Θ) (θ₀ : Θ), θ₀ ∈ K ∩ G → (∀ n, θ n ∈ K ∩ G) →
      Tendsto θ l (𝓝 θ₀) → Tendsto (fun n => f n (θ n)) l (𝓝 (f₀ θ₀)) :=
    fun θ θ₀ h0 hn ht => hconv θ θ₀ h0 (fun n => (hn n).1) ht
  have hf₀C : ∀ θ ∈ K ∩ G, ‖f₀ θ‖ ≤ C := by
    intro θ hθ
    have h := hconv (fun _ => θ) θ hθ (fun _ => hθ.1) tendsto_const_nhds
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp h)
      (hbd.mono fun n hn => hn.2 θ hθ.1)
  have hae : ∀ᵐ θ ∂(μ.restrict K), θ ∈ K ∩ G := by
    rw [← hres]; exact ae_restrict_mem hKGm
  have hf₀m : AEStronglyMeasurable f₀ (μ.restrict K) := by
    rw [← hres]; exact hf₀.aestronglyMeasurable hKGm
  have hf₀i : Integrable f₀ (μ.restrict K) :=
    Integrable.of_bound hf₀m C (hae.mono fun θ hθ => hf₀C θ hθ)
  set Cp := |C| with hCp
  have hCp0 : 0 ≤ Cp := abs_nonneg C
  set m := μ.real K with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : ENNReal.ofReal (ε / (4 * (Cp + 1))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨K', hK'sub, hK'c, hK'lt⟩ := UniformConvergenceOnCompacts.exists_isCompact_subset_inter_measure_diff_lt μ K G hK hG hKG hδ
  have hK'm : MeasurableSet K' := hK'c.isClosed.measurableSet
  have hmr : μ.real (K \ K') < ε / (4 * (Cp + 1)) :=
    ENNReal.toReal_lt_of_lt_ofReal hK'lt
  set η := ε / (2 * (m + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hu := UniformConvergenceOnCompacts.eventually_norm_sub_lt_on_compact_of_tendsto l K' (K ∩ G) f f₀ hK'c hK'sub hf₀ hconv' η hη0
  filter_upwards [hu, hbd] with n hn hbn
  have hfni : Integrable (f n) (μ.restrict K) :=
    Integrable.of_bound hbn.1 C (ae_restrict_of_forall_mem hKm hbn.2)
  set g : Θ → ℝ := fun θ => η + (K \ K').indicator (fun _ => 2 * Cp) θ with hg
  have hgi : Integrable g (μ.restrict K) :=
    (integrable_const η).add ((integrable_const (2 * Cp)).indicator (hKm.diff hK'm))
  have hpt : ∀ᵐ θ ∂(μ.restrict K), ‖(f n - f₀) θ‖ ≤ g θ := by
    filter_upwards [hae] with θ hθ
    simp only [Pi.sub_apply, hg]
    by_cases h' : θ ∈ K'
    · have h1 := hn θ h'
      have h2 : 0 ≤ (K \ K').indicator (fun _ => 2 * Cp) θ :=
        indicator_nonneg (fun _ _ => by positivity) θ
      linarith
    · rw [indicator_of_mem (show θ ∈ K \ K' from ⟨hθ.1, h'⟩)]
      have h1 := hbn.2 θ hθ.1
      have h2 := hf₀C θ hθ
      have h3 : C ≤ Cp := le_abs_self C
      calc ‖f n θ - f₀ θ‖ ≤ ‖f n θ‖ + ‖f₀ θ‖ := norm_sub_le _ _
        _ ≤ η + 2 * Cp := by linarith
  have hint : ∫ θ, g θ ∂(μ.restrict K) = η * m + μ.real (K \ K') * (2 * Cp) := by
    simp only [hg]
    rw [integral_add (integrable_const η) ((integrable_const (2 * Cp)).indicator (hKm.diff hK'm)),
      integral_const, integral_indicator_const _ (hKm.diff hK'm)]
    simp [Measure.real, Measure.restrict_apply (hKm.diff hK'm), Measure.restrict_apply MeasurableSet.univ,
      hm, Set.inter_eq_left.2 (sdiff_subset : K \ K' ⊆ K), mul_comm]
  rw [dist_eq_norm, ← integral_sub hfni hf₀i]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hgi hpt) ?_
  rw [hint]
  have e1 : η * m < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e2 : μ.real (K \ K') * (2 * Cp) ≤ ε / (4 * (Cp + 1)) * (2 * Cp) :=
    mul_le_mul_of_nonneg_right hmr.le (by positivity)
  have e3 : ε / (4 * (Cp + 1)) * (2 * Cp) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

instance instFactTendstoIntegralOfContinuousConvergence : Fact TendstoIntegralOfContinuousConvergence := ⟨uniformConvergence_of_continuousConvergence⟩

end MonopoleEquations
