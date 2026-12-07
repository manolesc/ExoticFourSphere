import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntegralLimitUniformConvergence

theorem tendsto_setIntegral_mul_of_tendstoUniformlyOn {ι : Type} {l : Filter ι} {U K : Set RealFourSpace} (hU : MeasurableSet U)
    (hK : IsCompact K) (hKU : K ⊆ U) {ψ : RealFourSpace → ℝ} (hψ : ContinuousOn ψ K)
    (hψ0 : ∀ x ∈ U, x ∉ K → ψ x = 0) {u : ι → RealFourSpace → ℝ} {v : RealFourSpace → ℝ} (hv : ContinuousOn v K)
    (hu : ∀ᶠ n in l, ContinuousOn (u n) K) (hconv : TendstoUniformlyOn u v l K) :
    Tendsto (fun n => ∫ x in U, ψ x * u n x) l (𝓝 (∫ x in U, ψ x * v x)) := by
  have e1 : ∀ w : RealFourSpace → ℝ, (∫ x in U, ψ x * w x) = ∫ x in K, ψ x * w x := fun w =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hKU (fun x hx => by
      rw [hψ0 x hx.1 hx.2, zero_mul])
  simp only [e1]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ
  set V := (volume : Measure RealFourSpace).real K
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC' : 0 ≤ |C| := abs_nonneg C
  set δ := ε / ((|C| + 1) * (V + 1)) with hδ
  have hδpos : 0 < δ := div_pos hε (by positivity)
  have hu2 := (Metric.tendstoUniformlyOn_iff.mp hconv) δ hδpos
  filter_upwards [hu, hu2] with n hn hn2
  have hi1 : IntegrableOn (fun x => ψ x * u n x) K := (hψ.mul hn).integrableOn_compact hK
  have hi2 : IntegrableOn (fun x => ψ x * v x) K := (hψ.mul hv).integrableOn_compact hK
  rw [dist_eq_norm, ← integral_sub hi1 hi2]
  have hb : ∀ x ∈ K, ‖ψ x * u n x - ψ x * v x‖ ≤ |C| * δ := by
    intro x hx
    rw [← mul_sub, norm_mul]
    have h1 : ‖ψ x‖ ≤ |C| := (hC x hx).trans (le_abs_self C)
    have h2 : ‖u n x - v x‖ ≤ δ := by
      have := hn2 x hx; rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
    exact mul_le_mul h1 h2 (norm_nonneg _) hC'
  calc ‖∫ x in K, (ψ x * u n x - ψ x * v x)‖ ≤ |C| * δ * V :=
        norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hb
    _ < ε := by
      rw [hδ]
      have h3 : |C| * (ε / ((|C| + 1) * (V + 1))) * V = ε * (|C| / (|C| + 1)) * (V / (V + 1)) := by
        field_simp
      rw [h3]
      have h4 : |C| / (|C| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have h5 : V / (V + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have h6 : 0 ≤ |C| / (|C| + 1) := by positivity
      have h7 : 0 ≤ V / (V + 1) := by positivity
      calc ε * (|C| / (|C| + 1)) * (V / (V + 1)) ≤ ε * (|C| / (|C| + 1)) * 1 := by
            gcongr
        _ < ε := by rw [mul_one]; exact mul_lt_of_lt_one_right hε h4

end IntegralLimitUniformConvergence
end MonopoleEquations
