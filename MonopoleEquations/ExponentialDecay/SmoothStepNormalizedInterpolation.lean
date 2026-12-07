import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GaugeCutoffExtension

def smoothStep (a b r : ℝ) : ℝ := Real.smoothTransition ((r - a) / (b - a))

theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const _)

theorem smoothStep_eq_zero_of_le {a b r : ℝ} (hab : a < b) (hr : r ≤ a) : smoothStep a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem smoothStep_eq_one_of_le {a b r : ℝ} (hab : a < b) (hr : b ≤ r) : smoothStep a b r = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.2 hab)).2 (by linarith))

theorem smoothStep_nonneg (a b r : ℝ) : 0 ≤ smoothStep a b r := Real.smoothTransition.nonneg _

theorem smoothStep_le_one (a b r : ℝ) : smoothStep a b r ≤ 1 := Real.smoothTransition.le_one _

theorem contDiffAt_smoothStep_norm (a b : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => smoothStep a b ‖z‖) z :=
  (contDiff_smoothStep a b).contDiffAt.comp z (contDiffAt_norm ℝ hz)

variable [hN : Fact FactorwiseNormalizeIsSmoothRetraction]

theorem contDiffAt_factorwiseNormalize {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1) : ContDiffAt ℝ ∞ GaugeAmbientAlgebra.factorwiseNormalize a :=
  ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.2.1.contDiffAt ((((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.1 1).mem_nhds ha)

theorem factorwiseNormalize_mem_unitary {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1) : GaugeAmbientAlgebra.factorwiseNormalize a ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.2.2.1 a ha

theorem factorwiseNormalize_eq_self_of_mem_unitary {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra.factorwiseNormalize u = u :=
  (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 u hu).2.1

theorem factorwiseNormalize_unitary_mul_mul {u v : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (hv : v ∈ unitary (GaugeAmbientAlgebra 2 2)) (a : GaugeAmbientAlgebra 2 2) :
    GaugeAmbientAlgebra.factorwiseNormalize (u * a * v) = u * GaugeAmbientAlgebra.factorwiseNormalize a * v :=
  ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.2.2.2.1 u hu v hv a

theorem mem_unitaryThickening_of_mem_unitary {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : u ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 :=
  ⟨u, hu, by simp⟩

def normalizedInterpolation (c : ℝ) (x : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := GaugeAmbientAlgebra.factorwiseNormalize (1 + c • (x - 1))

theorem one_add_smul_sub_one_mem_unitaryThickening {c : ℝ} {x : GaugeAmbientAlgebra 2 2} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : ‖x - 1‖ < 1) :
    1 + c • (x - 1) ∈ GaugeAmbientAlgebra.unitaryThickening 2 2 1 := by
  refine ⟨1, one_mem _, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  calc c * ‖x - 1‖ ≤ 1 * ‖x - 1‖ := by gcongr
    _ < 1 := by simpa using hx

theorem normalizedInterpolation_zero (x : GaugeAmbientAlgebra 2 2) : normalizedInterpolation 0 x = 1 := by
  simp [normalizedInterpolation, factorwiseNormalize_eq_self_of_mem_unitary (one_mem (unitary (GaugeAmbientAlgebra 2 2)))]

theorem normalizedInterpolation_one {x : GaugeAmbientAlgebra 2 2} (hx : x ∈ unitary (GaugeAmbientAlgebra 2 2)) : normalizedInterpolation 1 x = x := by
  simp [normalizedInterpolation, factorwiseNormalize_eq_self_of_mem_unitary hx]

theorem one_add_smul_conj_sub_one (n x : GaugeAmbientAlgebra 2 2) (hn : star n * n = 1) (c : ℝ) :
    1 + c • (star n * x * n - 1) = star n * (1 + c • (x - 1)) * n := by
  rw [mul_add, add_mul, mul_one, hn, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, hn]

theorem normalizedInterpolation_conj {n : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (c : ℝ) (x : GaugeAmbientAlgebra 2 2) :
    normalizedInterpolation c (star n * x * n) = star n * normalizedInterpolation c x * n := by
  unfold normalizedInterpolation
  rw [one_add_smul_conj_sub_one n x (Unitary.star_mul_self_of_mem hn), factorwiseNormalize_unitary_mul_mul (Unitary.star_mem hn) hn]

variable [hA : Fact FrameChangeActionProperties]

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hnG

theorem eq_star_mul_mul_of_mul_imaginaryUnitGauge {x y : GaugeAmbientAlgebra 2 2} (h : x * imaginaryUnitGauge = imaginaryUnitGauge * y) : y = star imaginaryUnitGauge * x * imaginaryUnitGauge := by
  rw [mul_assoc, h, ← mul_assoc, Unitary.star_mul_self_of_mem imaginaryUnitGauge_mem_unitary, one_mul]

theorem normalizedInterpolation_mul_imaginaryUnitGauge {x y : GaugeAmbientAlgebra 2 2} (h : x * imaginaryUnitGauge = imaginaryUnitGauge * y) (c : ℝ) : normalizedInterpolation c x * imaginaryUnitGauge = imaginaryUnitGauge * normalizedInterpolation c y := by
  rw [eq_star_mul_mul_of_mul_imaginaryUnitGauge h, normalizedInterpolation_conj imaginaryUnitGauge_mem_unitary, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, one_mul]

theorem contDiffOn_of_eq_one_or_eq_smooth {G F : ℂ → GaugeAmbientAlgebra 2 2} {S U₁ U₂ : Set ℂ} (h1 : IsOpen U₁) (h2 : IsOpen U₂)
    (hS : S ⊆ U₁ ∪ U₂) (hG1 : ∀ z ∈ U₁, G z = 1) (hG2 : ∀ z ∈ U₂, G z = F z)
    (hF : ∀ z ∈ U₂, ContDiffAt ℝ ∞ F z) : ContDiffOn ℝ ∞ G S := by
  intro z hz
  rcases hS hz with h | h
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (h1.mem_nhds h) hG1)).contDiffWithinAt
  · exact ((hF z h).congr_of_eventuallyEq (Filter.eventually_of_mem (h2.mem_nhds h) hG2)).contDiffWithinAt

theorem exists_norm_sub_one_lt_of_tendsto_cocompact {g : ℂ → GaugeAmbientAlgebra 2 2} (h : Tendsto g (cocompact ℂ) (𝓝 1)) :
    ∃ M, ∀ w : ℂ, M ≤ ‖w‖ → ‖g w - 1‖ < 1 / 2 := by
  have h2 := (Metric.tendsto_nhds.1 h) (1 / 2) (by norm_num)
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 h2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨r + 1, fun w hw => ?_⟩
  have hwK : w ∉ K := fun hw' => by
    have := hr hw'
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have := hKs hwK
  simpa [dist_eq_norm] using this

end GaugeCutoffExtension
end MonopoleEquations
