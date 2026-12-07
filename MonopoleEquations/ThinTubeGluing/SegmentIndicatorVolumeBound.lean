import MonopoleEquations.ThinTubeGluing.SegmentAverageLIntegral
import MonopoleEquations.ThinTubeGluing.PointwiseSegmentCovariantBound
open scoped Topology RealInnerProductSpace ContDiff ENNReal NNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

theorem ofReal_le_add_segment_lintegral_indicator (K K' : Set RealFourSpace) (hKK' : K ⊆ K') (hconv : Convex ℝ K') (B : Set RealFourSpace) (hBK' : B ⊆ K')
    (g s a : RealFourSpace → ℝ) (hgc : ContinuousOn g K') (hg0 : ∀ w, 0 ≤ g w) (L c : ℝ) (hL : 0 ≤ L)
    (hseg : ∀ x ∈ K', ∀ y ∈ K', Real.exp (-L) * s x ≤ s y + L * ∫ t in (0:ℝ)..1, g (y + t • (x - y)))
    (hBc : ∀ y ∈ B, s y ≤ c * a y) (ha0 : ∀ w, 0 ≤ c * a w) :
    ∀ x ∈ K, ∀ y ∈ B, ENNReal.ofReal (Real.exp (-L) * s x) ≤ ENNReal.ofReal (c * a y) +
      ENNReal.ofReal L * ∫⁻ t in Ioc (0:ℝ) 1, K'.indicator (fun w => ENNReal.ofReal (g w)) (y + t • (x - y)) := by
  intro x hx y hy
  have hmem : ∀ t ∈ Icc (0:ℝ) 1, y + t • (x - y) ∈ K' := fun t ht =>
    hconv.add_smul_sub_mem (hBK' hy) (hKK' hx) ht
  have hgγ : ContinuousOn (fun t : ℝ => g (y + t • (x - y))) (Icc 0 1) :=
    hgc.comp (by fun_prop) (fun t ht => hmem t ht)
  have hint : ∫⁻ t in Ioc (0:ℝ) 1, K'.indicator (fun w => ENNReal.ofReal (g w)) (y + t • (x - y)) =
      ENNReal.ofReal (∫ t in (0:ℝ)..1, g (y + t • (x - y))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [indicator_of_mem (hmem t (Ioc_subset_Icc_self ht))]
    · exact (hgγ.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun t => hg0 _)
  have hI : 0 ≤ ∫ t in (0:ℝ)..1, g (y + t • (x - y)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => hg0 _)
  rw [hint, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_add (ha0 y) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := hseg x (hKK' hx) y (hBK' hy)
  have h2 := hBc y hy
  linarith

theorem volume_mul_setLIntegral_le_of_segment_bound (K B : Set RealFourSpace) (hK : MeasurableSet K) (hB : MeasurableSet B) (hvB : volume B ≠ ⊤)
    (H : RealFourSpace → ℝ≥0∞) (hH : Measurable H) (f A : RealFourSpace → ℝ≥0∞) (hA : AEMeasurable A (volume.restrict B))
    (l : ℝ≥0∞) (hl : l ≠ ⊤)
    (hpt : ∀ x ∈ K, ∀ y ∈ B, f x ≤ A y + l * ∫⁻ t in Ioc (0:ℝ) 1, H (y + t • (x - y))) :
    volume B * ∫⁻ x in K, f x ≤
      volume K * (∫⁻ y in B, A y) + l * (8 * (volume K + volume B) * ∫⁻ w, H w) := by
  calc volume B * ∫⁻ x in K, f x = ∫⁻ x in K, ∫⁻ _y in B, f x := by
        simp_rw [setLIntegral_const]; rw [lintegral_mul_const' _ _ hvB, mul_comm]
    _ ≤ ∫⁻ x in K, ∫⁻ y in B, (A y + l * ∫⁻ t in Ioc (0:ℝ) 1, H (y + t • (x - y))) :=
        setLIntegral_mono' hK (fun x hx => setLIntegral_mono' hB (fun y hy => hpt x hx y hy))
    _ = ∫⁻ x in K, ((∫⁻ y in B, A y) + l * ∫⁻ y in B, ∫⁻ t in Ioc (0:ℝ) 1, H (y + t • (x - y))) := by
        congr 1; ext x; rw [lintegral_add_left' hA, lintegral_const_mul' _ _ hl]
    _ = volume K * (∫⁻ y in B, A y) +
          l * ∫⁻ x in K, ∫⁻ y in B, ∫⁻ t in Ioc (0:ℝ) 1, H (y + t • (x - y)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ hl, mul_comm]
    _ ≤ _ := by gcongr; exact lintegral_segment_average_le K B H hH

end MonopoleEquations.CovariantJetNormEstimates
