import MonopoleEquations.WeightedAnalysis.CutoffRapidDecay
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SlowWeightCutoff
open WeightedPuncturedPlane

theorem lengthScale_isWeight [Fact ScaleFunctionsProperties] : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1

theorem ae_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement :=
  compl_mem_ae_iff.mpr (measure_singleton 0)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] (p : ℝ) (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_slowWeight z)) _) (scaledJetNormSq_nonneg _ _ _))
    (sq_nonneg _)

theorem continuousOn_weightedNormIntegrand [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (p : ℝ) (k : ℕ) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) :
    ContinuousOn (weightedNormIntegrand p k f) originComplement := by
  have h1 : ContinuousOn (fun z => slowWeight z ^ (2 * p)) originComplement :=
    contDiffOn_slowWeight.continuousOn.rpow_const fun z _ => Or.inl (by linarith [one_le_slowWeight z])
  have h2 := ((Fact.out : ScaledJetCalculus) W ℝ ℝ k).1 f hf |>.1
  have h3 : ContinuousOn (fun z => lengthScale z ^ 2) originComplement := lengthScale_isWeight.contDiffOn.continuousOn.pow 2
  exact (h1.mul h2).div h3 fun z _ => (pow_pos (Real.exp_pos _) 2).ne'

theorem aestronglyMeasurable_weightedNormIntegrand [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (p : ℝ) (k : ℕ) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) :
    AEStronglyMeasurable (weightedNormIntegrand p k f) volume := by
  have := (continuousOn_weightedNormIntegrand p k hf).aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rw [show originComplement = ({0}ᶜ : Set ℂ) from rfl, MeasureTheory.restrict_compl_singleton] at this
  exact this

theorem tendsto_weightedNormSq_sub_cutoff_smul [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (f : ℂ → W) (hf : ContDiffOn ℝ ∞ f originComplement) (p : ℝ) (k : ℕ)
    (hi : Integrable (weightedNormIntegrand p k f)) :
    Tendsto (fun n : ℕ => weightedNormSq p k fun z => f z - exhaustionCutoff n z • f z) atTop (𝓝 0) := by
  obtain ⟨C1, hC1⟩ := exists_scaledJetNormSq_comp_slowWeight_div_le k _ (isSmoothBoundedWithCompactDeriv_one_sub isSmoothBoundedWithCompactDeriv_cutoffProfile)
  obtain ⟨Cp, hCp0, hCp⟩ := exists_scaledJetNormSq_bilinear_le (A := W) (A'' := W) (ContinuousLinearMap.lsmul ℝ ℝ) k
  have hF : ∀ n : ℕ, ContDiffOn ℝ ∞ (fun z => f z - exhaustionCutoff n z • f z) originComplement := fun n =>
    hf.sub ((contDiff_cutoff n).contDiffOn.smul hf)
  have heq : ∀ n : ℕ, ∀ w ∈ originComplement, f w - exhaustionCutoff n w • f w =
      ContinuousLinearMap.lsmul ℝ ℝ (1 - cutoffProfile (slowWeight w / ((n : ℝ) + 1))) (f w) := by
    intro n w hw
    rw [ContinuousLinearMap.lsmul_apply, sub_smul, one_smul, cutoff_eq_cutoffProfile n hw]
  have hb : ∀ n : ℕ, ∀ z ∈ originComplement, weightedNormIntegrand p k (fun z => f z - exhaustionCutoff n z • f z) z ≤ (Cp * |C1|) * weightedNormIntegrand p k f z := by
    intro n z hz
    have h1 : scaledJetNormSq k (fun z => f z - exhaustionCutoff n z • f z) z ≤ Cp * (|C1| * scaledJetNormSq k f z) := by
      rw [scaledJetNormSq_congr_of_eqOn k hz (heq n)]
      exact hCp _ _ _ _ (contDiffOn_comp_slowWeight_div (isSmoothBoundedWithCompactDeriv_one_sub isSmoothBoundedWithCompactDeriv_cutoffProfile).1 _) hf z hz ((hC1 n z hz).trans (le_abs_self _))
        le_rfl
    have hr : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (zero_le_one.trans (one_le_slowWeight z)) _
    unfold weightedNormIntegrand
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc slowWeight z ^ (2 * p) * scaledJetNormSq k (fun z => f z - exhaustionCutoff n z • f z) z ≤ slowWeight z ^ (2 * p) * (Cp * (|C1| * scaledJetNormSq k f z)) :=
          mul_le_mul_of_nonneg_left h1 hr
      _ = _ := by ring
  have hlim : ∀ z ∈ originComplement, Tendsto (fun n : ℕ => weightedNormIntegrand p k (fun z => f z - exhaustionCutoff n z • f z) z) atTop (𝓝 0) := by
    intro z hz
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨⌈slowWeight z⌉₊, fun n hn => ?_⟩
    have hzn : slowWeight z ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hc : ContinuousAt slowWeight z := contDiffOn_slowWeight.continuousOn.continuousAt (isOpen_puncturedPlane.mem_nhds hz)
    have hev : (fun z => f z - exhaustionCutoff n z • f z) =ᶠ[𝓝 z] (0 : ℂ → W) := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz, hc.eventually (gt_mem_nhds (lt_add_one (slowWeight z)))] with w hw hw'
      rw [cutoff_eq_one_of_slowWeight_le n hw (by linarith), one_smul, sub_self, Pi.zero_apply]
    unfold weightedNormIntegrand
    rw [scaledJetNormSq_congr_of_eventuallyEq k hev]
    simp [scaledJetNormSq, iteratedFDeriv_zero]
  have hlim' := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) z => weightedNormIntegrand p k (fun z => f z - exhaustionCutoff n z • f z) z) (f := fun _ => (0 : ℝ))
    (fun z => (Cp * |C1|) * weightedNormIntegrand p k f z)
    (fun n => aestronglyMeasurable_weightedNormIntegrand p k (hF n))
    (hi.const_mul _)
    (fun n => by
      filter_upwards [ae_mem_puncturedPlane] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedNormIntegrand_nonneg _ _ _ _)]
      exact hb n z hz)
    (by filter_upwards [ae_mem_puncturedPlane] with z hz; exact hlim z hz)
  simpa [weightedNormSq] using hlim'
