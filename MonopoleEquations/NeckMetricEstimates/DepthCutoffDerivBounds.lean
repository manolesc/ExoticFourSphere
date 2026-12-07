import MonopoleEquations.NeckMetricEstimates.JetBoundData
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

theorem hasCompactSupport_deriv_smoothStep : HasCompactSupport (deriv smoothStep) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
  by_cases h0 : t < 0
  · have : smoothStep =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with u hu
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [this.deriv_eq]; simp
  · have h1 : 1 < t := by
      by_contra h
      exact ht ⟨not_lt.mp h0, not_lt.mp h⟩
    have : smoothStep =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [this.deriv_eq]; simp

theorem hasUniformDerivBounds_comp_succ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (S : ι → Set E)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport (deriv F)) (h : ι → E → ℝ)
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) (hd : HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i))) :
    HasUniformDerivBounds (k + 1) S 1 (fun i x => F (h i x)) := by
  have hc' := @Fact.out UniformDerivBoundsClosedUnderComp _; unfold UniformDerivBoundsClosedUnderComp at hc'
  have h3 := (hc' (ι := ι) (E := E) (A := ℝ) (B := ℝ) (k + 1) S 1).2.2 F hF hc
  exact (hc' (ι := ι) (E := E) (A := ℝ) (B := ℝ) k S 1).1 (fun _ => univ) (fun _ => F) h h3
    (fun _ _ _ => mem_univ _) hs hd

theorem hasUniformDerivBounds_smoothStep_add_mul_log (d : JetBoundDataWithNonemptySet → ℝ) (s : ℝ) (hs : |s| ≤ 1) (k : ℕ) :
    HasUniformDerivBounds (k + 1) nonemptyAdmissibleSet 1 (fun j t => smoothStep (d j + s * Real.log t.2)) := by
  have L := hasUniformDerivBounds_log_snd (k + 1)
  have L1 := HasUniformDerivBounds.smul (fun _ : JetBoundDataWithNonemptySet => s) L
  have L2 := UniformDerivBoundsCalculus.hasUniformDerivBounds_mono_weight L1 1 zero_le_one (w' := 1) (fun j => by simpa using hs)
  have L3 : HasUniformDerivBounds (k + 1) nonemptyAdmissibleSet 1 (fun (_ : JetBoundDataWithNonemptySet) (t : ℝ × ℝ) => s * Real.log t.2) :=
    hasUniformDerivBounds_congr L2 (fun j t => by simp only [smul_eq_mul])
  have hd := ((HasUniformDerivBounds.succ_iff _).1 L3).2
  have e : (fun j : JetBoundDataWithNonemptySet => fderiv ℝ (fun t : ℝ × ℝ => d j + s * Real.log t.2)) =
      fun _ => fderiv ℝ (fun t : ℝ × ℝ => s * Real.log t.2) := by
    funext j t; exact fderiv_const_add (d j)
  refine hasUniformDerivBounds_comp_succ k nonemptyAdmissibleSet smoothStep contDiff_smoothStep hasCompactSupport_deriv_smoothStep _ (fun j t ht => ?_) (e ▸ hd)
  obtain ⟨-, -, a3, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  exact isSmoothNear_add (isSmoothNear_of_contDiff contDiff_const t) (isSmoothNear_mul (isSmoothNear_of_contDiff contDiff_const t)
    (isSmoothNear_comp (isSmoothNear_log (by linarith)) (isSmoothNear_of_contDiff contDiff_snd t)))

def depthCutoffOfRatio (i : JetBoundData) (t : ℝ × ℝ) : ℝ := i.bubblingData.depthCutoff ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset)
def logShiftedDepthDivSqrtAddOne (i : JetBoundData) : ℝ := Real.log ((i.bubblingData.constants.lengthOffset + i.depthOffset) / (i.bubblingData.kappa * √i.bubblingData.gluing.depth)) + 1
def logDepthDivShiftedDepthAddOne (i : JetBoundData) : ℝ := Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / (i.bubblingData.constants.lengthOffset + i.depthOffset)) + 1

theorem depthCutoffOfRatio_eq (i : JetBoundData) (t : ℝ × ℝ) (ht : 0 < t.2) :
    depthCutoffOfRatio i t = smoothStep (logShiftedDepthDivSqrtAddOne i + 1 * Real.log t.2) * smoothStep (logDepthDivShiftedDepthAddOne i + (-1) * Real.log t.2) := by
  obtain ⟨hA, hk, -, hs, -, hL, hl, -⟩ := bounds_of_numericalHypotheses i.numericalHypotheses
  have hB : 0 < i.bubblingData.constants.lengthOffset + i.depthOffset := by linarith [i.depthOffset_nonneg]
  have hkL : 0 < i.bubblingData.kappa * i.bubblingData.gluing.depth := by positivity
  unfold depthCutoffOfRatio BubblingData.depthCutoff
  have e1 : i.bubblingData.constants.lengthOffset + ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 - i.bubblingData.constants.lengthOffset) = (i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 := by ring
  have l1 : Real.log ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2 / (i.bubblingData.kappa * √i.bubblingData.gluing.depth)) =
      Real.log ((i.bubblingData.constants.lengthOffset + i.depthOffset) / (i.bubblingData.kappa * √i.bubblingData.gluing.depth)) + Real.log t.2 := by
    rw [mul_div_right_comm, Real.log_mul (by positivity) ht.ne']
  have l2 : Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / ((i.bubblingData.constants.lengthOffset + i.depthOffset) * t.2)) =
      Real.log (i.bubblingData.kappa * i.bubblingData.gluing.depth / (i.bubblingData.constants.lengthOffset + i.depthOffset)) - Real.log t.2 := by
    rw [div_mul_eq_div_div, Real.log_div (by positivity) ht.ne']
  rw [e1, l1, l2]; unfold logShiftedDepthDivSqrtAddOne logDepthDivShiftedDepthAddOne
  congr 1 <;> congr 1 <;> ring

theorem hasUniformDerivBounds_depthCutoffOfRatio (k : ℕ) : HasUniformDerivBounds k nonemptyAdmissibleSet 1 (fun (j : JetBoundDataWithNonemptySet) t => depthCutoffOfRatio j.1 t) := by
  have h1 := hasUniformDerivBounds_smoothStep_add_mul_log (fun j => logShiftedDepthDivSqrtAddOne j.1) 1 (by norm_num) k
  have h2 := hasUniformDerivBounds_smoothStep_add_mul_log (fun j => logDepthDivShiftedDepthAddOne j.1) (-1) (by norm_num) k
  have hm := hasUniformDerivBounds_mul h1 h2
  have hm' := HasUniformDerivBounds.mono 1 k nonemptyAdmissibleSet hm (Nat.le_succ k) (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun _ _ => by simp⟩
  refine hasUniformDerivBounds_congr_eventuallyEq hm' (fun j t ht => ?_)
  obtain ⟨-, -, a3, -⟩ := bounds_of_mem_admissibleRescaledSet ht
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0 : ℝ) < t.2 by linarith)] with s hs
  exact depthCutoffOfRatio_eq _ _ hs

end ProfileJetBounds
end MonopoleEquations
