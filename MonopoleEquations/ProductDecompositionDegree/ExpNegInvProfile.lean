import MonopoleEquations.ProductDecompositionDegree.InterpolationProfiles
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations

namespace ExpNegInvProfile

lemma expNegInvCutoff_eq_exp_neg_inv_of_pos {u : ℝ} (hu : 0 < u) : expNegInvGlue u = Real.exp (-u⁻¹) := by
  simp [expNegInvGlue, not_le.2 hu]

lemma hasDerivAt_expNegInvCutoff_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt expNegInvGlue (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
  have h1 : HasDerivAt (fun v : ℝ => -v⁻¹) (-(-(u ^ 2)⁻¹)) u := (hasDerivAt_inv hu.ne').neg
  have h2 := (Real.hasDerivAt_exp (-u⁻¹)).comp u h1
  rw [neg_neg] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact expNegInvCutoff_eq_exp_neg_inv_of_pos hv

def scaledExpNegInvProfile (A c₀ : ℝ) (x : ℝ) : ℝ := Real.exp A * expNegInvGlue (c₀ - x)

lemma contDiff_scaledExpNegInvProfile (A c₀ : ℝ) : ContDiff ℝ ∞ (scaledExpNegInvProfile A c₀) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma scaledExpNegInvProfile_eq_zero_of_le (A c₀ : ℝ) {x : ℝ} (hx : c₀ ≤ x) : scaledExpNegInvProfile A c₀ x = 0 := by
  unfold scaledExpNegInvProfile; rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

lemma deriv_scaledExpNegInvProfile_neg_of_lt (A c₀ : ℝ) {x : ℝ} (hx : x < c₀) : deriv (scaledExpNegInvProfile A c₀) x < 0 := by
  have hu : 0 < c₀ - x := by linarith
  have h := ((hasDerivAt_expNegInvCutoff_of_pos hu).comp x ((hasDerivAt_id x).const_sub c₀)).const_mul (Real.exp A)
  have he : deriv (scaledExpNegInvProfile A c₀) x = Real.exp A * (Real.exp (-(c₀ - x)⁻¹) * ((c₀ - x) ^ 2)⁻¹ * (-1)) :=
    h.deriv
  rw [he]
  have : 0 < Real.exp A * (Real.exp (-(c₀ - x)⁻¹) * ((c₀ - x) ^ 2)⁻¹) := by positivity
  linarith

lemma scaledExpNegInvProfile_sub_eq_exp (A c₀ u : ℝ) (hu : 0 < u) : scaledExpNegInvProfile A c₀ (c₀ - u) = Real.exp (A - u⁻¹) := by
  unfold scaledExpNegInvProfile; rw [sub_sub_cancel, expNegInvCutoff_eq_exp_neg_inv_of_pos hu, ← Real.exp_add]; ring_nf

end ExpNegInvProfile

open ExpNegInvProfile in
theorem profileFunctions_exist : ProfileFunctionsExist := by
  intro c hc
  set c₀ := c / 2 with hc₀
  have hc₀p : 0 < c₀ := by positivity
  set A := c₀⁻¹ + 1 with hA
  have hApos : 0 < A := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u₂ := A⁻¹ with hu₂
  set u₃ := (A + Real.log 2)⁻¹ with hu₃
  have hu₂p : 0 < u₂ := by positivity
  have hu₃p : 0 < u₃ := by positivity
  have hu₃₂ : u₃ < u₂ := inv_strictAnti₀ hApos (by linarith)
  have hu₂c : u₂ < c₀ := by
    rw [hu₂]
    calc A⁻¹ < (c₀⁻¹)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      _ = c₀ := inv_inv c₀
  have hc₀₁ : c₀ < c := by linarith
  have hd1 : 0 < c - c₀ := by linarith
  have hd3 : 0 < c₀ - (c₀ - u₃) := by linarith
  refine ⟨{
    transitionPoint := c₀, saturationPoint := c, unitLevelPoint := c₀ - u₂, halfLevelPoint := c₀ - u₃
    decreasingProfile := scaledExpNegInvProfile A c₀
    increasingCutoff := fun x => Real.smoothTransition ((x - c₀) / (c - c₀))
    decreasingCutoff := fun x => Real.smoothTransition ((c₀ - x) / (c₀ - (c₀ - u₃)))
    thresholds_pos_lt := ⟨by linarith, by linarith, by linarith, hc₀₁⟩
    contDiff_profiles := ⟨contDiff_scaledExpNegInvProfile A c₀,
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)⟩
    profile_eq_zero_of_le := fun x hx => scaledExpNegInvProfile_eq_zero_of_le A c₀ hx
    deriv_profile_neg_of_lt := fun x hx => deriv_scaledExpNegInvProfile_neg_of_lt A c₀ hx
    profile_values_at_thresholds := ⟨?_, ?_⟩
    increasingCutoff_mem_unitInterval := ?_
    decreasingCutoff_mem_unitInterval := ?_ }, rfl⟩
  · rw [scaledExpNegInvProfile_sub_eq_exp A c₀ u₂ hu₂p, hu₂, inv_inv, sub_self, Real.exp_zero]
  · rw [scaledExpNegInvProfile_sub_eq_exp A c₀ u₃ hu₃p, hu₃, inv_inv, show A - (A + Real.log 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · intro x
    refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, ⟨fun h => ?_, fun h => ?_⟩,
      fun h => ?_⟩
    · by_contra hx
      have hx' : x ≤ c₀ := not_lt.1 hx
      have : (x - c₀) / (c - c₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le
      rw [Real.smoothTransition.zero_of_nonpos this] at h
      exact lt_irrefl _ h
    · exact Real.smoothTransition.pos_of_pos (div_pos (by linarith) hd1)
    · exact Real.smoothTransition.one_of_one_le ((one_le_div hd1).2 (by linarith))
  · intro x
    refine ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, fun h => ?_, fun h => ?_⟩
    · exact Real.smoothTransition.one_of_one_le ((one_le_div hd3).2 (by linarith))
    · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd3.le)

instance instFactProfileFunctionsExist : Fact ProfileFunctionsExist := ⟨profileFunctions_exist⟩

end MonopoleEquations
