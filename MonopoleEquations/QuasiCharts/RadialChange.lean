import MonopoleEquations.QuasiCharts.RadialModelCoordinate
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace RadialModelCoordinate
open TubeModelGeometry

theorem isSmoothNear_radialFactor {z : ℂ} (hz : z ≠ 0) : IsSmoothNear radialFactor z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy using contDiffAt_radialFactor hy

theorem isSmoothNear_modelCoordinate {z : ℂ} (hz : z ≠ 0) : IsSmoothNear modelCoordinate z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy using contDiffAt_modelCoordinate hy

theorem modelCoordinate_eq_self_of_le_norm {z : ℂ} (h : 1 / 4 ≤ ‖z‖) : modelCoordinate z = z := by
  rw [modelCoordinate_eq_radialFactor_smul, radialFactor_eq_radiusOfNormSq, radiusOfNormSq_eq_one (by nlinarith), one_smul]

def modelCoordinateInv (z : ℂ) : ℂ := if z = 0 then 0 else Function.invFunOn modelCoordinate {0}ᶜ z

theorem modelCoordinate_modelCoordinateInv {z : ℂ} (hz : z ≠ 0) : modelCoordinate (modelCoordinateInv z) = z ∧ modelCoordinateInv z ≠ 0 := by
  have hs : z ∈ modelCoordinate '' {0}ᶜ := bijOn_modelCoordinate.surjOn hz
  simp only [modelCoordinateInv, if_neg hz]
  exact ⟨Function.invFunOn_eq hs, Function.invFunOn_mem hs⟩

theorem modelCoordinateInv_modelCoordinate {z : ℂ} (hz : z ≠ 0) : modelCoordinateInv (modelCoordinate z) = z :=
  injOn_modelCoordinate (modelCoordinate_modelCoordinateInv (modelCoordinate_ne_zero hz)).2 hz (modelCoordinate_modelCoordinateInv (modelCoordinate_ne_zero hz)).1

theorem modelCoordinateInv_neg (z : ℂ) : modelCoordinateInv (-z) = -modelCoordinateInv z := by
  by_cases hz : z = 0
  · subst hz; simp [modelCoordinateInv]
  have hn : -z ≠ 0 := neg_ne_zero.2 hz
  exact injOn_modelCoordinate (modelCoordinate_modelCoordinateInv hn).2 (neg_ne_zero.2 (modelCoordinate_modelCoordinateInv hz).2)
    (by rw [(modelCoordinate_modelCoordinateInv hn).1, modelCoordinate_neg, (modelCoordinate_modelCoordinateInv hz).1])

theorem contDiffAt_modelCoordinateInv {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ modelCoordinateInv z := by
  obtain ⟨hza, ha⟩ := modelCoordinate_modelCoordinateInv hz
  set a := modelCoordinateInv z with ha_def
  have hdet : (fderiv ℝ modelCoordinate a).det ≠ 0 := (det_fderiv_modelCoordinate_pos ha).ne'
  set f' := (fderiv ℝ modelCoordinate a).toContinuousLinearEquivOfDetNeZero hdet
  have hf : ContDiffAt ℝ ∞ modelCoordinate a := contDiffAt_modelCoordinate ha
  have hf' : HasFDerivAt modelCoordinate (f' : ℂ →L[ℝ] ℂ) a := by
    simp only [f', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hL := hf.to_localInverse hf' hn
  have hs := hf.hasStrictFDerivAt' hf' hn
  have hright : ∀ᶠ y in 𝓝 (modelCoordinate a), modelCoordinate (hf.localInverse hf' hn y) = y :=
    hs.eventually_right_inverse
  have hcont : ContinuousAt (hf.localInverse hf' hn) (modelCoordinate a) := hs.localInverse_continuousAt
  have hne : ∀ᶠ y in 𝓝 (modelCoordinate a), hf.localInverse hf' hn y ∈ ({0}ᶜ : Set ℂ) :=
    hcont.eventually_mem (isOpen_compl_singleton.mem_nhds
      (by rw [hf.localInverse_apply_image hf' hn]; exact ha))
  have h0 : ∀ᶠ y in 𝓝 (modelCoordinate a), y ∈ ({0}ᶜ : Set ℂ) := isOpen_compl_singleton.mem_nhds (modelCoordinate_ne_zero ha)
  have heq : modelCoordinateInv =ᶠ[𝓝 (modelCoordinate a)] hf.localInverse hf' hn := by
    filter_upwards [hright, hne, h0] with y h1 h2 h3
    exact injOn_modelCoordinate (modelCoordinate_modelCoordinateInv h3).2 h2 (by rw [(modelCoordinate_modelCoordinateInv h3).1, h1])
  have := hL.congr_of_eventuallyEq heq
  rwa [hza] at this

theorem isSmoothNear_modelCoordinateInv {z : ℂ} (hz : z ≠ 0) : IsSmoothNear modelCoordinateInv z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy using contDiffAt_modelCoordinateInv hy

theorem contDiffOn_modelCoordinate_sub_self : ContDiffOn ℝ ∞ (fun w => modelCoordinate w - w) {0}ᶜ :=
  fun _ hw => ((contDiffAt_modelCoordinate hw).sub contDiffAt_id).contDiffWithinAt

theorem invTubeRadius_div_ten_pos : 0 < invTubeRadius / 10 := by norm_num [invTubeRadius]

theorem exists_norm_iteratedFDeriv_modelCoordinate_sub_le (j : ℕ) : ∃ C, ∀ z : ℂ, invTubeRadius / 10 ≤ ‖z‖ →
    ‖iteratedFDeriv ℝ j (fun w => modelCoordinate w - w) z‖ ≤ C := by
  set K : Set ℂ := closedBall 0 (1 / 2) ∩ {z | invTubeRadius / 10 ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall 0 (1 / 2)).inter_right (isClosed_le continuous_const continuous_norm)
  have hKs : K ⊆ {0}ᶜ := by
    intro z hz h
    simp only [mem_singleton_iff] at h
    have := hz.2; simp only [mem_ofPred_eq, h, norm_zero] at this
    linarith [invTubeRadius_div_ten_pos]
  have hc : ContinuousOn (iteratedFDeriv ℝ j (fun w => modelCoordinate w - w)) {0}ᶜ := by
    have := contDiffOn_modelCoordinate_sub_self.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn
    exact this.congr (fun x hx => (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hx).symm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
  refine ⟨max C 0, fun z hz => ?_⟩
  by_cases h : ‖z‖ ≤ 1 / 2
  · exact (hC z ⟨by simpa using h, hz⟩).trans (le_max_left _ _)
  · have he : (fun w => modelCoordinate w - w) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 / 4 : ℝ) < ‖z‖ by linarith)] with y hy
      rw [modelCoordinate_eq_self_of_le_norm hy.le, sub_self]
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp

theorem exists_pos_le_norm_modelCoordinate_and_fderiv : ∃ c > 0, ∀ z : ℂ, invTubeRadius / 10 ≤ ‖z‖ → c ≤ ‖modelCoordinate z‖ ∧ ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ modelCoordinate z v‖ := by
  have hδ : invTubeRadius / 10 = 1 / 10000 := by norm_num [invTubeRadius]
  refine ⟨8 * (invTubeRadius / 10) ^ 3, by positivity, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hz; linarith [invTubeRadius_div_ten_pos]
  have hrs : 8 * (invTubeRadius / 10) ^ 2 ≤ radialFactor z := by
    rw [radialFactor_eq_radiusOfNormSq, ← radiusOfNormSq_eq_eight_mul (by positivity) (by rw [hδ]; norm_num)]
    exact monotoneOn_radiusOfNormSq (show (0 : ℝ) < (invTubeRadius / 10) ^ 2 by positivity) (norm_sq_pos hz0)
      (pow_le_pow_left₀ invTubeRadius_div_ten_pos.le hz 2)
  have h3 : 8 * (invTubeRadius / 10) ^ 3 ≤ 8 * (invTubeRadius / 10) ^ 2 := by rw [hδ]; norm_num
  refine ⟨?_, fun v => ?_⟩
  · rw [modelCoordinate_eq_radialFactor_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (radialFactor_pos z)]
    calc 8 * (invTubeRadius / 10) ^ 3 = 8 * (invTubeRadius / 10) ^ 2 * (invTubeRadius / 10) := by ring
      _ ≤ radialFactor z * ‖z‖ := mul_le_mul hrs hz invTubeRadius_div_ten_pos.le (radialFactor_pos z).le
  · calc 8 * (invTubeRadius / 10) ^ 3 * ‖v‖ ≤ radialFactor z * ‖v‖ :=
          mul_le_mul_of_nonneg_right (h3.trans hrs) (norm_nonneg _)
      _ ≤ ‖fderiv ℝ modelCoordinate z v‖ := radialFactor_mul_norm_le_norm_fderiv_modelCoordinate hz0 v

end RadialModelCoordinate

namespace TubeModelGeometry
open RadialModelCoordinate

theorem isRadialChange : IsRadialChange where
  smooth_of_ne_zero z hz := ⟨isSmoothNear_radialFactor hz, isSmoothNear_modelCoordinate hz, radialFactor_pos z, by rw [radialFactor_eq_radiusOfNormSq]; exact radiusOfNormSq_le_one (norm_sq_pos hz),
    modelCoordinate_ne_zero hz, det_fderiv_modelCoordinate_pos hz⟩
  neg_eq z := ⟨modelCoordinate_neg z, radialFactor_neg z⟩
  radialFactor_eq_of_norm_le z hz h := by rw [radialFactor_eq_radiusOfNormSq, radiusOfNormSq_eq_eight_mul (norm_sq_pos hz) (by nlinarith [norm_nonneg z])]
  eq_self_of_le_norm z h := modelCoordinate_eq_self_of_le_norm h
  norm_lt_iff z w hz hw := norm_modelCoordinate_lt_iff hz hw
  bijOn_compl_zero := bijOn_modelCoordinate
  exists_smooth_inverse := ⟨modelCoordinateInv, fun z hz => ⟨modelCoordinateInv_modelCoordinate hz, (modelCoordinate_modelCoordinateInv hz).1, (modelCoordinate_modelCoordinateInv hz).2, isSmoothNear_modelCoordinateInv hz⟩, modelCoordinateInv_neg⟩
  bounded_iteratedFDeriv_sub_id := exists_norm_iteratedFDeriv_modelCoordinate_sub_le
  exists_lower_bound := exists_pos_le_norm_modelCoordinate_and_fderiv

instance instFactIsRadialChange : Fact IsRadialChange := ⟨isRadialChange⟩

end TubeModelGeometry
end MonopoleEquations
