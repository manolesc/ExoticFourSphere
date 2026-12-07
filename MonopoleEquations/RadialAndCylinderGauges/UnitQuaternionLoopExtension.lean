import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionLoopExtension

lemma sub_smul_add_smul_ne_zero_of_ne_neg {u v : ℍ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (1 - t) • u + t • v ≠ 0 := by
  intro h
  have h2 : (1 - t) • u = -(t • v) := eq_neg_of_add_eq_zero_left h
  have h3 : ‖(1 - t) • u‖ = ‖t • v‖ := by rw [h2, norm_neg]
  rw [norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0] at h3
  have ht : t = 1 / 2 := by linarith
  subst ht
  apply huv
  have : (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • (-v) := by
    rw [smul_neg, ← h2]; norm_num
  exact smul_right_injective ℍ (by norm_num : (1 / 2 : ℝ) ≠ 0) this

lemma exists_norm_eq_one_ne_one_forall_ne (q : ℝ → ℍ) (hq : ContDiff ℝ 1 q) :
    ∃ u : ℍ, ‖u‖ = 1 ∧ u ≠ 1 ∧ ∀ θ, u ≠ q θ := by
  set F : ℝ × ℝ → ℍ := fun x => x.1 • q x.2 with hF
  have hFc : ContDiff ℝ 1 F := contDiff_fst.smul (hq.comp contDiff_snd)
  have hrk : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ ℍ := by
    rw [Quaternion.finrank_eq_four, Module.finrank_prod, Module.finrank_self]; norm_num
  have hd := hFc.dense_compl_range_of_finrank_lt_finrank hrk
  obtain ⟨v, hv, hvre⟩ := hd.exists_mem_open (U := {v : ℍ | v.re < 0})
    (isOpen_lt Quaternion.continuous_re continuous_const) ⟨-1, by simp⟩
  have hv0 : v ≠ 0 := by
    rintro rfl; exact hv ⟨(0, 0), by simp [F]⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · intro h
    have := congrArg (fun x : ℍ => x.re) h
    simp at this
    have hvre' : v.re < 0 := hvre
    have : ‖v‖⁻¹ * v.re < 0 := mul_neg_of_pos_of_neg (by positivity) hvre'
    linarith
  · intro θ h
    apply hv
    refine ⟨(‖v‖, θ), ?_⟩
    simp only [F, ← h, smul_smul, mul_inv_cancel₀ hn, one_smul]

def pathThroughNeg (u : ℍ) (q : ℝ → ℍ) (w : ℂ) : ℍ :=
  (1 - Real.smoothTransition (2 * w.re)) • (1 : ℍ) +
    (Real.smoothTransition (2 * w.re) - Real.smoothTransition (2 * w.re - 1)) • (-u) +
    Real.smoothTransition (2 * w.re - 1) • q w.im

lemma pathThroughNeg_ne_zero {u : ℍ} {q : ℝ → ℍ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) (huq : ∀ θ, u ≠ q θ)
    (hqn : ∀ θ, ‖q θ‖ = 1) (w : ℂ) : pathThroughNeg u q w ≠ 0 := by
  rcases le_total w.re (1 / 2) with h | h
  · have h2 : Real.smoothTransition (2 * w.re - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have := sub_smul_add_smul_ne_zero_of_ne_neg (u := 1) (v := -u) (by simp) (by rw [norm_neg, hu]) (by rw [neg_neg]; exact hu1.symm)
      (Real.smoothTransition.nonneg (2 * w.re)) (Real.smoothTransition.le_one _)
    simpa [pathThroughNeg, h2] using this
  · have h1 : Real.smoothTransition (2 * w.re) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have := sub_smul_add_smul_ne_zero_of_ne_neg (u := -u) (v := q w.im) (by rw [norm_neg, hu]) (hqn _)
      (fun e => huq w.im (neg_inj.1 e))
      (Real.smoothTransition.nonneg (2 * w.re - 1)) (Real.smoothTransition.le_one _)
    simpa [pathThroughNeg, h1] using this

lemma exists_contDiff_unit_extension_of_periodic (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ θ, ‖q θ‖ = 1)
    (hp : ∀ θ, q (θ + Real.pi) = q θ) : ∃ Q : ℂ → ℍ, ContDiff ℝ ∞ Q ∧ (∀ w, ‖Q w‖ = 1) ∧
      (∀ w, Q (w + Real.pi * Complex.I) = Q w) ∧ (∀ w : ℂ, w.re ≤ 0 → Q w = 1) ∧
      ∀ w : ℂ, 1 ≤ w.re → Q w = q w.im := by
  obtain ⟨u, hu, hu1, huq⟩ := exists_norm_eq_one_ne_one_forall_ne q (hq.of_le (by simp))
  have hne := pathThroughNeg_ne_zero hu hu1 huq hqn
  have hb1 : ContDiff ℝ ∞ (fun w : ℂ => Real.smoothTransition (2 * w.re)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)
  have hb2 : ContDiff ℝ ∞ (fun w : ℂ => Real.smoothTransition (2 * w.re - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)
  have hqi : ContDiff ℝ ∞ (fun w : ℂ => q w.im) := hq.comp Complex.imCLM.contDiff
  have hB : ContDiff ℝ ∞ (pathThroughNeg u q) := by
    unfold pathThroughNeg
    exact (((contDiff_const.sub hb1).smul contDiff_const).add ((hb1.sub hb2).smul contDiff_const)).add
      (hb2.smul hqi)
  refine ⟨fun w => ‖pathThroughNeg u q w‖⁻¹ • pathThroughNeg u q w, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hB.norm ℝ hne).inv fun w => norm_ne_zero_iff.2 (hne w)).smul hB
  · intro w
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne w))]
  · intro w
    simp [pathThroughNeg, hp]
  · intro w hw
    have h1 : Real.smoothTransition (2 * w.re) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h2 : Real.smoothTransition (2 * w.re - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [pathThroughNeg, h1, h2]
  · intro w hw
    have h1 : Real.smoothTransition (2 * w.re) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (2 * w.re - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [pathThroughNeg, h1, h2, hqn]

end UnitQuaternionLoopExtension
end MonopoleEquations
