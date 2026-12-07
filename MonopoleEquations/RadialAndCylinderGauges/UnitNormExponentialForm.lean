import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.QuaternionExponentialUnitary
open scoped Quaternion
noncomputable section
namespace MonopoleEquations
namespace IsotropyCubeCriterion
open PlanarFieldEquations

lemma exists_eq_cexp_pi_mul_I_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) : ∃ t : ℝ, z = Complex.exp (Real.pi * t * Complex.I) := by
  refine ⟨Complex.arg z / Real.pi, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ((Real.pi : ℝ) : ℂ) * ((Complex.arg z / Real.pi : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    push_cast; field_simp
  rw [e]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
  simp

lemma exists_conj_eq_quaternionExpJ_of_normSq_eq_one (q : ℍ) (hq : Quaternion.normSq q = 1) :
    ∃ p : ℍ, Quaternion.normSq p = 1 ∧ ∃ a : ℝ, |a| ≤ 1 / 2 ∧
      p * q * star p = quaternionExpJ (Real.pi * a - Real.pi / 2) := by
  have hq' : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [Quaternion.normSq_def'] at hq; exact hq
  have hx1 : -1 ≤ q.re := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, sq_nonneg (q.re + 1)]
  have hx2 : q.re ≤ 1 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, sq_nonneg (q.re - 1)]
  set r := Real.sqrt (1 - q.re ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [hrdef, Real.sq_sqrt (by nlinarith)]; linarith
  have hpi := Real.pi_pos
  set a : ℝ := 1 / 2 - Real.arccos q.re / Real.pi with hadef
  have ha : Real.pi * a - Real.pi / 2 = -Real.arccos q.re := by
    rw [hadef]; field_simp; ring
  have habs : |a| ≤ 1 / 2 := by
    have h0 : 0 ≤ Real.arccos q.re / Real.pi := div_nonneg (Real.arccos_nonneg _) hpi.le
    have h1 : Real.arccos q.re / Real.pi ≤ 1 := (div_le_one hpi).2 (Real.arccos_le_pi _)
    rw [abs_le]; constructor <;> linarith
  have hT : quaternionExpJ (Real.pi * a - Real.pi / 2) = quaternionMk q.re 0 (-r) 0 := by
    rw [ha]; ext <;> simp [quaternionExpJ, Real.cos_arccos hx1 hx2, Real.sin_arccos, hrdef]
  refine (by_cases (fun hc : q.imI = 0 ∧ q.imK = 0 ∧ 0 ≤ q.imJ => ?_) (fun hc => ?_))
  · obtain ⟨hb, hd, hc0⟩ := hc
    have hrc : r = q.imJ := by
      have : (r - q.imJ) * (r + q.imJ) = 0 := by rw [hb, hd] at hr; nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    refine ⟨imaginaryUnits 0, by simp [imaginaryUnits, Quaternion.normSq_def'], a, habs, ?_⟩
    rw [hT]
    ext <;> simp [imaginaryUnits, hb, hd, hrc]
  · set p0 : ℍ := quaternionMk (r - q.imJ) q.imK 0 (-q.imI) with hp0
    set N : ℝ := Quaternion.normSq p0 with hN
    have hN' : N = (r - q.imJ) ^ 2 + q.imK ^ 2 + q.imI ^ 2 := by
      rw [hN, Quaternion.normSq_def']; simp [hp0]
    have hNpos : 0 < N := by
      rw [hN']
      by_contra hneg
      have h1 : r - q.imJ = 0 := by nlinarith [sq_nonneg (r - q.imJ), sq_nonneg q.imK, sq_nonneg q.imI]
      have h2 : q.imK = 0 := by nlinarith [sq_nonneg (r - q.imJ), sq_nonneg q.imK, sq_nonneg q.imI]
      have h3 : q.imI = 0 := by nlinarith [sq_nonneg (r - q.imJ), sq_nonneg q.imK, sq_nonneg q.imI]
      exact hc ⟨h3, h2, by linarith⟩
    have key : p0 * q * star p0 = N • quaternionMk q.re 0 (-r) 0 := by
      rw [hN']
      ext <;> simp [hp0] <;>
        first
        | ring1
        | linear_combination q.imI * hr | linear_combination (-q.imI) * hr
        | linear_combination (r - q.imJ) * hr | linear_combination (q.imJ - r) * hr
        | linear_combination q.imK * hr | linear_combination (-q.imK) * hr
    set s : ℝ := (Real.sqrt N)⁻¹ with hs
    have hs2 : s * s * N = 1 := by
      rw [hs, ← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
    refine ⟨s • p0, ?_, a, habs, ?_⟩
    · rw [Quaternion.normSq_smul, ← hN]; nlinarith
    · have hst : star (s • p0) = s • star p0 := by ext <;> simp
      rw [hT, hst, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, key, smul_smul, smul_smul, hs2, one_smul]

end IsotropyCubeCriterion
end MonopoleEquations
