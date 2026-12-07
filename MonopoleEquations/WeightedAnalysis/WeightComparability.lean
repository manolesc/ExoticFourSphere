import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace WeightedMollifierBound
open WeightedPuncturedPlane

theorem rpow_le_pow_abs_mul_rpow {a b C q : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C) (h1 : a ≤ C * b)
    (h2 : b ≤ C * a) : a ^ q ≤ C ^ |q| * b ^ q := by
  have hC0 : 0 < C := by linarith
  rcases le_or_gt 0 q with hq | hq
  · rw [abs_of_nonneg hq, ← Real.mul_rpow hC0.le hb.le]
    exact Real.rpow_le_rpow ha.le h1 hq
  · rw [abs_of_neg hq]
    have h3 : b / C ≤ a := by rw [div_le_iff₀ hC0]; linarith
    have h4 := Real.rpow_le_rpow_of_nonpos (div_pos hb hC0) h3 hq.le
    rw [Real.div_rpow hb.le hC0.le] at h4
    rw [Real.rpow_neg hC0.le]
    rw [div_eq_mul_inv, mul_comm] at h4
    exact h4

theorem exists_lengthScale_slowWeight_comparable (hW : ScaleFunctionsProperties) : ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ z ∈ originComplement, ∀ w, ‖w - z‖ ≤ lengthScale z / 4 → w ∈ originComplement ∧
    lengthScale w ≤ Cg * lengthScale z ∧ lengthScale z ≤ Cg * lengthScale w ∧ slowWeight w ≤ Cg * slowWeight z ∧ slowWeight z ≤ Cg * slowWeight w := by
  obtain ⟨-, -, hall, -, ⟨C, hC⟩, -⟩ := hW
  have h1 : (1 : ℂ) ∈ originComplement := by simp [originComplement]
  have h2 := (hC 1 h1 1 (by simp; linarith [(hall 1).1])).2.1
  have h3 := (hall 1).1
  refine ⟨C, ?_, hC⟩
  by_contra h
  push Not at h
  nlinarith

theorem integrable_of_continuousOn_of_eq_zero_off_compact {F : ℂ → ℝ} {K : Set ℂ} (hF : ContinuousOn F originComplement) (hK : IsCompact K) (hKO : K ⊆ originComplement)
    (h0 : ∀ z, z ∉ K → F z = 0) : Integrable F := by
  have hI : IntegrableOn F K := (hF.mono hKO).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hI
  intro z hz
  by_contra h
  exact hz (h0 z h)

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := by
  rw [ae_iff]
  have : {a : ℂ | ¬ a ∈ originComplement} = {0} := by ext; simp [originComplement]
  rw [this]
  exact measure_singleton 0

theorem integrable_and_integral_convolution_eq_mul {ker H : ℂ → ℝ} (hk : Integrable ker) (hH : Integrable H) :
    Integrable (fun z => ∫ y, ker y * H (z - y)) ∧
      ∫ z, ∫ y, ker y * H (z - y) = (∫ y, ker y) * ∫ z, H z := by
  have e : (fun z => ∫ y, ker y * H (z - y)) = convolution ker H (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext z; rfl
  rw [e]
  exact ⟨hk.integrable_convolution _ hH, integral_convolution _ hk hH⟩

theorem exists_weight_le_mul_of_norm_sub_le (hW : ScaleFunctionsProperties) {m : ℂ → ℝ} (hm : IsWeight m) : ∃ Cm : ℝ, 0 < Cm ∧
    ∀ z ∈ originComplement, ∀ w, ‖w - z‖ ≤ lengthScale z / 8 → m z ≤ Cm * m w := by
  obtain ⟨Cg, hCg1, hg⟩ := exists_lengthScale_slowWeight_comparable hW
  obtain ⟨-, -, hall, -⟩ := hW
  obtain ⟨Cw, hCw⟩ := hm.scaledJetNormSq_le_sq 1
  set Cw' := max Cw 1 with hCw'
  refine ⟨Real.exp (Cw' * Cg / 8), Real.exp_pos _, ?_⟩
  intro z hz w hw
  have hlz := (hall z).1
  have hsub : ∀ u ∈ closedBall z (lengthScale z / 8), u ∈ originComplement ∧ lengthScale z ≤ Cg * lengthScale u := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have := hg z hz u (by linarith)
    exact ⟨this.1, this.2.2.1⟩
  have hder : ∀ u ∈ closedBall z (lengthScale z / 8), HasFDerivWithinAt (fun x => Real.log (m x))
      ((m u)⁻¹ • fderiv ℝ m u) (closedBall z (lengthScale z / 8)) u := by
    intro u hu
    obtain ⟨huO, -⟩ := hsub u hu
    have hd : DifferentiableAt ℝ m u :=
      (hm.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds huO)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.log (hm.pos u huO).ne').hasFDerivWithinAt
  have hbd : ∀ u ∈ closedBall z (lengthScale z / 8), ‖(m u)⁻¹ • fderiv ℝ m u‖ ≤ Cw' * Cg / lengthScale z := by
    intro u hu
    obtain ⟨huO, hle⟩ := hsub u hu
    have hmu := hm.pos u huO
    have hlu := (hall u).1
    have hj := hCw u huO
    have e : scaledJetNormSq 1 m u = m u ^ 2 + (lengthScale u * ‖fderiv ℝ m u‖) ^ 2 := by
      simp [scaledJetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
    rw [e] at hj
    set a := lengthScale u * ‖fderiv ℝ m u‖ / m u with ha_def
    have ha0 : 0 ≤ a := by positivity
    have ha2 : a ^ 2 ≤ Cw' := by
      rw [ha_def, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [le_max_left Cw 1, sq_nonneg (m u)]
    have ha : a ≤ Cw' := by nlinarith [le_max_right Cw 1]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hmu.le]
    have e2 : (m u)⁻¹ * ‖fderiv ℝ m u‖ = a / lengthScale u := by
      rw [ha_def]; field_simp
    rw [e2]
    calc a / lengthScale u ≤ Cw' / lengthScale u := div_le_div_of_nonneg_right ha hlu.le
      _ ≤ Cw' * Cg / lengthScale z := by
        rw [div_le_div_iff₀ hlu hlz]
        have : 0 ≤ Cw' := le_trans zero_le_one (le_max_right Cw 1)
        nlinarith
  have hwin : w ∈ closedBall z (lengthScale z / 8) := by rw [mem_closedBall, dist_eq_norm]; exact hw
  have hmv := (convex_closedBall z (lengthScale z / 8)).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (mem_closedBall_self (by positivity)) hwin
  have hmz := hm.pos z hz
  have hmw := hm.pos w (hsub w hwin).1
  have hL : Real.log (m z) - Real.log (m w) ≤ Cw' * Cg / 8 := by
    rw [Real.norm_eq_abs] at hmv
    have h3 : Cw' * Cg / lengthScale z * ‖w - z‖ ≤ Cw' * Cg / 8 := by
      have : 0 ≤ Cw' * Cg / lengthScale z := by
        have : 0 ≤ Cw' := le_trans zero_le_one (le_max_right Cw 1)
        positivity
      calc Cw' * Cg / lengthScale z * ‖w - z‖ ≤ Cw' * Cg / lengthScale z * (lengthScale z / 8) :=
            mul_le_mul_of_nonneg_left hw this
        _ = Cw' * Cg / 8 := by field_simp
    linarith [abs_le.mp hmv]
  calc m z = Real.exp (Real.log (m z)) := (Real.exp_log hmz).symm
    _ ≤ Real.exp (Cw' * Cg / 8 + Real.log (m w)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Cw' * Cg / 8) * m w := by rw [Real.exp_add, Real.exp_log hmw]

end WeightedMollifierBound
end MonopoleEquations
