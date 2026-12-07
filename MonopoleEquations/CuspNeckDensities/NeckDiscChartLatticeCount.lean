import MonopoleEquations.CuspNeckDensities.NeckDiscChartHolomorphy
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


variable {P : LengthIndependentData}

theorem exists_card_le_modulus_neckDiscChart_preimage_lattice [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {l X ε : ℝ} {ζ : ℂ} (c : IsNeckCentre P l ζ X ε) (x : ℂ) :
    ∃ T : Finset ℂ, (T.card : ℝ) ≤ l ∧
      ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, neckDiscChart P l ε ζ ξ' = x + rectangularLatticePoint P.baseModulus j k) → ξ' ∈ T := by
  classical
  have cs := constant_bounds hS
  have hl := c.baseModulus_le hS
  have hl3 := c.three_mul_baseModulus_le
  obtain ⟨e0, -, -, e3⟩ := c.radius_bounds hS
  have hε : 0 < ε := by linarith
  by_cases hE : ∃ ξ₀ ∈ ball (0 : ℂ) 1, ∃ j k, neckDiscChart P l ε ζ ξ₀ = x + rectangularLatticePoint P.baseModulus j k
  swap
  · exact ⟨∅, by simp; linarith, fun ξ' hξ' h => (hE ⟨ξ', hξ', h⟩).elim⟩
  obtain ⟨ξ₀, h0, j0, k0, q0⟩ := hE
  set K : ℕ := ⌈ε / π⌉₊ with hK
  refine ⟨(Finset.Icc (-(K : ℤ)) K).image (fun n : ℤ => ξ₀ + n * (2 * π * I) / ε), ?_, ?_⟩
  · have h1 := Finset.card_image_le (s := Finset.Icc (-(K : ℤ)) K) (f := fun n : ℤ => ξ₀ + n * (2 * π * I) / ε)
    rw [Int.card_Icc] at h1
    have h2 : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [h2] at h1
    have h3 : ((Finset.image (fun n : ℤ => ξ₀ + n * (2 * π * I) / ε) (Finset.Icc (-(K : ℤ)) K)).card : ℝ)
        ≤ 2 * K + 1 := by exact_mod_cast h1
    have h4 : (K : ℝ) < ε / π + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : ε / π ≤ ε / 3 := div_le_div_of_nonneg_left hε.le (by norm_num) Real.pi_gt_three.le
    linarith
  · intro ξ' hξ' ⟨j, k, q⟩
    have s1 := norm_surfacePoint_lt hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hξ')
    have s0 := norm_surfacePoint_lt hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS h0)
    have hd : surfacePoint P l (ζ * exp (ε * ξ')) - surfacePoint P l (ζ * exp (ε * ξ₀)) = rectangularLatticePoint P.baseModulus (j - j0) (k - k0) := by
      have := congrArg₂ (· - ·) q q0
      simp only [neckDiscChart] at this
      rw [this, rectangularLatticePoint, rectangularLatticePoint, rectangularLatticePoint]; push_cast; ring
    have hn : ‖rectangularLatticePoint P.baseModulus (j - j0) (k - k0)‖ < 1 / 200 := by
      rw [← hd]; calc _ ≤ _ := norm_sub_le _ _
        _ < _ := by linarith
    have hre := (Complex.abs_re_le_norm (rectangularLatticePoint P.baseModulus (j - j0) (k - k0))).trans_lt hn
    have him := (Complex.abs_im_le_norm (rectangularLatticePoint P.baseModulus (j - j0) (k - k0))).trans_lt hn
    simp only [rectangularLatticePoint, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    have hj : j - j0 = 0 := by
      by_contra hne
      have a : (1 : ℝ) ≤ |((j - j0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have b : |((j - j0 : ℤ) : ℝ) * P.baseModulus| = |((j - j0 : ℤ) : ℝ)| * P.baseModulus := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < P.baseModulus)]
      have : |((j - j0 : ℤ) : ℝ) * P.baseModulus| < 1 / 200 := by simpa using hre
      nlinarith
    have hk : k - k0 = 0 := by
      by_contra hne
      have a : (1 : ℝ) ≤ |((k - k0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have b : |((k - k0 : ℤ) : ℝ) * (2 * π)| = |((k - k0 : ℤ) : ℝ)| * (2 * π) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have : |((k - k0 : ℤ) : ℝ) * (2 * π)| < 1 / 200 := by simpa using him
      nlinarith [Real.pi_gt_three]
    have hpt : surfacePoint P l (ζ * exp (ε * ξ')) = surfacePoint P l (ζ * exp (ε * ξ₀)) := by
      rw [← sub_eq_zero, hd, hj, hk, latticePoint_zero_zero]
    have hr : localCoordAtOne (exp (surfacePoint P l (ζ * exp (ε * ξ')))) = localCoordAtOne (exp (surfacePoint P l (ζ * exp (ε * ξ₀)))) := by rw [hpt]
    rw [localCoordAtOne_exp_surfacePoint hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hξ'), localCoordAtOne_exp_surfacePoint hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS h0)] at hr
    have hr2 := congrArg (radialNeckMap P.profile P.profileInv P.baseModulus l) hr
    have pl : 0 < l := by linarith
    have pl0 : 0 < P.baseModulus := by linarith
    rw [MonopoleEquations.LongNeckCharts.radialNeckRescale_comp hS.isAdmissible.isNeckCoordinate pl pl0 pl, MonopoleEquations.LongNeckCharts.radialNeckRescale_comp hS.isAdmissible.isNeckCoordinate pl pl0 pl,
      MonopoleEquations.LongNeckCharts.radialNeckRescale_self hS.isAdmissible.isNeckCoordinate pl, MonopoleEquations.LongNeckCharts.radialNeckRescale_self hS.isAdmissible.isNeckCoordinate pl] at hr2
    have he := mul_left_cancel₀ c.coord_ne_zero hr2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    rw [Finset.mem_image]
    refine ⟨n, ?_, ?_⟩
    · have hi := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
        Complex.intCast_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_one, mul_zero, zero_mul, add_zero, sub_zero] at hi
      have a1 := (abs_re_le_one_and_abs_im_lt_one_of_mem_ball hξ').2
      have a0 := (abs_re_le_one_and_abs_im_lt_one_of_mem_ball h0).2
      have hb : |(n : ℝ)| * (2 * π) < 2 * ε := by
        have : (n : ℝ) * (2 * π) = ε * (ξ'.im - ξ₀.im) := by linarith
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * π), ← abs_mul, this, abs_mul, abs_of_pos hε]
        have := abs_sub (ξ'.im) (ξ₀.im)
        nlinarith [abs_nonneg (ξ'.im - ξ₀.im)]
      have hc : |(n : ℝ)| < ε / π := by
        rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
      have hK' : ε / π ≤ (K : ℝ) := Nat.le_ceil _
      have : |(n : ℝ)| < (K : ℝ) := by linarith
      rw [← Int.cast_abs] at this
      have : |n| < (K : ℤ) := by exact_mod_cast this
      rw [Finset.mem_Icc]; constructor <;> linarith [neg_abs_le n, le_abs_self n]
    · apply mul_left_cancel₀ hεc
      have e2 : (ε : ℂ) * ((n : ℂ) * (2 * π * I) / ε) = n * (2 * π * I) := by field_simp
      rw [hn, mul_add, e2]

end MonopoleEquations.LongNeckCharts
