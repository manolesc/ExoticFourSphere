import MonopoleEquations.CuspNeckDensities.TwistCoordinateDerivative
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def pointsOnLineNegTwo (N : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(N:ℤ)) N).image fun k : ℤ => (-k, 2 * k)
def pointsOnLineNegTwoAddOne (N : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (-(N:ℤ)) N).image fun k : ℤ => (-k, 2 * k + 1)

lemma zero_mem_pointsOnLineNegTwo (N : ℕ) : ((0:ℤ), (0:ℤ)) ∈ pointsOnLineNegTwo N :=
  Finset.mem_image.mpr ⟨0, by simp [Finset.mem_Icc], by simp⟩

lemma sub_abs_le_abs_sub_of_le_abs {a b c : ℝ} (h : c ≤ |b|) : c - |a| ≤ |a - b| := by
  have := abs_sub_abs_le_abs_sub b a; rw [abs_sub_comm] at this; linarith

lemma one_le_abs_intCast_of_ne_zero {n : ℤ} (hn : n ≠ 0) : (1:ℝ) ≤ |(n:ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn

lemma norm_sub_latticePoint_lower_bounds {per l0 R s0 : ℝ} {N : ℕ} (hN : R ≤ N) (hR : 1 ≤ R) (hper : 10 * R ≤ per)
    (hl : l0 / 2 + 1 ≤ R) (hl' : 4 ≤ l0) (hs0 : 0 ≤ s0) (hs0' : s0 ≤ 1 / 1000) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2)
    (m : ℤ × ℤ) (L : ℂ) (hLre : L.re = (2 * m.1 + m.2) * per) (hLim : L.im = m.2 * (2 * π)) :
    (m ≠ 0 → 1 ≤ ‖ζ - L‖) ∧ (m ∉ pointsOnLineNegTwo N → R ≤ ‖ζ - L‖) ∧
      1 ≤ ‖ζ + ((2 * s0 + per - l0 / 2 : ℝ) : ℂ) - L‖ ∧ (m ∉ pointsOnLineNegTwoAddOne N → R ≤ ‖ζ + ((2 * s0 + per - l0 / 2 : ℝ) : ℂ) - L‖) := by
  have hre := le_trans (Complex.abs_re_le_norm ζ) hζ
  have him := le_trans (Complex.abs_im_le_norm ζ) hζ
  have hpi := Real.pi_gt_three
  obtain ⟨m1, m2⟩ := m
  simp only at hLre hLim
  set n : ℤ := 2 * m1 + m2 with hn
  have hnR : ((2 * m1 + m2 : ℤ) : ℝ) = 2 * (m1:ℝ) + m2 := by push_cast; ring
  have A1 : n ≠ 0 → R ≤ ‖ζ - L‖ := by
    intro h0
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, hLre]
    have h1 := one_le_abs_intCast_of_ne_zero h0
    rw [hn, hnR] at h1
    have : per ≤ |(2 * (m1:ℝ) + m2) * per| := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < per by linarith)]; nlinarith
    have := sub_abs_le_abs_sub_of_le_abs (a := ζ.re) this
    linarith
  have A2 : n = 0 → |(m1:ℝ)| * (4 * π) - 1 / 2 ≤ ‖ζ - L‖ := by
    intro h0
    have hm2 : (m2:ℝ) = -2 * m1 := by
      have : m2 = -2 * m1 := by omega
      rw [this]; push_cast; ring
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, hLim, hm2]
    have : |(m1:ℝ)| * (4 * π) = |(-2 * (m1:ℝ)) * (2 * π)| := by
      rw [show (-2 * (m1:ℝ)) * (2 * π) = -((m1:ℝ) * (4 * π)) by ring, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < 4 * π)]
    rw [this]
    have := sub_abs_le_abs_sub_of_le_abs (a := ζ.im) (le_refl |(-2 * (m1:ℝ)) * (2 * π)|)
    linarith
  set w := ζ + ((2 * s0 + per - l0 / 2 : ℝ) : ℂ) - L
  have B1 : n ≠ 1 → R ≤ ‖w‖ := by
    intro h0
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hwre : w.re = (ζ.re + 2 * s0 - l0 / 2) - ((n - 1 : ℤ) : ℝ) * per := by
      simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, hLre]; rw [hn]; push_cast; ring
    rw [hwre]
    have h1 := one_le_abs_intCast_of_ne_zero (show n - 1 ≠ 0 by omega)
    have : per ≤ |((n - 1 : ℤ) : ℝ) * per| := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < per by linarith)]; nlinarith
    have h2 := sub_abs_le_abs_sub_of_le_abs (a := ζ.re + 2 * s0 - l0 / 2) this
    have h3 : |ζ.re + 2 * s0 - l0 / 2| ≤ 1 / 2 + 2 * s0 + l0 / 2 := by
      rw [abs_le] at hre ⊢; constructor <;> linarith [hre.1, hre.2]
    linarith
  have B2 : n = 1 → 1 ≤ ‖w‖ ∧ |2 * (m1:ℝ) - 1| * (2 * π) - 1 / 2 ≤ ‖w‖ := by
    intro h0
    have hm2 : (m2:ℝ) = 1 - 2 * m1 := by
      have : m2 = 1 - 2 * m1 := by omega
      rw [this]; push_cast; ring
    constructor
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have hwre : w.re = ζ.re + 2 * s0 - l0 / 2 := by
        simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, hLre]
        rw [show (2 * (m1:ℝ) + m2) = 1 by rw [hm2]; ring]; ring
      rw [hwre, abs_le] at *
      rw [le_abs]; right; linarith [hre.1, hre.2]
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      have hwim : w.im = ζ.im - (1 - 2 * (m1:ℝ)) * (2 * π) := by
        simp only [w, Complex.sub_im, Complex.add_im, Complex.ofReal_im, hLim, hm2]; ring
      rw [hwim]
      have : |2 * (m1:ℝ) - 1| * (2 * π) = |(1 - 2 * (m1:ℝ)) * (2 * π)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_sub_comm]
      rw [this]
      have := sub_abs_le_abs_sub_of_le_abs (a := ζ.im) (le_refl |(1 - 2 * (m1:ℝ)) * (2 * π)|)
      linarith
  refine ⟨fun hm => ?_, fun hm => ?_, ?_, fun hm => ?_⟩
  · by_cases h0 : n = 0
    · have hm1 : m1 ≠ 0 := by
        intro e; apply hm; have : m2 = 0 := by omega
        rw [e, this]; rfl
      have := one_le_abs_intCast_of_ne_zero hm1
      have := A2 h0
      nlinarith
    · linarith [A1 h0]
  · by_cases h0 : n = 0
    · have hm1 : (N:ℝ) + 1 ≤ |(m1:ℝ)| := by
        by_contra hc
        apply hm
        have hle : |m1| ≤ N := by
          have : |(m1:ℝ)| < N + 1 := by linarith
          rw [← Int.cast_abs] at this
          have : |m1| < (N:ℤ) + 1 := by exact_mod_cast this
          omega
        refine Finset.mem_image.mpr ⟨-m1, ?_, ?_⟩
        · rw [abs_le] at hle; rw [Finset.mem_Icc]; constructor <;> omega
        · ext <;> simp <;> omega
      have := A2 h0
      nlinarith
    · exact A1 h0
  · by_cases h0 : n = 1
    · exact (B2 h0).1
    · linarith [B1 h0]
  · by_cases h0 : n = 1
    · have hm1 : 2 * (N:ℝ) + 1 ≤ |2 * (m1:ℝ) - 1| := by
        by_contra hc
        apply hm
        have hle : |m1| ≤ N := by
          have h1 : |2 * (m1:ℝ) - 1| < 2 * N + 1 := by linarith
          have h2 : |2 * m1 - 1| < 2 * (N:ℤ) + 1 := by
            have : ((|2 * m1 - 1| : ℤ) : ℝ) < 2 * N + 1 := by push_cast; exact h1
            exact_mod_cast this
          rw [abs_lt] at h2; rw [abs_le]; constructor <;> omega
        refine Finset.mem_image.mpr ⟨-m1, ?_, ?_⟩
        · rw [abs_le] at hle; rw [Finset.mem_Icc]; constructor <;> omega
        · ext <;> simp <;> omega
      have := (B2 h0).2
      nlinarith
    · exact B1 h0

end MonopoleEquations.CuspDensityBounds
