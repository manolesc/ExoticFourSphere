import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.QuasiCharts.ShearMapCharts
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient FourManifoldQuotient.TorusAngleCoordinates
noncomputable section
namespace MonopoleEquations
namespace TorusFillingCharts
open TubeModelGeometry

theorem det_gluingMatrix {k : ℤ} (hk : k = 1 ∨ k = -1) : (gluingMatrix k).det = 1 := by
  rcases hk with rfl | rfl <;> simp [gluingMatrix, Matrix.det_fin_two_of]

theorem norm_exp_intCast_mul_ofReal_mul_I (k : ℤ) (t : ℝ) : ‖Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  have : (k : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_fillingChartMap_snd (k : ℤ) (y : RealFourSpace) : ‖(fillingChartMap k y).2‖ = ‖evenCoordsToComplex y‖ / (4 * invTubeRadius ^ 2) := by
  have h : (0 : ℝ) < 4 * invTubeRadius ^ 2 := by have := invTubeRadius_pos; positivity
  simp only [fillingChartMap, norm_div, norm_mul, norm_exp_intCast_mul_ofReal_mul_I, mul_one]
  rw [Complex.norm_real, Real.norm_of_nonneg h.le]

theorem cubeRootOfUnity_zpow (a : ℤ) : cubeRootOfUnity ^ a = Complex.exp (((a * (2 * π / 3) : ℝ) : ℂ) * Complex.I) := by
  rw [cubeRootOfUnity, ← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem evenCoordsToComplex_fillingDeckTransformation (k a b : ℤ) (y : RealFourSpace) : evenCoordsToComplex (fillingDeckTransformation k a b y) = cubeRootOfUnity ^ a * evenCoordsToComplex y := by
  apply Complex.ext <;> simp [evenCoordsToComplex, fillingDeckTransformation]

@[simp] theorem fillingDeckTransformation_apply_one (k a b : ℤ) (y : RealFourSpace) : fillingDeckTransformation k a b y 1 = y 1 - a * (2 * π * k / 3) := by simp [fillingDeckTransformation]
@[simp] theorem fillingDeckTransformation_apply_three (k a b : ℤ) (y : RealFourSpace) : fillingDeckTransformation k a b y 3 = y 3 + b * (2 * π) := by simp [fillingDeckTransformation]

theorem fillingChartMap_eq_iff_exists_fillingDeckTransformation {k : ℤ} (hk : k = 1 ∨ k = -1) (y y' : RealFourSpace) :
    fillingChartMap k y = fillingChartMap k y' ↔ ∃ a b : ℤ, y' = fillingDeckTransformation k a b y := by
  have hkR : (k : ℝ) * k = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hkC : (k : ℂ) * k = 1 := by exact_mod_cast hkR
  have hC : (((4 * invTubeRadius ^ 2 : ℝ)) : ℂ) ≠ 0 := by have := invTubeRadius_pos; exact_mod_cast (by positivity : (4 * invTubeRadius ^ 2 : ℝ) ≠ 0)
  constructor
  · intro h
    simp only [fillingChartMap, Prod.mk.injEq] at h
    obtain ⟨⟨h3, h1⟩, h2⟩ := h
    obtain ⟨m3, hm3⟩ := Circle.exp_eq_exp.1 h3
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    rw [div_left_inj' hC] at h2
    refine ⟨k * n, -m3, ?_⟩
    apply ext_of_evenCoordsToComplex_eq
    · rw [evenCoordsToComplex_fillingDeckTransformation, cubeRootOfUnity_zpow]
      apply mul_right_cancel₀ (Complex.exp_ne_zero ((k : ℂ) * (y' 1 : ℂ) * Complex.I))
      have key : Complex.exp ((((k * n : ℤ) : ℝ) * (2 * π / 3) : ℝ) * Complex.I) *
          Complex.exp ((k : ℂ) * (y' 1 : ℂ) * Complex.I) = Complex.exp ((k : ℂ) * (y 1 : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hr : (k : ℝ) * y 1 = ((k * n : ℤ) : ℝ) * (2 * π / 3) + k * y' 1 := by
          push_cast; linear_combination (k / 3 : ℝ) * hn
        have := congrArg (fun t : ℝ => (t : ℂ) * Complex.I) hr
        push_cast at this ⊢
        linear_combination -this
      rw [← h2, ← key]; ring
    · rw [fillingDeckTransformation_apply_one]; push_cast
      linear_combination (-1 / 3 : ℝ) * hn + (n * (2 * π) / 3) * hkR
    · rw [fillingDeckTransformation_apply_three]; push_cast; linarith
  · rintro ⟨a, b, rfl⟩
    simp only [fillingChartMap, evenCoordsToComplex_fillingDeckTransformation, fillingDeckTransformation_apply_one, fillingDeckTransformation_apply_three, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    · exact Circle.exp_eq_exp.2 ⟨a * k, by push_cast; ring⟩
    · congr 1
      have key : Complex.exp ((((a : ℝ) * (2 * π / 3) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * ((y 1 - a * (2 * π * k / 3) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((k : ℂ) * (y 1 : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        linear_combination (-((a : ℂ) * (2 * π / 3)) * Complex.I) * hkC
      rw [cubeRootOfUnity_zpow, ← key]; ring

end TorusFillingCharts
end MonopoleEquations
