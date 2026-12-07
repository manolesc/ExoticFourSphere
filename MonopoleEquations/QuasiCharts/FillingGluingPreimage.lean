import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.QuasiCharts.FillingDeckTransformation
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient FourManifoldQuotient.TorusAngleCoordinates
noncomputable section
namespace MonopoleEquations
namespace TorusFillingCharts
open TubeModelGeometry

theorem phase_ofReal_mul_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    phase ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = Circle.exp θ := by
  set z := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hzdef
  have hz : ‖z‖ = r := by
    rw [hzdef, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Circle.ext
  rw [phase, Circle.coe_exp, Circle.coe_exp]
  exact mul_left_cancel₀ hr' (h.trans hzdef)

theorem exists_mem_adaptedDomain_fillingGluingMap_eq {k : ℤ} (hk : k = 1 ∨ k = -1) (y : RealFourSpace) (hy : evenCoordsToComplex y ≠ 0) :
    ∃ x ∈ adaptedDomain, fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x ∧ 4 * ‖evenCoordsToComplex x‖ ^ 2 = ‖evenCoordsToComplex y‖ := by
  have hkR : (k : ℝ) * k = 1 := by rcases hk with rfl | rfl <;> norm_num
  set U := evenCoordsToComplex y with hU
  set ρ := ‖U‖ with hρdef
  set φ := Complex.arg U with hφ
  have hρ : 0 < ρ := norm_pos_iff.2 hy
  set s := √ρ with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hρ
  have hss : s ^ 2 = ρ := Real.sq_sqrt hρ.le
  set ζ : ℂ := ((s / 2 : ℝ) : ℂ) * Complex.exp (((3 / 2 * φ : ℝ) : ℂ) * Complex.I) with hζ
  set x : RealFourSpace := WithLp.toLp 2 ![ζ.re, y 1 + k * φ, ζ.im, y 3] with hx
  have hpx : evenCoordsToComplex x = ζ := by apply Complex.ext <;> simp [evenCoordsToComplex, x]
  have hζn : ‖ζ‖ = s / 2 := by
    rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hC : (0 : ℝ) < 4 * invTubeRadius ^ 2 := by have := invTubeRadius_pos; positivity
  have hv : (fillingChartMap k y).2 = (((ρ / (4 * invTubeRadius ^ 2)) : ℝ) : ℂ) *
      Complex.exp (((φ + k * y 1 : ℝ) : ℂ) * Complex.I) := by
    have e1 : Complex.exp (((φ + k * y 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * (y 1 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 := Complex.norm_mul_exp_arg_mul_I U
    rw [e1]
    simp only [fillingChartMap]
    rw [← hU]
    conv_lhs => rw [← e2]
    push_cast
    ring
  have hph : phase (fillingChartMap k y).2 = Circle.exp (φ + k * y 1) := by
    rw [hv]; exact phase_ofReal_mul_exp (by positivity) _
  have hnv : ‖(fillingChartMap k y).2‖ = ρ / (4 * invTubeRadius ^ 2) := norm_fillingChartMap_snd k y
  have a00 : gluingMatrix k 0 0 = 0 := by simp [gluingMatrix]
  have a01 : gluingMatrix k 0 1 = k := by simp [gluingMatrix]
  have a10 : gluingMatrix k 1 0 = -k := by simp [gluingMatrix]
  have a11 : gluingMatrix k 1 1 = 3 := by simp [gluingMatrix]
  refine ⟨x, ?_, ?_, ?_⟩
  · show evenCoordsToComplex x ≠ 0
    rw [hpx, ← norm_ne_zero_iff, hζn]; positivity
  · simp only [fillingGluingMap, hph, hnv, a00, a01, a10, a11, branchedCoverMap, adaptedChartMap]
    simp only [fillingChartMap]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · dsimp only; simp [x]
    · dsimp only
      rw [zpow_zero, one_mul, ← Circle.exp_zsmul]
      have : x 1 = y 1 + k * φ := by simp [x]
      rw [this, zsmul_eq_mul]; congr 1
      linear_combination (y 1) * hkR
    · dsimp only
      rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, hpx]
      have e3 : ((-k) • (3 * y 1) + (3 : ℤ) • (φ + k * y 1) : ℝ) = 3 * φ := by
        simp only [zsmul_eq_mul]; push_cast; ring
      rw [e3, Circle.coe_exp, hζ]
      have hr0 : (invTubeRadius : ℂ) ≠ 0 := by exact_mod_cast invTubeRadius_pos.ne'
      have e4 : Complex.exp (((3 / 2 * φ : ℝ) : ℂ) * Complex.I) ^ 2 =
          Complex.exp (((3 * φ : ℝ) : ℂ) * Complex.I) := by
        rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
      have hs2 : (ρ : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hss.symm
      rw [div_pow, mul_pow, e4]
      push_cast
      rw [hs2]
      field_simp
      ring
  · rw [hpx, hζn]
    calc 4 * (s / 2) ^ 2 = s ^ 2 := by ring
      _ = ρ := hss

end TorusFillingCharts
end MonopoleEquations
