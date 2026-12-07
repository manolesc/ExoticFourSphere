import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineChangeOfVariables

lemma integral_comp_add_apply_eq_abs_det_inv_mul (M N : RealFourSpace →L[ℝ] RealFourSpace) (h1 : ∀ y, N (M y) = y) (h2 : ∀ x, M (N x) = x) (c : RealFourSpace)
    (g : RealFourSpace → ℝ) : ∫ y, g (c + M y) = |M.det|⁻¹ * ∫ x, g x := by
  let e : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse M N h1 h2
  have hdet : LinearMap.det (M : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := by
    intro h0
    have : LinearMap.det ((M : RealFourSpace →ₗ[ℝ] RealFourSpace).comp (N : RealFourSpace →ₗ[ℝ] RealFourSpace)) = 1 := by
      have hc : (M : RealFourSpace →ₗ[ℝ] RealFourSpace).comp (N : RealFourSpace →ₗ[ℝ] RealFourSpace) = LinearMap.id := by
        ext x; simp [h2]
      rw [hc, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at this
    exact zero_ne_one this
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure RealFourSpace) hdet
  have he : ((e : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = (M : RealFourSpace →ₗ[ℝ] RealFourSpace) := rfl
  have key : ∫ y, g (c + M y) = ∫ x, g (c + x) ∂(Measure.map (M : RealFourSpace →ₗ[ℝ] RealFourSpace) volume) := by
    have := MeasureTheory.integral_map_equiv e.toHomeomorph.toMeasurableEquiv
      (μ := (volume : Measure RealFourSpace)) (fun x => g (c + x))
    have hfun : (e : RealFourSpace → RealFourSpace) = (M : RealFourSpace → RealFourSpace) := rfl
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at this
    rw [hfun] at this
    simpa using this.symm
  rw [key, hmap, integral_smul_measure, integral_add_left_eq_self (fun x => g x) c]
  simp [abs_inv, ContinuousLinearMap.det]

lemma det_ne_zero_of_rightInverse (M N : RealFourSpace →L[ℝ] RealFourSpace) (h2 : ∀ x, M (N x) = x) : M.det ≠ 0 := by
  show LinearMap.det (M : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0
  intro h0
  have : LinearMap.det ((M : RealFourSpace →ₗ[ℝ] RealFourSpace).comp (N : RealFourSpace →ₗ[ℝ] RealFourSpace)) = 1 := by
    have hc : (M : RealFourSpace →ₗ[ℝ] RealFourSpace).comp (N : RealFourSpace →ₗ[ℝ] RealFourSpace) = LinearMap.id := by
      ext x; simp [h2]
    rw [hc, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, zero_mul] at this
  exact zero_ne_one this

lemma mul_div_two_mul_add_one_le_half (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

lemma integrable_mul_of_tsupport_subset_of_continuousOn (g h : RealFourSpace → ℝ) (O : Set RealFourSpace) (hO : IsOpen O) (hg : Continuous g)
    (hgs : HasCompactSupport g) (hsub : tsupport g ⊆ O) (hh : ContinuousOn h O) :
    Integrable (fun x => g x * h x) := by
  have hc : ContinuousOn (fun x => g x * h x) O := hg.continuousOn.mul hh
  have hcont : Continuous (fun x => g x * h x) := by
    apply continuous_of_tsupport
    intro x hx
    exact hc.continuousAt (hO.mem_nhds (hsub (tsupport_mul_subset_left hx)))
  exact hcont.integrable_of_hasCompactSupport hgs.mul_right

lemma tsupport_subset_closedBall_of_eq_zero (g : RealFourSpace → ℝ) (r : ℝ) (h : ∀ x, r < ‖x‖ → g x = 0) :
    tsupport g ⊆ closedBall 0 r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hx'
  simp only [mem_closedBall, dist_zero_right, not_le] at hx'
  exact hx (h x hx')

lemma hasCompactSupport_of_eq_zero_of_lt_norm (g : RealFourSpace → ℝ) (r : ℝ) (h : ∀ x, r < ‖x‖ → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) (fun x hx => h x (by
    simpa [mem_closedBall, dist_zero_right, not_le] using hx))

lemma tendsto_integral_mul_of_tendstoUniformly_test {ι : Type} {l : Filter ι} {u : ι → RealFourSpace → ℝ} {f : RealFourSpace → ℝ} {K : Finset RealFourSpace} {m : RealFourSpace → ℝ}
    (hpos : ∀ R, EventuallyContinuousNonnegOn l u (ball 0 R)) (hM : TendstoDensityAddAtoms l u f K m) (χ : RealFourSpace → ℝ) (hχc : Continuous χ)
    (χn : ι → RealFourSpace → ℝ) (r : ℝ) (hsupp : ∀ x, r < ‖x‖ → χ x = 0)
    (hsuppn : ∀ᶠ n in l, ∀ x, r < ‖x‖ → χn n x = 0)
    (hint : ∀ᶠ n in l, Integrable (fun x => χn n x * u n x))
    (hunif : ∀ ε > 0, ∀ᶠ n in l, ∀ x, |χn n x - χ x| ≤ ε) :
    Tendsto (fun n => ∫ x, χn n x * u n x) l (𝓝 ((∫ x, χ x * f x) + ∑ w ∈ K, m w * χ w)) := by
  set Φ : RealFourSpace → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖)) with hΦdef
  have hΦc : Continuous Φ := by rw [hΦdef]; fun_prop
  have hΦ0 : ∀ x, r + 1 < ‖x‖ → Φ x = 0 := fun x hx =>
    max_eq_left (by have := min_le_right 1 (r + 1 - ‖x‖); linarith)
  have hΦ1 : ∀ x, ‖x‖ ≤ r → Φ x = 1 := by
    intro x hx
    show max 0 (min 1 (r + 1 - ‖x‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hΦnn : ∀ x, 0 ≤ Φ x := fun x => le_max_left _ _
  have hχs : HasCompactSupport χ := hasCompactSupport_of_eq_zero_of_lt_norm χ r hsupp
  have hΦs := hasCompactSupport_of_eq_zero_of_lt_norm Φ (r + 1) hΦ0
  have hLχ := hM χ hχc hχs
  have hLΦ := hM Φ hΦc hΦs
  set LΦ := (∫ y, Φ y * f y) + ∑ w ∈ K, m w * Φ w
  have hB : ∀ᶠ n in l, ∫ y, Φ y * u n y < LΦ + 1 := hLΦ.eventually_lt_const (lt_add_one _)
  have hdiff : Tendsto (fun n => (∫ x, χn n x * u n x) - ∫ x, χ x * u n x) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hB0 : 0 < |LΦ| + 1 := by positivity
    have hε : 0 < η / (2 * (|LΦ| + 1)) := by positivity
    filter_upwards [hunif _ hε, hsuppn, hint, hB, hpos (r + 2)] with n hu hs hi hb hp
    obtain ⟨hpc, hpn⟩ := hp
    have hχi : Integrable (fun x => χ x * u n x) :=
      integrable_mul_of_tsupport_subset_of_continuousOn χ (u n) (ball 0 (r + 2)) isOpen_ball hχc hχs
        ((tsupport_subset_closedBall_of_eq_zero χ r hsupp).trans (closedBall_subset_ball (by linarith))) hpc
    have hΦi : Integrable (fun x => Φ x * u n x) :=
      integrable_mul_of_tsupport_subset_of_continuousOn Φ (u n) (ball 0 (r + 2)) isOpen_ball hΦc hΦs
        ((tsupport_subset_closedBall_of_eq_zero Φ (r + 1) hΦ0).trans (closedBall_subset_ball (by linarith))) hpc
    rw [dist_zero_right, ← integral_sub hi hχi]
    have hpt : ∀ x, ‖χn n x * u n x - χ x * u n x‖ ≤ η / (2 * (|LΦ| + 1)) * (Φ x * u n x) := by
      intro x
      by_cases hx : ‖x‖ ≤ r
      · have hux : 0 ≤ u n x := hpn x (by rw [mem_ball, dist_zero_right]; linarith)
        rw [hΦ1 x hx, one_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hux]
        exact mul_le_mul_of_nonneg_right (hu x) hux
      · rw [not_le] at hx
        rw [hs x hx, hsupp x hx]
        simp only [zero_mul, sub_self, norm_zero]
        apply mul_nonneg hε.le
        by_cases hx2 : ‖x‖ < r + 2
        · exact mul_nonneg (hΦnn x) (hpn x (by rw [mem_ball, dist_zero_right]; exact hx2))
        · rw [hΦ0 x (by linarith)]; simp
    have hhalf : η / (2 * (|LΦ| + 1)) * (|LΦ| + 1) = η / 2 := by field_simp
    calc ‖∫ x, (χn n x * u n x - χ x * u n x)‖ ≤ ∫ x, η / (2 * (|LΦ| + 1)) * (Φ x * u n x) :=
          norm_integral_le_of_norm_le (hΦi.const_mul _) (Eventually.of_forall hpt)
      _ = η / (2 * (|LΦ| + 1)) * ∫ x, Φ x * u n x := integral_const_mul _ _
      _ ≤ η / (2 * (|LΦ| + 1)) * (|LΦ| + 1) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          have := le_abs_self LΦ; linarith
      _ < η := by rw [hhalf]; linarith
  have := hdiff.add hLχ
  simp only [zero_add, sub_add_cancel] at this
  exact this

end AffineChangeOfVariables
end MonopoleEquations
