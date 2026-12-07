import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped Real Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace DbarSupEstimate

lemma intervalIntegral_sq_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ x in a..b, φ x) ^ 2 ≤ (b - a) * ∫ x in a..b, φ x ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hL : 0 < b - a := sub_pos.2 h
  set S1 := ∫ x in a..b, φ x
  set S2 := ∫ x in a..b, φ x ^ 2
  set c := S1 / (b - a)
  have hcL : c * (b - a) = S1 := div_mul_cancel₀ _ hL.ne'
  have h0 : 0 ≤ ∫ x in a..b, (φ x - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hφ2 : Continuous fun x => φ x ^ 2 := hφ.pow 2
  have e : ∫ x in a..b, (φ x - c) ^ 2 = S2 - 2 * c * S1 + c ^ 2 * (b - a) := by
    have e1 : ∀ x, (φ x - c) ^ 2 = (φ x ^ 2 - (2 * c) * φ x) + c ^ 2 := fun x => by ring
    simp_rw [e1]
    rw [intervalIntegral.integral_add ((hφ2.intervalIntegrable _ _).sub
        ((hφ.intervalIntegrable _ _).const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hφ2.intervalIntegrable _ _)
        ((hφ.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h0
  have h1 := mul_nonneg hL.le h0
  have h2 : (b - a) * (S2 - 2 * c * S1 + c ^ 2 * (b - a)) = (b - a) * S2 - S1 ^ 2 := by
    rw [← hcL]; ring
  linarith

lemma intervalIntegral_pow_four_le_mul_integral_pow_four {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (∫ x in a..b, φ x) ^ 4 ≤ (b - a) ^ 3 * ∫ x in a..b, φ x ^ 4 := by
  have h1 := intervalIntegral_sq_le_mul_integral_sq hab hφ
  have h2 := intervalIntegral_sq_le_mul_integral_sq hab (φ := fun x => φ x ^ 2) (hφ.pow 2)
  have e4 : ∀ x, (φ x ^ 2) ^ 2 = φ x ^ 4 := fun x => by ring
  simp only [e4] at h2
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  calc (∫ x in a..b, φ x) ^ 4 = ((∫ x in a..b, φ x) ^ 2) ^ 2 := by ring
    _ ≤ ((b - a) * ∫ x in a..b, φ x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (b - a) ^ 2 * (∫ x in a..b, φ x ^ 2) ^ 2 := by ring
    _ ≤ (b - a) ^ 2 * ((b - a) * ∫ x in a..b, φ x ^ 4) := by gcongr
    _ = _ := by ring

lemma intervalIntegral_intervalIntegral_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ → ℝ → E} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma continuous_intervalIntegral_of_continuous_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, F x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b

def polarPoint (z : ℂ) (r θ : ℝ) : ℂ := z + Complex.polarCoord.symm (r, θ)

lemma polarPoint_apply (z : ℂ) (r θ : ℝ) : polarPoint z r θ = z + r * (Real.cos θ + Real.sin θ * Complex.I) := by
  simp [polarPoint]

lemma polarPoint_zero (z : ℂ) (θ : ℝ) : polarPoint z 0 θ = z := by simp [polarPoint]

lemma sub_norm_le_norm_polarPoint (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : r - ‖z‖ ≤ ‖polarPoint z r θ‖ := by
  have h1 := Complex.norm_polarCoord_symm (r, θ)
  have h2 := norm_sub_le (polarPoint z r θ) z
  have h3 : polarPoint z r θ - z = Complex.polarCoord.symm (r, θ) := by simp [polarPoint]
  rw [h3, h1, abs_of_nonneg hr] at h2
  linarith

@[fun_prop]
lemma continuous_polarPoint {X : Type*} [TopologicalSpace X] (z : ℂ) {r θ : X → ℝ} (hr : Continuous r)
    (hθ : Continuous θ) : Continuous fun x => polarPoint z (r x) (θ x) := by
  simp only [polarPoint_apply]; fun_prop

lemma integral_polar_pow_four_le_integral (h : ℂ → ℝ) (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {ρ : ℝ}
    (hs : ∀ x, ρ ≤ ‖x‖ → h x = 0) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0:ℝ)..R, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4 ≤ ∫ x, h x ^ 4 := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hpol : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, p.1 * h (polarPoint z p.1 p.2) ^ 4 = ∫ x, h x ^ 4 := by
    have h1 := Complex.integral_comp_polarCoord_symm (fun x => h (z + x) ^ 4)
    rw [integral_add_left_eq_self (fun x => h x ^ 4) z] at h1
    rw [← h1]; rfl
  have hG : Continuous (fun p : ℝ × ℝ => p.1 * h (polarPoint z p.1 p.2) ^ 4) := by fun_prop
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * h (polarPoint z p.1 p.2) ^ 4) (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    refine (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      : IntegrableOn _ (Icc 0 (ρ + ‖z‖) ×ˢ Icc (-π) π)).of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨hin, hn⟩
    simp only [mem_prod, mem_Ioi, mem_Ioo] at hin
    have hr : ρ + ‖z‖ < r := by
      by_contra hh
      exact hn ⟨⟨hin.1.le, not_lt.1 hh⟩, hin.2.1.le, hin.2.2.le⟩
    show r * h (polarPoint z r θ) ^ 4 = 0
    rw [hs _ (by linarith [sub_norm_le_norm_polarPoint z hin.1.le θ])]; ring
  have inner : ∀ r : ℝ, ∫ y in Ioo (-π) π, r * h (polarPoint z r y) ^ 4 = r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4 := by
    intro r
    rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo, integral_const_mul]
  have hI : IntegrableOn (fun r => r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4) (Ioi 0) := by
    have h2 : Integrable (fun p : ℝ × ℝ => p.1 * h (polarPoint z p.1 p.2) ^ 4)
        ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
    exact h2.integral_prod_left.congr (Eventually.of_forall fun r => inner r)
  rw [← hpol, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  calc ∫ r in (0:ℝ)..R, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4
      = ∫ r in Ioc 0 R, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4 := intervalIntegral.integral_of_le hR
    _ ≤ ∫ r in Ioi 0, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4 := by
        refine setIntegral_mono_set hI ?_ Ioc_subset_Ioi_self.eventuallyLE
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
        exact mul_nonneg (le_of_lt hr)
          (intervalIntegral.integral_nonneg hpi fun θ _ => pow_nonneg (h0 _) 4)
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        exact (inner r).symm

lemma pow_four_integral_polar_sq_le_integral_pow_four (h : ℂ → ℝ) (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {ρ : ℝ}
    (hs : ∀ x, ρ ≤ ‖x‖ → h x = 0) (z : ℂ) {U : ℝ} (hU : 0 ≤ U) :
    (∫ θ in (-π)..π, ∫ u in (0:ℝ)..U, 4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 ≤
      128 * (2 * π) ^ 3 * U ^ 4 * ∫ x, h x ^ 4 := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have cY : Continuous (fun θ => ∫ u in (0:ℝ)..U, 4 * u * h (polarPoint z (u ^ 2) θ)) :=
    continuous_intervalIntegral_of_continuous_uncurry (F := fun θ u => 4 * u * h (polarPoint z (u ^ 2) θ)) (by fun_prop) 0 U
  have cZ : Continuous (fun θ => ∫ u in (0:ℝ)..U, u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4) :=
    continuous_intervalIntegral_of_continuous_uncurry (F := fun θ u => u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4) (by fun_prop) 0 U
  have cΨ : Continuous (fun r => ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4) :=
    continuous_intervalIntegral_of_continuous_uncurry (F := fun r θ => h (polarPoint z r θ) ^ 4) (by fun_prop) (-π) π
  have hpt : ∀ θ, (∫ u in (0:ℝ)..U, 4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 ≤
      (256 * U ^ 4) * ∫ u in (0:ℝ)..U, u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4 := by
    intro θ
    have h1 := intervalIntegral_pow_four_le_mul_integral_pow_four hU (φ := fun u => 4 * u * h (polarPoint z (u ^ 2) θ)) (by fun_prop)
    have h2 : ∫ u in (0:ℝ)..U, (4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 ≤
        ∫ u in (0:ℝ)..U, (256 * U) * (u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4) := by
      apply intervalIntegral.integral_mono_on hU
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      intro u hu
      have hh := h0 (polarPoint z (u ^ 2) θ)
      have : u ^ 4 ≤ U * u ^ 3 := by have := pow_nonneg hu.1 3; nlinarith [hu.2]
      calc (4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 = 256 * u ^ 4 * h (polarPoint z (u ^ 2) θ) ^ 4 := by ring
        _ ≤ 256 * (U * u ^ 3) * h (polarPoint z (u ^ 2) θ) ^ 4 := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul] at h2
    simp only [sub_zero] at h1
    calc _ ≤ U ^ 3 * ∫ u in (0:ℝ)..U, (4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 := h1
      _ ≤ U ^ 3 * ((256 * U) * ∫ u in (0:ℝ)..U, u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4) := by gcongr
      _ = _ := by ring
  have hswap : ∫ θ in (-π)..π, ∫ u in (0:ℝ)..U, u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4 =
      ∫ u in (0:ℝ)..U, u ^ 3 * ∫ θ in (-π)..π, h (polarPoint z (u ^ 2) θ) ^ 4 := by
    rw [intervalIntegral_intervalIntegral_comm hpi hU (F := fun θ u => u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4) (by fun_prop)]
    congr 1; ext u; rw [intervalIntegral.integral_const_mul]
  have hsub : ∫ u in (0:ℝ)..U, u ^ 3 * ∫ θ in (-π)..π, h (polarPoint z (u ^ 2) θ) ^ 4 =
      (1/2) * ∫ r in (0:ℝ)..U ^ 2, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4 := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := U) (f := fun u => u ^ 2)
      (f' := fun u => 2 * u) (g := fun r => r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4)
      (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop) (continuous_id.mul cΨ)
    simp only [Function.comp_apply] at this
    rw [show (0:ℝ) ^ 2 = 0 by norm_num] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    congr 1; ext u; ring
  have hP := integral_polar_pow_four_le_integral h hc h0 hs z (sq_nonneg U)
  have e1 := intervalIntegral_pow_four_le_mul_integral_pow_four hpi cY
  rw [show π - -π = 2 * π by ring] at e1
  calc _ ≤ (2 * π) ^ 3 * ∫ θ in (-π)..π, (∫ u in (0:ℝ)..U, 4 * u * h (polarPoint z (u ^ 2) θ)) ^ 4 := e1
    _ ≤ (2 * π) ^ 3 * ∫ θ in (-π)..π, (256 * U ^ 4) * ∫ u in (0:ℝ)..U, u ^ 3 * h (polarPoint z (u ^ 2) θ) ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact intervalIntegral.integral_mono_on hpi ((cY.pow 4).intervalIntegrable _ _)
          ((continuous_const.mul cZ).intervalIntegrable _ _) (fun θ _ => hpt θ)
    _ = (2 * π) ^ 3 * (256 * U ^ 4) * ((1/2) * ∫ r in (0:ℝ)..U ^ 2, r * ∫ θ in (-π)..π, h (polarPoint z r θ) ^ 4) := by
        rw [intervalIntegral.integral_const_mul, hswap, hsub]; ring
    _ ≤ (2 * π) ^ 3 * (256 * U ^ 4) * ((1/2) * ∫ x, h x ^ 4) := by gcongr
    _ = _ := by ring

end DbarSupEstimate
end MonopoleEquations
