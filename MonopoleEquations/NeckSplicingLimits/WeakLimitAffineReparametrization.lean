import MonopoleEquations.NeckSplicingLimits.AffineChangeOfVariables
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineChangeOfVariables

lemma ring_inverse_apply_apply (A : RealFourSpace →L[ℝ] RealFourSpace) (hA : IsUnit A) (y : RealFourSpace) : Ring.inverse A (A y) = y := by
  rw [← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel A hA, ContinuousLinearMap.one_apply]

lemma apply_ring_inverse_apply (A : RealFourSpace →L[ℝ] RealFourSpace) (hA : IsUnit A) (x : RealFourSpace) : A (Ring.inverse A x) = x := by
  rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel A hA, ContinuousLinearMap.one_apply]

end AffineChangeOfVariables

open AffineChangeOfVariables in
theorem weakLimitAffineReparametrization_holds : WeakLimitAffineReparametrization := by
  intro ι l u a f K K' m c c₀ M M₀ hpos hfc hM hc hMt hinv ha hau hK' φ hφc hφs
  set D₀ := |M₀.det| with hD₀def
  show Tendsto (fun n => ∫ y, φ y * (a n y * u n (c n + M n y))) l
    (𝓝 ((∫ y, φ y * (D₀ * f (c₀ + M₀ y))) + ∑ w ∈ K', m (c₀ + M₀ w) * φ w))
  obtain ⟨e₀, he₀⟩ := hinv
  let U₀ : (RealFourSpace →L[ℝ] RealFourSpace)ˣ := (ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace).symm e₀
  have hU₀ : (U₀ : RealFourSpace →L[ℝ] RealFourSpace) = M₀ := by rw [← he₀]; rfl
  set N : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => Ring.inverse (M n) with hNdef
  set N₀ := Ring.inverse M₀ with hN₀def
  have hN : Tendsto N l (𝓝 N₀) := by
    have := NormedRing.inverse_continuousAt U₀
    rw [hU₀] at this
    exact this.tendsto.comp hMt
  have hunit0 : IsUnit M₀ := hU₀ ▸ U₀.isUnit
  have hunit : ∀ᶠ n in l, IsUnit (M n) := hMt.eventually_mem (Units.isOpen.mem_nhds hunit0)
  have hD₀ : 0 < D₀ := abs_pos.mpr (det_ne_zero_of_rightInverse M₀ N₀ (apply_ring_inverse_apply M₀ hunit0))
  have hdetn : Tendsto (fun n => |(M n).det|⁻¹) l (𝓝 D₀⁻¹) :=
    (((ContinuousLinearMap.continuous_det.tendsto M₀).comp hMt).abs).inv₀ hD₀.ne'
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφs
  obtain ⟨Rφ, hRφpos, hRφ⟩ := hφs.isCompact.isBounded.subset_ball_lt 0 0
  have hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ < Rφ := fun y hy => by
    have := hRφ (subset_tsupport _ hy); simpa using this
  set r := ‖c₀‖ + 1 + (‖M₀‖ + 1) * Rφ with hr
  have hr0 : 0 < r := by positivity
  have hcn : ∀ᶠ n in l, ‖c n‖ < ‖c₀‖ + 1 := hc.norm.eventually_lt_const (lt_add_one _)
  have hMn : ∀ᶠ n in l, ‖M n‖ < ‖M₀‖ + 1 := hMt.norm.eventually_lt_const (lt_add_one _)
  have hbound : ∀ (c' : RealFourSpace) (M' : RealFourSpace →L[ℝ] RealFourSpace) y, ‖c'‖ ≤ ‖c₀‖ + 1 → ‖M'‖ ≤ ‖M₀‖ + 1 →
      ‖y‖ < Rφ → ‖c' + M' y‖ ≤ r := by
    intro c' M' y h1 h2 h3
    calc ‖c' + M' y‖ ≤ ‖c'‖ + ‖M'‖ * ‖y‖ := (norm_add_le _ _).trans (by gcongr; exact M'.le_opNorm y)
      _ ≤ ‖c₀‖ + 1 + (‖M₀‖ + 1) * Rφ := add_le_add h1 (mul_le_mul h2 h3.le (norm_nonneg _) (by positivity))
  set σ : ι → RealFourSpace → RealFourSpace := fun n x => N n (x - c n) with hσ
  set σ₀ : RealFourSpace → RealFourSpace := fun x => N₀ (x - c₀) with hσ₀
  set χn : ι → RealFourSpace → ℝ := fun n x => φ (σ n x) * a n (σ n x) with hχn
  set χ : RealFourSpace → ℝ := fun x => D₀ * φ (σ₀ x) with hχ
  have hsupp : ∀ x, r < ‖x‖ → χ x = 0 := by
    intro x hx
    by_contra h
    have hne : φ (σ₀ x) ≠ 0 := fun h' => h (by simp [χ, h'])
    have := hbound c₀ M₀ (σ₀ x) (by linarith) (by linarith) (hφ0 _ hne)
    rw [show c₀ + M₀ (σ₀ x) = x by show c₀ + M₀ (N₀ (x - c₀)) = x; rw [apply_ring_inverse_apply _ hunit0]; abel] at this
    linarith
  have hg0 : ∀ᶠ n in l, ∀ x, r < ‖x‖ → φ (σ n x) = 0 := by
    filter_upwards [hunit, hcn, hMn] with n hu h1 h2 x hx
    by_contra hne
    have := hbound (c n) (M n) (σ n x) h1.le h2.le (hφ0 _ hne)
    rw [show c n + M n (σ n x) = x by show c n + M n (N n (x - c n)) = x; rw [apply_ring_inverse_apply _ hu]; abel] at this
    linarith
  have hsuppn : ∀ᶠ n in l, ∀ x, r < ‖x‖ → χn n x = 0 := by
    filter_upwards [hg0] with n hn x hx
    simp [χn, hn x hx]
  have hint : ∀ᶠ n in l, Integrable (fun x => χn n x * u n x) := by
    filter_upwards [hg0, ha Rφ, hpos (r + 1)] with n hn han hp
    have hσc : Continuous (σ n) := by
      show Continuous fun x => N n (x - c n)
      exact (N n).continuous.comp (continuous_id.sub continuous_const)
    have key := integrable_mul_of_tsupport_subset_of_continuousOn (fun x => φ (σ n x)) (fun x => a n (σ n x) * u n x)
      (σ n ⁻¹' ball 0 Rφ ∩ ball 0 (r + 1)) ((isOpen_ball.preimage hσc).inter isOpen_ball)
      (hφc.comp hσc) (hasCompactSupport_of_eq_zero_of_lt_norm _ r hn) (by
        intro x hx
        refine ⟨?_, closedBall_subset_ball (by linarith) (tsupport_subset_closedBall_of_eq_zero _ r hn hx)⟩
        have hts : tsupport (fun x => φ (σ n x)) ⊆ σ n ⁻¹' tsupport φ :=
          closure_minimal (fun y hy => subset_tsupport φ hy) ((isClosed_tsupport φ).preimage hσc)
        exact hRφ (hts hx))
      ((han.comp hσc.continuousOn (fun x hx => hx.1)).mul (hp.1.mono (fun x hx => hx.2)))
    have hfe : (fun x => χn n x * u n x) = fun x => φ (σ n x) * (a n (σ n x) * u n x) := by
      funext x; simp only [χn]; ring
    rw [hfe]; exact key
  have hunif : ∀ ε > 0, ∀ᶠ n in l, ∀ x, |χn n x - χ x| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.mp
      (hφs.uniformContinuous_of_continuous hφc) (ε / (2 * (D₀ + 1))) (by positivity)
    have hε1 : 0 < ε / (2 * (|Cφ| + 1)) := by positivity
    have hA := Metric.tendstoUniformlyOn_iff.mp (hau Rφ) _ hε1
    have hB : 0 < r + ‖c₀‖ + 1 := by positivity
    have hNn : ∀ᶠ n in l, ‖N n - N₀‖ < δ / (4 * (r + ‖c₀‖ + 1)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hN).eventually_lt_const (by positivity)
    have hcc : ∀ᶠ n in l, ‖c n - c₀‖ < δ / (4 * (‖N₀‖ + 1)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually_lt_const (by positivity)
    filter_upwards [hA, hNn, hcc, hsuppn, hcn] with n hAn hNn' hcc' hsn hcn'
    intro x
    by_cases hx : r < ‖x‖
    · rw [hsn x hx, hsupp x hx, sub_zero, abs_zero]; exact hε.le
    rw [not_lt] at hx
    have e1 : |φ (σ n x)| * |a n (σ n x) - D₀| ≤ |Cφ| * (ε / (2 * (|Cφ| + 1))) := by
      by_cases h0 : φ (σ n x) = 0
      · rw [h0, abs_zero, zero_mul]; positivity
      · have hm : σ n x ∈ ball 0 Rφ := by rw [mem_ball, dist_zero_right]; exact hφ0 _ h0
        have := hAn _ hm
        rw [Real.dist_eq, abs_sub_comm] at this
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hCφ _).trans (le_abs_self _)) this.le
          (abs_nonneg _) (abs_nonneg _)
    have e2 : |φ (σ n x) - φ (σ₀ x)| ≤ ε / (2 * (D₀ + 1)) := by
      have hd : dist (σ n x) (σ₀ x) < δ := by
        rw [dist_eq_norm]
        have hsplit : σ n x - σ₀ x = (N n - N₀) (x - c n) + N₀ (c₀ - c n) := by
          simp only [σ, σ₀, ContinuousLinearMap.sub_apply, map_sub]; abel
        rw [hsplit]
        have hxc : ‖x - c n‖ ≤ r + ‖c₀‖ + 1 := by
          have := norm_sub_le x (c n); linarith
        calc ‖(N n - N₀) (x - c n) + N₀ (c₀ - c n)‖
            ≤ ‖N n - N₀‖ * ‖x - c n‖ + ‖N₀‖ * ‖c₀ - c n‖ :=
              (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
                (ContinuousLinearMap.le_opNorm _ _))
          _ ≤ δ / (4 * (r + ‖c₀‖ + 1)) * (r + ‖c₀‖ + 1) +
              (‖N₀‖ + 1) * (δ / (4 * (‖N₀‖ + 1))) := by
              apply add_le_add
              · exact mul_le_mul hNn'.le hxc (norm_nonneg _) (by positivity)
              · rw [norm_sub_rev]
                exact mul_le_mul (by linarith) hcc'.le (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp; ring
          _ < δ := by linarith
      have := hδφ hd
      rw [Real.dist_eq] at this; exact this.le
    calc |χn n x - χ x|
        = |φ (σ n x) * (a n (σ n x) - D₀) + D₀ * (φ (σ n x) - φ (σ₀ x))| := by
          simp only [χn, χ]; congr 1; ring
      _ ≤ |φ (σ n x)| * |a n (σ n x) - D₀| + D₀ * |φ (σ n x) - φ (σ₀ x)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul, abs_of_pos hD₀]
      _ ≤ |Cφ| * (ε / (2 * (|Cφ| + 1))) + D₀ * (ε / (2 * (D₀ + 1))) :=
          add_le_add e1 (mul_le_mul_of_nonneg_left e2 hD₀.le)
      _ ≤ ε / 2 + ε / 2 := add_le_add (mul_div_two_mul_add_one_le_half _ _ (abs_nonneg _) hε) (mul_div_two_mul_add_one_le_half _ _ hD₀.le hε)
      _ = ε := by ring
  have hχc : Continuous χ := by
    show Continuous fun x => D₀ * φ (N₀ (x - c₀))
    exact continuous_const.mul (hφc.comp (N₀.continuous.comp (continuous_id.sub continuous_const)))
  have hlim := tendsto_integral_mul_of_tendstoUniformly_test hpos hM χ hχc χn r hsupp hsuppn hint hunif
  have hmain := hdetn.mul hlim
  have heq : ∀ᶠ n in l, |(M n).det|⁻¹ * (∫ x, χn n x * u n x) =
      ∫ y, φ y * (a n y * u n (c n + M n y)) := by
    filter_upwards [hunit] with n hu
    rw [← AffineChangeOfVariables.integral_comp_add_apply_eq_abs_det_inv_mul (M n) (N n) (ring_inverse_apply_apply _ hu) (apply_ring_inverse_apply _ hu) (c n) (fun x => χn n x * u n x)]
    congr 1; funext y
    have hy : σ n (c n + M n y) = y := by
      show N n (c n + M n y - c n) = y
      rw [add_sub_cancel_left, ring_inverse_apply_apply _ hu]
    simp only [χn, hy]; ring
  have hval : D₀⁻¹ * ((∫ x, χ x * f x) + ∑ w ∈ K, m w * χ w) =
      (∫ y, φ y * (D₀ * f (c₀ + M₀ y))) + ∑ w ∈ K', m (c₀ + M₀ w) * φ w := by
    have hy : ∀ y, σ₀ (c₀ + M₀ y) = y := fun y => by
      show N₀ (c₀ + M₀ y - c₀) = y
      rw [add_sub_cancel_left, ring_inverse_apply_apply _ hunit0]
    have hx : ∀ x, c₀ + M₀ (σ₀ x) = x := fun x => by
      show c₀ + M₀ (N₀ (x - c₀)) = x
      rw [apply_ring_inverse_apply _ hunit0]; abel
    have hI : ∫ y, φ y * (D₀ * f (c₀ + M₀ y)) = D₀⁻¹ * ∫ x, χ x * f x := by
      rw [← AffineChangeOfVariables.integral_comp_add_apply_eq_abs_det_inv_mul M₀ N₀ (ring_inverse_apply_apply _ hunit0) (apply_ring_inverse_apply _ hunit0) c₀ (fun x => χ x * f x)]
      congr 1; funext y; simp only [χ, hy]; ring
    have hS : ∑ w ∈ K', m (c₀ + M₀ w) * φ w = ∑ w ∈ K, m w * φ (σ₀ w) := by
      apply Finset.sum_nbij' (fun w => c₀ + M₀ w) σ₀
      · intro w hw; exact (hK' w).mp hw
      · intro w hw; exact (hK' (σ₀ w)).mpr (by rw [hx]; exact hw)
      · intro w _; exact hy w
      · intro w _; exact hx w
      · intro w _; rw [hy]
    rw [hI, hS, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    simp only [χ]
    field_simp
  rw [← hval]
  exact hmain.congr' heq

instance instFactWeakLimitAffineReparametrization : Fact WeakLimitAffineReparametrization := ⟨weakLimitAffineReparametrization_holds⟩

end MonopoleEquations
