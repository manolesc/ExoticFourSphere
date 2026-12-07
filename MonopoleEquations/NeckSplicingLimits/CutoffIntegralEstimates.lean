import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace MassConcentrationIdentity

theorem exists_eventually_norm_apply_bounds_of_tendsto {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (h0 : L₀.IsInvertible) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ n in l, ∀ h, c * ‖h‖ ≤ ‖L n h‖ ∧ ‖L n h‖ ≤ C * ‖h‖ := by
  obtain ⟨e, he⟩ := h0
  set K := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hlow : ∀ h, ‖h‖ ≤ K * ‖L₀ h‖ := by
    intro h
    have : h = (e.symm : RealFourSpace →L[ℝ] RealFourSpace) (L₀ h) := by rw [← he]; simp
    calc ‖h‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (L₀ h)‖ := by rw [← this]
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖L₀ h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖L₀ h‖ := by gcongr; linarith
  have hev : ∀ᶠ n in l, ‖L n - L₀‖ < 1 / (2 * K) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hL).eventually (eventually_lt_nhds (by positivity))
  refine ⟨1 / (2 * K), max (1 / (2 * K)) (‖L₀‖ + 1), by positivity, le_max_left _ _, ?_⟩
  filter_upwards [hev] with n hn h
  have h1 : ‖(L n - L₀) h‖ ≤ 1 / (2 * K) * ‖h‖ := by
    calc ‖(L n - L₀) h‖ ≤ ‖L n - L₀‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / (2 * K) * ‖h‖ := by gcongr
  have h2 : L n h = L₀ h + (L n - L₀) h := by simp
  have h3 := hlow h
  have hKK : 1 / (2 * K) * K = 1 / 2 := by field_simp
  constructor
  · rw [h2]
    have h6 : ‖L₀ h‖ ≤ ‖L₀ h + (L n - L₀) h‖ + ‖(L n - L₀) h‖ := by
      have := norm_sub_le (L₀ h + (L n - L₀) h) ((L n - L₀) h)
      simpa using this
    have h7 : 1 / (2 * K) * ‖h‖ ≤ 1 / (2 * K) * (K * ‖L₀ h‖) := by gcongr
    have h8 : 1 / (2 * K) * (K * ‖L₀ h‖) = 1 / 2 * ‖L₀ h‖ := by rw [← mul_assoc, hKK]
    nlinarith [norm_nonneg h]
  · rw [h2]
    have hle : 1 / (2 * K) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [norm_nonneg (e.symm : RealFourSpace →L[ℝ] RealFourSpace)]
    calc ‖L₀ h + (L n - L₀) h‖ ≤ ‖L₀ h‖ + ‖(L n - L₀) h‖ := norm_add_le _ _
      _ ≤ ‖L₀‖ * ‖h‖ + 1 / (2 * K) * ‖h‖ := add_le_add (L₀.le_opNorm h) h1
      _ ≤ max (1 / (2 * K)) (‖L₀‖ + 1) * ‖h‖ := by
        nlinarith [le_max_right (1 / (2 * K)) (‖L₀‖ + 1), norm_nonneg h]

theorem setIntegral_eq_setIntegral_preimage_affineRescale (u : RealFourSpace → ℝ) (z : RealFourSpace) (lam c : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (hlam : 0 < lam) (hc : 0 < c)
    (hL : ∀ h, c * ‖h‖ ≤ ‖L h‖) (S : Set RealFourSpace) (hS : MeasurableSet S) :
    ∫ x in S, u x = ∫ y in affineRescale z lam L ⁻¹' S, lam ^ 4 * |L.det| * u (affineRescale z lam L y) := by
  have hinj : Function.Injective L := by
    intro a b hab
    have h := hL (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at h
    have : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hsurjL : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : RealFourSpace →ₗ[ℝ] RealFourSpace))).1 hinj
  have hamap_inj : Function.Injective (affineRescale z lam L) := by
    intro a b hab
    simp only [affineRescale] at hab
    have := add_left_cancel hab
    exact hinj (smul_right_injective RealFourSpace hlam.ne' this)
  have hsurj : Function.Surjective (affineRescale z lam L) := by
    intro x
    obtain ⟨y, hy⟩ := hsurjL (lam⁻¹ • (x - z))
    refine ⟨y, ?_⟩
    simp only [affineRescale, hy, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]; abel
  have hder : ∀ y ∈ affineRescale z lam L ⁻¹' S,
      HasFDerivWithinAt (affineRescale z lam L) (lam • L) (affineRescale z lam L ⁻¹' S) y := by
    intro y _
    have h := ((lam • L).hasFDerivAt (x := y)).const_add z
    have heq : (fun y => z + (lam • L) y) = affineRescale z lam L := by funext y; simp [affineRescale]
    rw [heq] at h; exact h.hasFDerivWithinAt
  have hmeas : MeasurableSet (affineRescale z lam L ⁻¹' S) := by
    have : Continuous (affineRescale z lam L) := by unfold affineRescale; fun_prop
    exact this.measurable hS
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hder hamap_inj.injOn u
  rw [image_preimage_eq S hsurj] at h
  rw [h]
  congr 1; funext y
  have hdet : (lam • L).det = lam ^ 4 * L.det := by
    show LinearMap.det ((lam • L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = lam ^ 4 * LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace)
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  rw [hdet, smul_eq_mul, abs_mul, abs_pow, abs_of_pos hlam]

theorem integral_mul_le_setIntegral_and_setIntegral_le_integral_mul {v : RealFourSpace → ℝ} {Q : Set RealFourSpace} (hQc : IsCompact Q) (hQm : MeasurableSet Q)
    (hv : ContinuousOn v Q) (hv0 : ∀ y ∈ Q, 0 ≤ v y) {E : Set RealFourSpace} (hE : MeasurableSet E)
    (hEB : E ⊆ Q) {φ ψ : RealFourSpace → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) (hφE : ∀ y ∉ E, φ y = 0)
    (hψ0 : ∀ y, 0 ≤ ψ y) (hψE : ∀ y ∈ E, 1 ≤ ψ y) (hψB : ∀ y ∉ Q, ψ y = 0) :
    ∫ y, φ y * v y ≤ ∫ y in E, v y ∧ ∫ y in E, v y ≤ ∫ y, ψ y * v y := by
  have i1 : IntegrableOn (fun y => φ y * v y) Q := (hφ.continuousOn.mul hv).integrableOn_compact' hQc hQm
  have i2 : IntegrableOn (fun y => ψ y * v y) Q := (hψ.continuousOn.mul hv).integrableOn_compact' hQc hQm
  have i3 : IntegrableOn (E.indicator v) Q := (hv.integrableOn_compact' hQc hQm).indicator hE
  have e1 : ∫ y, φ y * v y = ∫ y in Q, φ y * v y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy; rw [hφE y (fun h => hy (hEB h)), zero_mul]
  have e2 : ∫ y, ψ y * v y = ∫ y in Q, ψ y * v y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy; rw [hψB y hy, zero_mul]
  have e3 : ∫ y in E, v y = ∫ y in Q, E.indicator v y := by
    rw [setIntegral_indicator hE, inter_eq_right.2 hEB]
  rw [e1, e2, e3]
  constructor
  · refine setIntegral_mono_on i1 i3 hQm fun y hy => ?_
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE]; nlinarith [hv0 y hy, hφ1 y]
    · rw [indicator_of_notMem hyE, hφE y hyE, zero_mul]
  · refine setIntegral_mono_on i3 i2 hQm fun y hy => ?_
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE]; nlinarith [hv0 y hy, hψE y hyE]
    · rw [indicator_of_notMem hyE]; exact mul_nonneg (hψ0 y) (hv0 y hy)

theorem exists_continuous_cutoff_closedBall_ball (p : RealFourSpace) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ φ : RealFourSpace → ℝ, Continuous φ ∧
    HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ (∀ y, φ y ≤ 1) ∧ (∀ y ∈ closedBall p a, φ y = 1) ∧
    (∀ y ∉ ball p b, φ y = 0) := by
  let f : ContDiffBump p := ⟨a, b, ha, hab⟩
  refine ⟨f, f.continuous, f.hasCompactSupport, fun y => f.nonneg, fun y => f.le_one,
    fun y hy => f.one_of_mem_closedBall hy, fun y hy => ?_⟩
  exact f.zero_of_le_dist (not_lt.1 (by simpa [mem_ball] using hy))

theorem exists_integral_abs_closedBall_le {f : RealFourSpace → ℝ} (hfi : Integrable f) (w : RealFourSpace) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → ∫ x in closedBall w s, |f x| ≤ η := by
  have hm : Tendsto (volume ∘ fun s : ℝ => closedBall w s) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ 4)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => ENNReal.ofReal (s ^ 4)) :=
        ENNReal.continuous_ofReal.comp (continuous_pow 4)
      have := hc.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ball_lt_top (μ := volume) (x := (0:RealFourSpace)) (r := 1)).ne)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp]
    rw [Measure.addHaar_closedBall volume w (le_of_lt hs), finrank_euclideanSpace_fin]
  have ht := hfi.abs.tendsto_setIntegral_nhds_zero hm
  have hev := ht.eventually (eventually_le_nhds hη)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u / 2, by simpa using hu, fun s hs hs2 => hsub ⟨hs, by simp at hu; linarith⟩⟩

theorem exists_integral_abs_sub_setIntegral_closedBall_le {f : RealFourSpace → ℝ} (hfi : Integrable f) (p : RealFourSpace) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ > 0, ∀ R ≥ R₀, (∫ x, |f x|) - ∫ x in closedBall p R, |f x| ≤ η := by
  have hU : (⋃ R : ℝ, closedBall p R) = univ := by
    ext x; simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]; exact ⟨dist x p, le_rfl⟩
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x => |f x|)
    (s := fun R : ℝ => closedBall p R) (fun R => measurableSet_closedBall)
    (fun a b hab => closedBall_subset_closedBall hab) (by rw [hU]; exact hfi.abs.integrableOn)
  rw [hU, setIntegral_univ] at ht
  have hev := ht.eventually (eventually_ge_nhds (sub_lt_self (∫ x, |f x|) hη))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  refine ⟨max R₀ 1, by positivity, fun R hR => ?_⟩
  have := hR₀ R (le_trans (le_max_left _ _) hR)
  linarith

theorem abs_integral_mul_le_of_support_subset_closedBall {f φ : RealFourSpace → ℝ} (hfi : Integrable f) (hφ0 : ∀ y, 0 ≤ φ y)
    (hφ1 : ∀ y, φ y ≤ 1) {w : RealFourSpace} {s : ℝ} (hs : ∀ y ∉ closedBall w s, φ y = 0) :
    |∫ y, φ y * f y| ≤ ∫ y in closedBall w s, |f y| := by
  rw [← integral_indicator measurableSet_closedBall]
  calc |∫ y, φ y * f y| = ‖∫ y, φ y * f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖φ y * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (closedBall w s).indicator (fun y => |f y|) y := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
          ((hfi.abs).indicator measurableSet_closedBall) (ae_of_all _ fun y => ?_)
        dsimp only
        by_cases hy : y ∈ closedBall w s
        · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hφ0 y)]
          nlinarith [hφ1 y, abs_nonneg (f y)]
        · rw [indicator_of_notMem hy, hs y hy]; simp

theorem abs_integral_sub_integral_mul_le_of_eq_one_on_closedBall {f φ : RealFourSpace → ℝ} (hfi : Integrable f) (hφ : Continuous φ) (hφ0 : ∀ y, 0 ≤ φ y)
    (hφ1 : ∀ y, φ y ≤ 1) {p : RealFourSpace} {R : ℝ} (h1 : ∀ y ∈ closedBall p R, φ y = 1) :
    |(∫ y, φ y * f y) - ∫ y, f y| ≤ (∫ y, |f y|) - ∫ y in closedBall p R, |f y| := by
  have hi : Integrable (fun y => φ y * f y) := by
    refine hfi.abs.mono' (hφ.aestronglyMeasurable.mul hfi.1) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ0 y)]
    nlinarith [hφ1 y, abs_nonneg (f y)]
  have hI : Integrable (fun y => |f y| - (closedBall p R).indicator (fun y => |f y|) y) :=
    hfi.abs.sub (hfi.abs.indicator measurableSet_closedBall)
  have e1 : (∫ y, φ y * f y) - ∫ y, f y = ∫ y, (φ y * f y - f y) := (integral_sub hi hfi).symm
  have e2 : (∫ y, |f y|) - ∫ y in closedBall p R, |f y| =
      ∫ y, (|f y| - (closedBall p R).indicator (fun y => |f y|) y) := by
    rw [integral_sub hfi.abs (hfi.abs.indicator measurableSet_closedBall),
      integral_indicator measurableSet_closedBall]
  rw [e1, e2]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun y => abs_nonneg _) hI (ae_of_all _ fun y => ?_))
  by_cases hy : y ∈ closedBall p R
  · simp only [indicator_of_mem hy, h1 y hy, one_mul, sub_self, abs_zero, le_refl]
  · simp only [indicator_of_notMem hy, sub_zero]
    rw [show φ y * f y - f y = -((1 - φ y) * f y) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith [hφ1 y] : (0:ℝ) ≤ 1 - φ y)]
    nlinarith [hφ0 y, abs_nonneg (f y)]

theorem exists_pos_lt_dist_of_ne (K : Finset RealFourSpace) (w : RealFourSpace) : ∃ s > 0, ∀ w' ∈ K, w' ≠ w → s < dist w' w := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a K _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    by_cases ha : a = w
    · refine ⟨s, hs, fun w' hw' hne => ?_⟩
      rcases Finset.mem_insert.1 hw' with h' | h'
      · exact absurd (h'.trans ha) hne
      · exact h w' h' hne
    · have hd : 0 < dist a w := dist_pos.2 ha
      refine ⟨min s (dist a w / 2), by positivity, fun w' hw' hne => ?_⟩
      rcases Finset.mem_insert.1 hw' with h' | h'
      · subst h'; exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (h w' h' hne)

end MassConcentrationIdentity
end MonopoleEquations
