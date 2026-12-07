import MonopoleEquations.RadialAndCylinderGauges.PuncturedDiscLimitOfDerivBound
open scoped ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
namespace PuncturedDiscSmoothExtension
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma hasFDerivAt_update_zero_of_tendsto (g : ℂ → A) {δ : ℝ} (hδ : 0 < δ) (c : A) (Φ : ℂ →L[ℝ] A)
    (hd : ∀ y ∈ puncturedDisc δ, DifferentiableAt ℝ g y) (hc : Tendsto g (𝓝[≠] 0) (𝓝 c))
    (hΦ : Tendsto (fun y => fderiv ℝ g y) (𝓝[≠] 0) (𝓝 Φ)) :
    HasFDerivAt (Function.update g 0 c) Φ 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ y in 𝓝[≠] (0 : ℂ), dist (fderiv ℝ g y) Φ < ε / 3 :=
    (Metric.tendsto_nhds.1 hΦ) (ε / 3) (by positivity)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r' := min r δ
  have hr' : 0 < r' := lt_min hr hδ
  set k : ℂ → A := fun y => g y - Φ y
  have Hk : ∀ y ∈ puncturedDisc r', DifferentiableAt ℝ k y ∧ ‖fderiv ℝ k y‖ ≤ ε / 3 := by
    intro y hy
    have hyd : DifferentiableAt ℝ g y := hd y ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩
    have hfk : fderiv ℝ k y = fderiv ℝ g y - Φ := by
      exact (hyd.hasFDerivAt.sub Φ.hasFDerivAt).fderiv
    refine ⟨hyd.sub Φ.differentiableAt, ?_⟩
    rw [hfk, ← dist_eq_norm]
    exact (hrs ⟨ball_subset_ball (min_le_left _ _) hy.1, hy.2⟩).le
  have hkc : Tendsto k (𝓝[≠] 0) (𝓝 c) := by
    have h0 : Tendsto (fun y => Φ y) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have := Φ.continuous.tendsto 0
      rw [map_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa [k] using hc.sub h0
  filter_upwards [ball_mem_nhds (0 : ℂ) hr'] with h hh
  by_cases h0 : h = 0
  · subst h0; simp
  · have hhp : h ∈ puncturedDisc r' := ⟨hh, h0⟩
    simp only [zero_add, Function.update_of_ne h0, Function.update_self]
    have lim1 : Tendsto (fun b => ‖k h - k b‖) (𝓝[≠] 0) (𝓝 ‖k h - c‖) :=
      (tendsto_const_nhds.sub hkc).norm
    have lim2 : Tendsto (fun b : ℂ => 3 * (ε / 3) * (‖h‖ + ‖b‖)) (𝓝[≠] 0)
        (𝓝 (3 * (ε / 3) * (‖h‖ + 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
      exact tendsto_norm_zero.mono_left nhdsWithin_le_nhds
    have hle := le_of_tendsto_of_tendsto lim1 lim2
      (Filter.mem_of_superset (puncturedDisc_mem_nhdsWithin_zero hr') fun b hb =>
        norm_sub_le_three_mul_of_norm_fderiv_le k (by positivity) Hk hhp hb)
    have : g h - c - Φ h = k h - c := by simp only [k]; abel
    rw [this]
    calc ‖k h - c‖ ≤ 3 * (ε / 3) * (‖h‖ + 0) := hle
      _ = ε * ‖h‖ := by ring

lemma contDiffOn_of_hasFDerivAt_eq_smooth_linear {s : Set ℂ} (hs : IsOpen s) (F : ℂ → A) (L₁ L₂ : ℂ → A →L[ℝ] A)
    (B₁ B₂ : A →L[ℝ] ℂ →L[ℝ] A)
    (hL₁ : ContDiffOn ℝ ∞ L₁ s) (hL₂ : ContDiffOn ℝ ∞ L₂ s)
    (h : ∀ y ∈ s, HasFDerivAt F (B₁ (L₁ y (F y)) + B₂ (L₂ y (F y))) y) :
    ContDiffOn ℝ ∞ F s := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 (fun y hy => (h y hy).continuousAt.continuousWithinAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun y hy => (h y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have a1 := (contDiffOn_infty.1 hL₁ n).clm_apply ih
    have a2 := (contDiffOn_infty.1 hL₂ n).clm_apply ih
    have hR : ContDiffOn ℝ n (fun y => B₁ (L₁ y (F y)) + B₂ (L₂ y (F y))) s :=
      (contDiffOn_const.clm_apply a1).add (contDiffOn_const.clm_apply a2)
    exact hR.congr (fun y hy => (h y hy).fderiv)

end PuncturedDiscSmoothExtension
end MonopoleEquations
