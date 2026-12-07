import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace BoundedDerivCutoff

theorem hasBoundedDerivs_mono {K K' : ℝ} {g : ℂ → ℝ} (h : HasBoundedDerivs K g) (hK : K ≤ K') : HasBoundedDerivs K' g :=
  ⟨h.1, fun z j h1 h2 => (h.2 z j h1 h2).trans hK⟩

theorem exists_norm_iteratedFDeriv_succ_le {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport (fderiv ℝ g)) (n : ℕ) :
    ∃ K, ∀ z, ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ K := by
  have hd : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (by exact_mod_cast le_top)
  have hcont : Continuous (iteratedFDeriv ℝ n (fderiv ℝ g)) := hd.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hc.iteratedFDeriv n)
  exact ⟨C, fun z => by rw [← norm_iteratedFDeriv_fderiv]; exact hC z⟩

theorem hasCompactSupport_fderiv_of_const_outside_ball {g : ℂ → ℝ} {R c : ℝ} (h : ∀ z, R < ‖z‖ → g z = c) :
    HasCompactSupport (fderiv ℝ g) := by
  have hsub : Function.support (fderiv ℝ g) ⊆ closedBall 0 R := by
    intro z hz
    by_contra hn
    have hz' : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hn
    have he : g =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [(continuous_norm.tendsto z).eventually (lt_mem_nhds hz')] with w hw
      exact h w hw
    apply hz
    rw [he.fderiv_eq]
    exact fderiv_const_apply c
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _)
    (closure_minimal hsub isClosed_closedBall)

theorem exists_hasBoundedDerivs_of_hasCompactSupport_fderiv {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport (fderiv ℝ g)) :
    ∃ K, HasBoundedDerivs K g := by
  choose K hK using exists_norm_iteratedFDeriv_succ_le hg hc
  refine ⟨∑ n ∈ Finset.range 12, |K n|, hg, fun z j h1 h2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  calc _ ≤ K n := hK n z
    _ ≤ |K n| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun n => |K n|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))

theorem hasBoundedDerivs_continuousLinearMap (L : ℂ →L[ℝ] ℝ) : HasBoundedDerivs ‖L‖ L := by
  refine ⟨L.contDiff, fun z j h1 _ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  rw [this]
  rcases n with _ | n
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem hasBoundedDerivs_re : HasBoundedDerivs 1 Complex.re := by
  have h : (Complex.re : ℂ → ℝ) = ⇑Complex.reCLM := funext fun z => (Complex.reCLM_apply z).symm
  rw [h]; simpa [Complex.reCLM_norm] using hasBoundedDerivs_continuousLinearMap Complex.reCLM

theorem hasBoundedDerivs_im : HasBoundedDerivs 1 Complex.im := by
  have h : (Complex.im : ℂ → ℝ) = ⇑Complex.imCLM := funext fun z => (Complex.imCLM_apply z).symm
  rw [h]; simpa [Complex.imCLM_norm] using hasBoundedDerivs_continuousLinearMap Complex.imCLM

theorem contDiff_smoothStep_sq_norm_sub_div (a b : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => smoothStep ((‖z‖ ^ 2 - a) / b)) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_norm_sq ℝ).sub contDiff_const |>.div_const b)

theorem smoothStep_sq_norm_sub_div_eq_one (a b : ℝ) (hb : 0 < b) (z : ℂ) (hz : √(a + b) < ‖z‖) :
    smoothStep ((‖z‖ ^ 2 - a) / b) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hb]
  have h0 : 0 ≤ √(a + b) := Real.sqrt_nonneg _
  have h1 : a + b ≤ √(a + b) ^ 2 := by
    rcases le_or_gt 0 (a + b) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith [sq_nonneg (√(a + b))]
  nlinarith

theorem exists_hasBoundedDerivs_smoothStep_sq_norm (a b : ℝ) (hb : 0 < b) : ∃ K, HasBoundedDerivs K (fun z : ℂ => smoothStep ((‖z‖ ^ 2 - a) / b)) :=
  exists_hasBoundedDerivs_of_hasCompactSupport_fderiv (contDiff_smoothStep_sq_norm_sub_div a b) (hasCompactSupport_fderiv_of_const_outside_ball (R := √(a + b)) (c := 1) (smoothStep_sq_norm_sub_div_eq_one a b hb))

theorem exists_hasBoundedDerivs_cutoffs_re_im : ∃ K, HasBoundedDerivs K innerCutoff ∧ HasBoundedDerivs K outerCutoff ∧ HasBoundedDerivs K Complex.re ∧ HasBoundedDerivs K Complex.im := by
  obtain ⟨K1, h1⟩ := exists_hasBoundedDerivs_smoothStep_sq_norm (121 / 100) (12 / 5) (by norm_num)
  obtain ⟨K2, h2⟩ := exists_hasBoundedDerivs_smoothStep_sq_norm (256 / 25) (144 / 25) (by norm_num)
  refine ⟨max (max K1 K2) 1, hasBoundedDerivs_mono h1 ?_, hasBoundedDerivs_mono h2 ?_, hasBoundedDerivs_mono hasBoundedDerivs_re ?_,
    hasBoundedDerivs_mono hasBoundedDerivs_im ?_⟩ <;> simp

end BoundedDerivCutoff
end TubeModelGeometry
end MonopoleEquations
