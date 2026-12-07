import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

theorem exists_lintegral_ball_image_le_mul {O O' : Set RealFourSpace} (hO : IsOpen O) (hO' : IsOpen O') {f g : RealFourSpace → RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContinuousOn g O') (hfg : ∀ y ∈ O', f (g y) = y)
    (hgf : ∀ x ∈ O, g (f x) = x) {z : RealFourSpace} (hz : z ∈ O) (hfz : f z ∈ O') :
    ∃ ρ₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∃ ρ' > 0, ∀ u v : RealFourSpace → ℝ,
      (∀ x ∈ O, v (f x) = u x) →
      ∫⁻ y in ball (f z) ρ', ENNReal.ofReal (v y) ≤
        ENNReal.ofReal C * ∫⁻ x in ball z ρ, ENNReal.ofReal (u x) := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz)
  have hdc : ContinuousOn (fun x => (fderiv ℝ f x).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hO (by simp))
  obtain ⟨C, hC⟩ := (isCompact_closedBall z ρ₀).exists_bound_of_continuousOn (hdc.mono hsub)
  refine ⟨ρ₀, hρ₀, max C 0, le_max_right _ _, fun ρ hρ => ?_⟩
  have hbO : ball z ρ ⊆ O :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2)).trans hsub
  have hpre : g ⁻¹' ball z ρ ∈ 𝓝 (f z) :=
    (hg.continuousAt (hO'.mem_nhds hfz)).preimage_mem_nhds (by
      rw [hgf z hz]; exact ball_mem_nhds z hρ.1)
  obtain ⟨ρ', hρ', hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (hO'.mem_nhds hfz) hpre)
  refine ⟨ρ', hρ', fun u v huv => ?_⟩
  set t := ball z ρ ∩ f ⁻¹' ball (f z) ρ' with ht
  have hs : MeasurableSet t :=
    ((hf.continuousOn.mono hbO).isOpen_inter_preimage isOpen_ball isOpen_ball).measurableSet
  have hder : ∀ x ∈ t, HasFDerivWithinAt f (fderiv ℝ f x) t x := fun x hx =>
    ((hf.differentiableOn (by simp) x (hbO hx.1)).differentiableAt
      (hO.mem_nhds (hbO hx.1))).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn f t := fun x hx y hy hxy => by
    rw [← hgf x (hbO hx.1), hxy, hgf y (hbO hy.1)]
  have hcov : ball (f z) ρ' ⊆ f '' t := fun y hy =>
    ⟨g y, ⟨(hb hy).2, by rw [mem_preimage, hfg y (hb hy).1]; exact hy⟩, hfg y (hb hy).1⟩
  calc ∫⁻ y in ball (f z) ρ', ENNReal.ofReal (v y)
      ≤ ∫⁻ y in f '' t, ENNReal.ofReal (v y) := lintegral_mono_set hcov
    _ = ∫⁻ x in t, ENNReal.ofReal |(fderiv ℝ f x).det| * ENNReal.ofReal (v (f x)) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hder hinj _
    _ ≤ ∫⁻ x in t, ENNReal.ofReal (max C 0) * ENNReal.ofReal (u x) := by
        refine lintegral_mono_ae ((ae_restrict_of_forall_mem hs) fun x hx => ?_)
        rw [huv x (hbO hx.1)]
        gcongr
        have := hC x (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2) hx.1)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
    _ = ENNReal.ofReal (max C 0) * ∫⁻ x in t, ENNReal.ofReal (u x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (max C 0) * ∫⁻ x in ball z ρ, ENNReal.ofReal (u x) := by
        gcongr
        exact inter_subset_left

theorem setIntegral_le_of_lintegral_le_ofReal {t : Set RealFourSpace} {u : RealFourSpace → ℝ} (hu : ∀ x, 0 ≤ u x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x in t, ENNReal.ofReal (u x) ≤ ENNReal.ofReal c) : ∫ x in t, u x ≤ c := by
  by_cases hi : IntegrableOn u t
  · rw [← ENNReal.ofReal_le_ofReal_iff hc,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hu x)]
    exact h
  · rw [integral_undef hi]; exact hc

theorem not_mem_concentrationSet_of_lintegral_ball_le {ι : Type} {l : Filter ι} [l.NeBot] {w : ι → RealFourSpace → ℝ} (hw : ∀ n x, 0 ≤ w n x)
    {U : Set RealFourSpace} {x : RealFourSpace}
    (h : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ n in l, ∫⁻ y in ball x ρ, ENNReal.ofReal (w n y) ≤ ENNReal.ofReal ε) :
    x ∉ concentrationSet l w U := by
  rintro ⟨-, ε, hε, hev⟩
  obtain ⟨ρ, hρ, hn⟩ := h (ε / 2) (by positivity)
  have hlt : ∀ᶠ ρ' in 𝓝[>] (0 : ℝ), ρ' < ρ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hρ) fun _ h => h.2
  obtain ⟨ρ', h1, h2⟩ := (hev.and hlt).exists
  obtain ⟨n, hn1, hn2⟩ := (h1.and hn).exists
  have : ∫ y in ball x ρ', w n y ≤ ε / 2 :=
    setIntegral_le_of_lintegral_le_ofReal (hw n) (by positivity) ((lintegral_mono_set (ball_subset_ball h2.le)).trans hn2)
  linarith

end PointMassDecomposition
end MonopoleEquations
