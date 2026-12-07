import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HolomorphicTubeCharts
open MonopoleEquations.BubbleGluing

lemma smoothCutoff_eq_one_of_le {t : ℝ} (h : t ≤ 1) : smoothCutoff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma smoothCutoff_eq_zero_of_le {t : ℝ} (h : 2 ≤ t) : smoothCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
lemma contDiff_normSq : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
  simp_rw [Complex.normSq_eq_norm_sq]; exact contDiff_norm_sq ℝ
lemma contDiff_cutoffNearOne (k : Parameters) : ContDiff ℝ ∞ k.cutoffNearOne := by
  show ContDiff ℝ ∞ (fun w : ℂ => smoothCutoff (Complex.normSq (w - 1) / k.cutoffRadius ^ 2))
  exact contDiff_smoothCutoff.comp ((contDiff_normSq.comp (contDiff_id.sub contDiff_const)).div_const _)
lemma contDiff_ofReal_cutoffNearOne (k : Parameters) : ContDiff ℝ ∞ (fun w => (k.cutoffNearOne w : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_cutoffNearOne k)
lemma cutoffNearOne_mem_Icc (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma cutoffNearOne_eq_one_of_norm_sub_one_le {k : Parameters} (hc : 0 < k.cutoffRadius) {w : ℂ} (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  unfold Parameters.cutoffNearOne; apply smoothCutoff_eq_one_of_le
  rw [Complex.normSq_eq_norm_sq, div_le_one (by positivity)]
  nlinarith [norm_nonneg (w - 1)]
lemma cutoffNearOne_eq_zero_of_le_norm_sub_one {k : Parameters} (hc : 0 < k.cutoffRadius) {w : ℂ} (h : 2 * k.cutoffRadius ≤ ‖w - 1‖) : k.cutoffNearOne w = 0 := by
  unfold Parameters.cutoffNearOne; apply smoothCutoff_eq_zero_of_le
  rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (w - 1)]
lemma norm_sub_one_lt_of_cutoffNearOne_ne_zero {k : Parameters} (hc : 0 < k.cutoffRadius) {w : ℂ} (h : k.cutoffNearOne w ≠ 0) : ‖w - 1‖ < 2 * k.cutoffRadius := by
  by_contra h'; exact h (cutoffNearOne_eq_zero_of_le_norm_sub_one hc (not_lt.1 h'))

lemma exists_eventually_cutoffNearOne_eq_of_not_mem_annulus {k : Parameters} (hc : 0 < k.cutoffRadius) {w : ℂ} (h : ¬ (k.cutoffRadius ≤ ‖w - 1‖ ∧ ‖w - 1‖ ≤ 2 * k.cutoffRadius)) :
    ∃ χ : ℝ, ∀ᶠ y in 𝓝 w, k.cutoffNearOne y = χ := by
  by_cases h1 : ‖w - 1‖ < k.cutoffRadius
  · refine ⟨1, ?_⟩
    have : ∀ᶠ y in 𝓝 w, ‖y - 1‖ < k.cutoffRadius :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds h1
    exact this.mono fun y hy => cutoffNearOne_eq_one_of_norm_sub_one_le hc hy.le
  · have h2 : 2 * k.cutoffRadius < ‖w - 1‖ := by
      by_contra h3; exact h ⟨not_lt.1 h1, not_lt.1 h3⟩
    refine ⟨0, ?_⟩
    have : ∀ᶠ y in 𝓝 w, 2 * k.cutoffRadius < ‖y - 1‖ :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
    exact this.mono fun y hy => cutoffNearOne_eq_zero_of_le_norm_sub_one hc hy.le

lemma cutoffOneSub_eq (w : ℂ) : cutoffOneSub w = ((1 - smoothCutoff (16 / Complex.normSq w) : ℝ) : ℂ) -
    ((1 - smoothCutoff (16 * Complex.normSq w) : ℝ) : ℂ) * w := rfl

lemma exists_eventually_cutoffOneSub_eq_affine {w : ℂ} (h : w ≠ 0) (hz : ¬ (1 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / 2)) (hz' : ¬ (2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4)) :
    ∃ a b : ℂ, ∀ᶠ y in 𝓝 w, cutoffOneSub y = a + b * y := by
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h
  rcases lt_or_ge ‖w‖ (1 / 4) with h1 | h1
  · refine ⟨1, 0, ?_⟩
    have e1 : ∀ᶠ y in 𝓝 w, ‖y‖ < 1 / 4 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds h1
    have e2 : ∀ᶠ y in 𝓝 w, 0 < ‖y‖ := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hw
    filter_upwards [e1, e2] with y hy1 hy2
    rw [cutoffOneSub_eq, Complex.normSq_eq_norm_sq]
    have hs : ‖y‖ ^ 2 < 1 / 16 := by nlinarith
    have hs0 : 0 < ‖y‖ ^ 2 := by positivity
    rw [smoothCutoff_eq_zero_of_le (by rw [le_div_iff₀ hs0]; nlinarith), smoothCutoff_eq_one_of_le (by nlinarith)]
    simp
  · have h2 : 1 / 2 < ‖w‖ := by
      by_contra h3; exact hz ⟨h1, not_lt.1 h3⟩
    rcases lt_or_ge ‖w‖ 2 with h4 | h4
    · refine ⟨1, -1, ?_⟩
      have e1 : ∀ᶠ y in 𝓝 w, ‖y‖ < 2 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds h4
      have e2 : ∀ᶠ y in 𝓝 w, 1 / 2 < ‖y‖ := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h2
      filter_upwards [e1, e2] with y hy1 hy2
      rw [cutoffOneSub_eq, Complex.normSq_eq_norm_sq]
      have hs0 : 0 < ‖y‖ ^ 2 := by nlinarith
      rw [smoothCutoff_eq_zero_of_le (by rw [le_div_iff₀ hs0]; nlinarith), smoothCutoff_eq_zero_of_le (by nlinarith)]
      simp; ring
    · have h5 : 4 < ‖w‖ := by
        by_contra h3; exact hz' ⟨h4, not_lt.1 h3⟩
      refine ⟨0, -1, ?_⟩
      have e1 : ∀ᶠ y in 𝓝 w, 4 < ‖y‖ := (isOpen_lt continuous_const (by fun_prop)).mem_nhds h5
      filter_upwards [e1] with y hy1
      rw [cutoffOneSub_eq, Complex.normSq_eq_norm_sq]
      have hs0 : 0 < ‖y‖ ^ 2 := by nlinarith
      rw [smoothCutoff_eq_one_of_le (by rw [div_le_one hs0]; nlinarith), smoothCutoff_eq_zero_of_le (by nlinarith)]
      simp

lemma contDiffAt_cutoffOneSub {w : ℂ} (h : w ≠ 0) : ContDiffAt ℝ ∞ cutoffOneSub w := by
  have hn : Complex.normSq w ≠ 0 := by simpa using h
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => (1 - smoothCutoff (16 / Complex.normSq y) : ℝ)) w :=
    contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w (contDiffAt_const.div contDiff_normSq.contDiffAt hn))
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => (1 - smoothCutoff (16 * Complex.normSq y) : ℝ)) w :=
    contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w (contDiffAt_const.mul contDiff_normSq.contDiffAt))
  have e : cutoffOneSub = fun y => ((1 - smoothCutoff (16 / Complex.normSq y) : ℝ) : ℂ) -
      ((1 - smoothCutoff (16 * Complex.normSq y) : ℝ) : ℂ) * y := funext cutoffOneSub_eq
  rw [e]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w h1).sub
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp w h2).mul contDiffAt_id)

lemma horizontalCoefficient_eq (k : Parameters) (w : ℂ) : horizontalCoefficient k w = (1 - (k.cutoffNearOne w : ℂ)) * cutoffOneSub w + (k.cutoffNearOne w : ℂ) * (1 - 2 * w) := rfl

lemma contDiffAt_horizontalCoefficient (k : Parameters) {w : ℂ} (h : w ≠ 0) : ContDiffAt ℝ ∞ (horizontalCoefficient k) w := by
  have e : horizontalCoefficient k = fun w => (1 - (k.cutoffNearOne w : ℂ)) * cutoffOneSub w + (k.cutoffNearOne w : ℂ) * (1 - 2 * w) := funext (horizontalCoefficient_eq k)
  rw [e]
  exact ((contDiffAt_const.sub (contDiff_ofReal_cutoffNearOne k).contDiffAt).mul (contDiffAt_cutoffOneSub h)).add
    ((contDiff_ofReal_cutoffNearOne k).contDiffAt.mul (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))

lemma sub_one_le_norm_sub_one_and_one_sub_le (w : ℂ) : ‖w‖ - 1 ≤ ‖w - 1‖ ∧ 1 - ‖w‖ ≤ ‖w - 1‖ := by
  have t1 := norm_sub_norm_le w 1
  have t2 := norm_sub_norm_le 1 w
  rw [norm_sub_rev 1 w] at t2; simp only [norm_one] at t1 t2
  exact ⟨t1, t2⟩

lemma norm_bounds_of_mem_transitionAnnuli {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {w : ℂ} (h : w ∈ transitionAnnuli k) :
    1 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ k.cutoffRadius ≤ ‖w - 1‖ := by
  obtain ⟨t1, t2⟩ := sub_one_le_norm_sub_one_and_one_sub_le w
  rcases h with h | h | h
  · refine ⟨by linarith [h.2], by linarith [h.2], h.1⟩
  · refine ⟨h.1, by linarith [h.2], by linarith [h.2]⟩
  · refine ⟨by linarith [h.1], h.2, by linarith [h.1]⟩

lemma log_sixteen_add_one_le_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) : Real.log 16 + 1 ≤ depthThreshold k := by
  unfold depthThreshold
  have : Real.log 16 ≤ Real.log (10 / k.cutoffRadius) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hc0]; linarith)
  linarith

lemma neg_logNorm_lt_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {X : ℂ} (h : X ≠ 0 → k.cutoffRadius / 10 ≤ ‖X‖) :
    -logNorm X < depthThreshold k := by
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hs := log_sixteen_add_one_le_depthThreshold hc0 hc
  by_cases hX : X = 0
  · simp [hX, logNorm]; linarith
  · have hb := h hX
    have hl : Real.log (k.cutoffRadius / 10) ≤ Real.log ‖X‖ := Real.log_le_log (by positivity) hb
    have e : Real.log (10 / k.cutoffRadius) = -Real.log (k.cutoffRadius / 10) := by
      rw [← Real.log_inv, inv_div]
    unfold logNorm; unfold depthThreshold; linarith

lemma two_mul_logNorm_lt_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {w : ℂ} (h1 : 1 / 4 ≤ ‖w‖)
    (h2 : ‖w‖ ≤ 4) : 2 * logNorm w < depthThreshold k ∧ -2 * logNorm w < depthThreshold k := by
  have hs := log_sixteen_add_one_le_depthThreshold hc0 hc
  have e16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have a1 : Real.log ‖w‖ ≤ Real.log 4 := Real.log_le_log (by linarith) h2
  have a2 : Real.log (1 / 4) ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) h1
  have e4 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  unfold logNorm; constructor <;> linarith

lemma endDepth_lt_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) (D : TubeFace) {w : ℂ} (h : w ∈ transitionAnnuli k)
    (j : Fin 3) : endDepth D j w < depthThreshold k := by
  obtain ⟨h1, h2, h3⟩ := norm_bounds_of_mem_transitionAnnuli hc0 hc h
  have hX : localCoordAtOne w ≠ 0 → k.cutoffRadius / 10 ≤ ‖localCoordAtOne w‖ := by
    intro _
    have hp : ‖w + 1‖ ≤ 5 := by
      have := norm_add_le w 1; simp at this; linarith
    by_cases h0 : w + 1 = 0
    · simp [localCoordAtOne, h0] at *
    have hp0 : 0 < ‖w + 1‖ := norm_pos_iff.2 h0
    unfold localCoordAtOne; rw [norm_div, norm_mul, le_div_iff₀ hp0]; simp; nlinarith
  unfold endDepth
  split_ifs
  · fin_cases j
    · simp only [Matrix.cons_val_zero, Fin.zero_eta]
      refine neg_logNorm_lt_depthThreshold hc0 hc fun hv => ?_
      have h0 : 2 - w ≠ 0 := by intro h0; simp [transitionAtZero, h0] at hv
      have hp : ‖2 - w‖ ≤ 6 := by
        have := norm_sub_le (2 : ℂ) w; simp at this; linarith
      unfold transitionAtZero; rw [norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.2 h0)]; simp; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine neg_logNorm_lt_depthThreshold hc0 hc fun hv => ?_
      have h0 : 2 * w - 1 ≠ 0 := by intro h0; simp [transitionAtInfinity, h0] at hv
      have hp : ‖2 * w - 1‖ ≤ 9 := by
        have := norm_sub_le (2 * w) 1; simp at this; linarith
      unfold transitionAtInfinity; rw [norm_div, le_div_iff₀ (norm_pos_iff.2 h0)]; simp; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact neg_logNorm_lt_depthThreshold hc0 hc hX
  · fin_cases j
    · simp only [Matrix.cons_val_zero, Fin.zero_eta]; exact (two_mul_logNorm_lt_depthThreshold hc0 hc h1 h2).2
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; exact (two_mul_logNorm_lt_depthThreshold hc0 hc h1 h2).1
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact neg_logNorm_lt_depthThreshold hc0 hc hX

theorem isLocalDiffeomorphAt_of_contDiffOn_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → E) (U : Set E) (W : Set F)
    (x : E) (hU : IsOpen U) (hW : IsOpen W) (hx : x ∈ U) (hfx : f x ∈ W)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g W)
    (hgf : ∀ y ∈ U, g (f y) = y) (hfg : ∀ y ∈ W, f (g y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let e : PartialEquiv E F :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' W
      target := W ∩ g ⁻¹' U
      map_source' := fun y hy => ⟨hy.2, by simp only [mem_preimage, hgf y hy.1]; exact hy.1⟩
      map_target' := fun y hy => ⟨hy.2, by simp only [mem_preimage, hfg y hy.1]; exact hy.1⟩
      left_inv' := fun y hy => hgf y hy.1
      right_inv' := fun y hy => hfg y hy.1 }
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { toPartialEquiv := e
      open_source := hf.continuousOn.isOpen_inter_preimage hU hW
      open_target := hg.continuousOn.isOpen_inter_preimage hW hU
      contMDiffOn_toFun := (contMDiffOn_iff_contDiffOn.mpr hf).mono inter_subset_left
      contMDiffOn_invFun := (contMDiffOn_iff_contDiffOn.mpr hg).mono inter_subset_left }
  exact ⟨Φ, ⟨hx, hfx⟩, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_of_bijective_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (φ : E → F) (u : E)
    (hev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ φ v) (hb : Function.Bijective (fderiv ℝ φ u)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ u := by
  have hu : ContDiffAt ℝ ∞ φ u := hev.self_of_nhds
  let e0 : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ φ u : E →ₗ[ℝ] F) hb).toContinuousLinearEquiv
  have he0 : (e0 : E →L[ℝ] F) = fderiv ℝ φ u := by ext; rfl
  have hd : HasFDerivAt φ (e0 : E →L[ℝ] F) u := by
    rw [he0]; exact (hu.differentiableAt (by simp)).hasFDerivAt
  let Φ := hu.toOpenPartialHomeomorph φ hd (by simp)
  have hsrc : u ∈ Φ.source := hu.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htgt : φ u ∈ Φ.target := hu.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hS : {v | ContDiffAt ℝ ∞ φ v ∧ ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ φ v} ∈ 𝓝 u := by
    have hc : ContinuousAt (fderiv ℝ φ) u :=
      (hu.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : fderiv ℝ φ ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 u := by
      apply hc.preimage_mem_nhds
      rw [← he0]; exact e0.nhds
    filter_upwards [hev, h2] with v hv1 hv2
    obtain ⟨e, he⟩ := hv2
    exact ⟨hv1, e, he⟩
  obtain ⟨O, hOS, hO, huO⟩ := _root_.mem_nhds_iff.mp hS
  refine isLocalDiffeomorphAt_of_contDiffOn_inverse φ Φ.symm (Φ.source ∩ O) (Φ.target ∩ Φ.symm ⁻¹' O) u (Φ.open_source.inter hO)
    (Φ.isOpen_inter_preimage_symm hO) ⟨hsrc, huO⟩ ⟨htgt, ?_⟩ ?_ ?_ ?_ ?_
  · show Φ.symm (Φ u) ∈ O
    rw [Φ.left_inv hsrc]; exact huO
  · exact fun y hy => ((hOS hy.2).1).contDiffWithinAt
  · intro y hy
    obtain ⟨e, he⟩ := (hOS hy.2).2
    have hc : ContDiffAt ℝ ∞ φ (Φ.symm y) := (hOS hy.2).1
    have hd' : HasFDerivAt Φ (e : E →L[ℝ] F) (Φ.symm y) := by
      rw [he]; exact (hc.differentiableAt (by simp)).hasFDerivAt
    exact (Φ.contDiffAt_symm hy.1 hd' hc).contDiffWithinAt
  · exact fun y hy => Φ.left_inv hy.1
  · exact fun y hy => Φ.right_inv hy.1

end MonopoleEquations.HolomorphicTubeCharts
