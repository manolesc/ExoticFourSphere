import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaleConvergence
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace}
section
variable {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] [NormedAddCommGroup W'']
  [NormedSpace ℝ W''] [FiniteDimensional ℝ W''] [Fact TendstoSmoothLocallyClosureProperties]

theorem tendstoSmoothLocally_congr {f g : ι → RealFourSpace → W} {f' g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f f') (he : EqOn g' f' U)
    (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' := ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l U).1 f g f' g' h he hl
theorem tendstoSmoothLocally_congr_limit {f : ι → RealFourSpace → W} {f' g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f f') (he : EqOn g' f' U) :
    TendstoSmoothLocally (l : Filter ι) U f g' :=
  tendstoSmoothLocally_congr h he fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ _ _ => rfl⟩
theorem tendstoSmoothLocally_const_of_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
    {f' : E → W} (hU : IsOpen U) (h : ContDiffOn ℝ ∞ f' U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => f') f' := ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U).2.1 f' hU h
theorem tendstoSmoothLocally_const_fun_of_tendsto {c : ι → W} {c' : W} (hU : IsOpen U) (h : Tendsto c l (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) fun _ => c' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l U).2.2.1 c c' hU h
theorem tendstoSmoothLocally_bilinear (β : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {g : ι → RealFourSpace → W'} {g' : RealFourSpace → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => β (f n x) (g n x)) fun x => β (f' x) (g' x) :=
  (((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W' W'' l U).2.2.2.1 f f' g g' hf hg).2 β
theorem tendstoSmoothLocally_add {f g : ι → RealFourSpace → W} {f' g' : RealFourSpace → W}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + g n x) fun x => f' x + g' x :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l U).2.2.2.2.1 f g f' g' hf hg
theorem tendstoSmoothLocally_comp {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {O : Set W} {φ : ι → W → W'} {φ' : W → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hφ : TendstoSmoothLocally (l : Filter ι) O φ φ') (hm : MapsTo f' U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ n (f n x)) fun x => φ' (f' x) :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W' W' l U).2.2.2.2.2.1 f f' O φ φ' hf hφ hm
theorem tendsto_apply_of_tendstoSmoothLocally {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {y : ι → RealFourSpace} {y' : RealFourSpace}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hy : y' ∈ U) (h : Tendsto y l (𝓝 y')) :
    Tendsto (fun n => f n (y n)) l (𝓝 (f' y')) :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l U).2.2.2.2.2.2.2.2.2 f f' y y' hf hy h
omit [Fact TendstoSmoothLocallyClosureProperties] in
theorem tendstoSmoothLocally_mono [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {U' : Set RealFourSpace}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (h : U' ⊆ U) (hU : IsOpen U') : TendstoSmoothLocally (l : Filter ι) U' f f' :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f f').1 l hf).2.2.2.2 U' h hU
omit [Fact TendstoSmoothLocallyClosureProperties] in
theorem tendstoSmoothLocally_fderiv [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {f' : RealFourSpace → W}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => fderiv ℝ (f n)) (fderiv ℝ f') :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f f').1 l hf).2.1
omit [Fact TendstoSmoothLocallyClosureProperties] in
theorem tendstoUniformlyOn_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} {K : Set RealFourSpace}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (h : K ⊆ U) (hK : IsCompact K) :
    TendstoUniformlyOn f f' (l : Filter ι) K :=
  ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f f').1 l hf).2.2.2.1 K h hK).1

omit [Fact TendstoSmoothLocallyClosureProperties] [FiniteDimensional ℝ W] in
theorem norm_iteratedFDeriv_zero_sub (F G : RealFourSpace → W) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 F y - iteratedFDeriv ℝ 0 G y‖ = ‖F y - G y‖ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

omit [Fact TendstoSmoothLocallyClosureProperties] [FiniteDimensional ℝ W] in
theorem norm_iteratedFDeriv_succ_sub (F G : RealFourSpace → W) (j : ℕ) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ (j + 1) F y - iteratedFDeriv ℝ (j + 1) G y‖ =
      ‖iteratedFDeriv ℝ j (fderiv ℝ F) y - iteratedFDeriv ℝ j (fderiv ℝ G) y‖ := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

omit [Fact TendstoSmoothLocallyClosureProperties] [FiniteDimensional ℝ W] in
theorem exists_ball_eventually_contDiffOn_mapsTo {f : ι → RealFourSpace → W} {f' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f f') {x : RealFourSpace} (hx : x ∈ U)
    {N : Set W} (hN : N ∈ 𝓝 (f' x)) : ∃ ρ > 0, ∀ᶠ n in (l : Filter ι),
      ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧ MapsTo (f n) (ball x ρ) N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨ρ, hρ, h⟩ := hf.tendsto_iteratedFDeriv x hx 0
  have hc : ContinuousAt f' x := (hf.contDiffOn.continuousOn x hx).continuousAt (hf.isOpen.mem_nhds hx)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  refine ⟨min ρ δ, by positivity, ?_⟩
  filter_upwards [h (ε / 2) (by positivity)] with n hn
  refine ⟨hn.1.mono (ball_subset_ball (min_le_left _ _)), fun y hy => hεN ?_⟩
  have h1 := hn.2 0 le_rfl y (ball_subset_ball (min_le_left _ _) hy)
  rw [norm_iteratedFDeriv_zero_sub, ← dist_eq_norm] at h1
  have h2 := hd (ball_subset_ball (min_le_right _ _) hy)
  have := dist_triangle (f n y) (f' y) (f' x)
  rw [mem_ball]; linarith

omit [Fact TendstoSmoothLocallyClosureProperties] in
theorem tendstoSmoothLocally_of_fderiv [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {T : RealFourSpace →L[ℝ] W}
    (hs : ∀ R, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (f n) (ball 0 R) ∧ f n 0 = 0)
    (hD : TendstoSmoothLocally (l : Filter ι) univ (fun n => fderiv ℝ (f n)) fun _ => T) :
    TendstoSmoothLocally (l : Filter ι) univ f T := by
  refine ⟨isOpen_univ, T.contDiff.contDiffOn, fun x _ k => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := hD.tendsto_iteratedFDeriv x trivial k
  refine ⟨min ρ 1, by positivity, fun ε hε => ?_⟩
  set R := ‖x‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hsub : ball x (min ρ 1) ⊆ ball 0 R := fun y hy => by
    have h1 : ‖y - x‖ < 1 := by
      have := ball_subset_ball (min_le_right ρ 1) hy
      rwa [mem_ball, dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' y x
    rw [mem_ball_zero_iff]; linarith
  have hu := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_of_tendstoSmoothLocally hD (subset_univ (closedBall 0 R)) (isCompact_closedBall _ _)) (ε / R) (by positivity)
  filter_upwards [h ε hε, hs R, hu] with n h1 h2 h3
  refine ⟨h2.1.mono hsub, fun j hj y hy => ?_⟩
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero_sub]
    have := (convex_ball (0 : RealFourSpace) R).norm_image_sub_le_of_norm_fderiv_le' (f := f n) (φ := T) (C := ε / R)
      (fun z hz => (h2.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => by
        have := h3 z (ball_subset_closedBall hz)
        rw [dist_comm, dist_eq_norm] at this
        exact this.le) (mem_ball_self hR0) (hsub hy)
    simp only [h2.2, sub_zero] at this
    have hy' : ‖y‖ ≤ R := (mem_ball_zero_iff.1 (hsub hy)).le
    calc _ ≤ ε / R * ‖y‖ := this
      _ ≤ ε / R * R := by gcongr
      _ = ε := by field_simp
  | succ j =>
    rw [norm_iteratedFDeriv_succ_sub]
    have e1 : fderiv ℝ (T : RealFourSpace → W) = fun _ => T := funext fun _ => T.fderiv
    rw [e1]
    exact h1.2 j (by omega) y (ball_subset_ball (min_le_left _ _) hy)
end

theorem tendsto_inverse_and_eventually_isInvertible {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : Tendsto L l (𝓝 L₀))
    (hi : L₀.IsInvertible) :
    Tendsto (fun n => (L n).inverse) l (𝓝 L₀.inverse) ∧ ∀ᶠ n in l, (L n).IsInvertible := by
  refine ⟨(hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp h, ?_⟩
  obtain ⟨e, rfl⟩ := hi
  exact h.eventually (ContinuousLinearEquiv.nhds e)

variable [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties]

theorem tendstoSmoothLocally_affineRescale {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {x₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (h : ShrinkingAffineChart (l : Filter ι) z lam L x₀ L₀) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n => affineRescale (z n) (lam n) (L n)) fun _ => x₀ := by
  have h0 : Tendsto (fun n => lam n • L n) l (𝓝 0) := by simpa using h.tendsto_scale_zero.smul h.tendsto_linearPart
  have h1 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (tendstoSmoothLocally_const_fun_of_tendsto (l := l) isOpen_univ h0)
    (tendstoSmoothLocally_const_of_contDiffOn (l := l) (f' := id) isOpen_univ contDiffOn_id)
  exact tendstoSmoothLocally_congr_limit (tendstoSmoothLocally_add (tendstoSmoothLocally_const_fun_of_tendsto (l := l) isOpen_univ h.tendsto_center) h1) fun y _ => by simp

theorem eventually_mapsTo_affineRescale {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {x₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (h : ShrinkingAffineChart (l : Filter ι) z lam L x₀ L₀) {N : Set RealFourSpace} (hN : N ∈ 𝓝 x₀) (R : ℝ) :
    ∀ᶠ n in (l : Filter ι), MapsTo (affineRescale (z n) (lam n) (L n)) (ball 0 R) N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_of_tendstoSmoothLocally (tendstoSmoothLocally_affineRescale h) (subset_univ (closedBall 0 R)) (isCompact_closedBall _ _)) ε hε] with n hn y hy
  exact hεN (mem_ball'.2 (hn y (ball_subset_closedBall hy)))

omit [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] in
theorem hasFDerivAt_affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) :
    HasFDerivAt (affineRescale z lam L) (lam • L) y := ((lam • L).hasFDerivAt).const_add z
omit [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] in
theorem contDiff_affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : ContDiff ℝ ∞ (affineRescale z lam L) :=
  contDiff_const.add (lam • L).contDiff

theorem tendstoSmoothLocally_rescaled_comp_affineRescale {z w : ι → RealFourSpace} {lam : ι → ℝ} {L M : ι → RealFourSpace →L[ℝ] RealFourSpace} {x₀ : RealFourSpace} {L₀ M₀ : RealFourSpace →L[ℝ] RealFourSpace}
    {χ : RealFourSpace → RealFourSpace} {O : Set RealFourSpace} (h : ShrinkingAffineChart (l : Filter ι) z lam L x₀ L₀) (hM : Tendsto M l (𝓝 M₀))
    (hO : IsOpen O) (hx : x₀ ∈ O) (hχ : ContDiffOn ℝ ∞ χ O) (hw : ∀ᶠ n in (l : Filter ι), χ (z n) = w n) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n y => M n ((lam n)⁻¹ • (χ (affineRescale (z n) (lam n) (L n) y) - w n)))
      (M₀ ∘L fderiv ℝ χ x₀ ∘L L₀) := by
  have hm := eventually_mapsTo_affineRescale h (hO.mem_nhds hx)
  apply tendstoSmoothLocally_of_fderiv
  · intro R
    filter_upwards [hm R, hw] with n hn hwn
    refine ⟨(M n).contDiff.comp_contDiffOn (((hχ.comp (contDiff_affineRescale _ _ _).contDiffOn hn).sub
      contDiffOn_const).const_smul _), ?_⟩
    simp [affineRescale, hwn]
  · have h1 := tendstoSmoothLocally_comp (tendstoSmoothLocally_affineRescale h) (tendstoSmoothLocally_const_of_contDiffOn (l := l) hO (hχ.fderiv_of_isOpen (m := ∞) hO (by simp)))
      fun _ _ => hx
    have h2 := tendstoSmoothLocally_bilinear (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) (tendstoSmoothLocally_const_fun_of_tendsto (l := l) isOpen_univ hM)
      (tendstoSmoothLocally_bilinear (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) h1 (tendstoSmoothLocally_const_fun_of_tendsto (l := l) isOpen_univ h.tendsto_linearPart))
    refine tendstoSmoothLocally_congr h2 (fun _ _ => rfl) fun x _ => ⟨1, one_pos, ?_⟩
    filter_upwards [hm (‖x‖ + 1)] with n hn y hy
    have hy' : y ∈ ball (0 : RealFourSpace) (‖x‖ + 1) := by
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball_zero_iff]; linarith
    have hd : HasFDerivAt χ _ _ :=
      ((hχ.contDiffAt (hO.mem_nhds (hn hy'))).differentiableAt (by simp)).hasFDerivAt
    have := (M n).hasFDerivAt.comp y
      ((((hd.comp y (hasFDerivAt_affineRescale (z n) (lam n) (L n) y))).sub_const (w n)).const_smul (lam n)⁻¹)
    refine this.fderiv.trans ?_
    ext1 v
    simp [smul_smul, (h.scale_pos n).ne']

end AffineRescaleConvergence
end MonopoleEquations
