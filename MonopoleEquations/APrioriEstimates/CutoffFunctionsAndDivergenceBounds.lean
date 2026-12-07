import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CutoffDivergenceEnergyBound

variable {e : Frame} {U S : Set RealFourSpace}

def LeDivergenceOfSupportedField (e : Frame) (U S : Set RealFourSpace) (g : RealFourSpace → ℝ) : Prop := ∃ J : RealFourSpace → RealFourSpace, ContDiffOn ℝ ∞ J U ∧
  (∀ y ∈ U, y ∉ S → J y = 0) ∧ ∀ y ∈ S, g y ≤ divergence e (0 : Connection ℝ) J y

theorem divergence_add {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    {v w : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    divergence e Γ (fun y => v y + w y) x = divergence e Γ v x + divergence e Γ w x := by
  simp [divergence, covariantDeriv, covariantDerivAlong_add hv hw, Finset.sum_add_distrib]
theorem divergence_sub {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    {v w : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    divergence e Γ (fun y => v y - w y) x = divergence e Γ v x - divergence e Γ w x := by
  simp [divergence, covariantDeriv, covariantDerivAlong_sub hv hw, Finset.sum_sub_distrib]

theorem LeDivergenceOfSupportedField.mono {g g' : RealFourSpace → ℝ} (h : LeDivergenceOfSupportedField e U S g) (hg : ∀ y ∈ S, g' y ≤ g y) : LeDivergenceOfSupportedField e U S g' := by
  obtain ⟨J, a, b, c⟩ := h
  exact ⟨J, a, b, fun y hy => (hg y hy).trans (c y hy)⟩
theorem LeDivergenceOfSupportedField.add (he : e.IsSmoothOn U) (hS : S ⊆ U) {g g' : RealFourSpace → ℝ} (h : LeDivergenceOfSupportedField e U S g) (h' : LeDivergenceOfSupportedField e U S g') :
    LeDivergenceOfSupportedField e U S fun y => g y + g' y := by
  obtain ⟨J, a, b, c⟩ := h
  obtain ⟨J', a', b', c'⟩ := h'
  refine ⟨fun y => J y + J' y, a.add a', fun y hy hn => by simp [b y hy hn, b' y hy hn], fun y hy => ?_⟩
  rw [divergence_add (he.differentiableAt a (hS hy)) (he.differentiableAt a' (hS hy))]
  exact add_le_add (c y hy) (c' y hy)
theorem LeDivergenceOfSupportedField.const_mul {g : RealFourSpace → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : LeDivergenceOfSupportedField e U S g) : LeDivergenceOfSupportedField e U S fun y => s * g y := by
  obtain ⟨J, a, b, c⟩ := h
  refine ⟨fun y => s • J y, a.const_smul s, fun y hy hn => by simp [b y hy hn], fun y hy => ?_⟩
  have : divergence e (0 : Connection ℝ) (fun y => s • J y) y = s * divergence e (0 : Connection ℝ) J y := by
    simp [divergence, covariantDeriv, covariantDerivAlong_const_smul, Finset.mul_sum]
  rw [this]
  exact mul_le_mul_of_nonneg_left (c y hy) hs

theorem leDivergence_mul_divergence_sub_norm_mul_norm [Fact ScalarIdentities] (he : e.IsSmoothOn U) (hS : S ⊆ U) {w : RealFourSpace → ℝ} {J : RealFourSpace → RealFourSpace}
    (hw : ContDiffOn ℝ ∞ w U) (hJ : ContDiffOn ℝ ∞ J U) (h0 : ∀ y ∈ U, y ∉ S → w y = 0) :
    LeDivergenceOfSupportedField e U S fun y => w y * divergence e (0 : Connection ℝ) J y - ‖covariantDeriv e (0 : Connection ℝ) w y‖ * ‖J y‖ := by
  refine ⟨fun y => w y • J y, hw.smul hJ, fun y hy hn => by simp [h0 y hy hn], fun y hy => ?_⟩
  rw [(Fact.out : ScalarIdentities).divergence_smul (he.differentiableAt hw (hS hy)) (he.differentiableAt hJ (hS hy))]
  have h1 : ∑ i, e.directionalDeriv i w y • J y i = ⟪covariantDeriv e (0 : Connection ℝ) w y, J y⟫ := by
    simp [PiLp.inner_apply, covariantDeriv, covariantDerivAlong, mul_comm]
  have h2 := abs_real_inner_le_norm (covariantDeriv e (0 : Connection ℝ) w y) (J y)
  rw [h1, smul_eq_mul]
  linarith [neg_abs_le ⟪covariantDeriv e (0 : Connection ℝ) w y, J y⟫]

theorem norm_covariantDeriv_mul_le {u v : RealFourSpace → ℝ} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => u y * v y) x‖ ≤
      |u x| * ‖covariantDeriv e (0 : Connection ℝ) v x‖ + |v x| * ‖covariantDeriv e (0 : Connection ℝ) u x‖ := by
  have : covariantDeriv e (0 : Connection ℝ) (fun y => u y * v y) x =
      u x • covariantDeriv e (0 : Connection ℝ) v x + v x • covariantDeriv e (0 : Connection ℝ) u x := by
    ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv_mul hu hv]; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

theorem setIntegral_mul_volumeDensity_le_of_leDivergence [Fact LocalDivergenceTheorem] (he : e.IsSmoothOn U) (hc : IsCompact S) (hS : S ⊆ U) {g w : RealFourSpace → ℝ}
    {B : Set RealFourSpace} {M v : ℝ} (hg : ContinuousOn g U) (hw : ContinuousOn w U) (hB : MeasurableSet B)
    (hBS : B ⊆ S) (h1 : ∀ y ∈ B, w y = 1) (h0 : ∀ y, 0 ≤ w y * g y) (hM : 0 ≤ M)
    (hD : LeDivergenceOfSupportedField e U S fun y => w y * g y - M) (hv : ∫ y in S, e.volumeDensity y ≤ v) :
    ∫ y in B, g y * e.volumeDensity y ≤ M * v := by
  obtain ⟨J, a, b, c⟩ := hD
  have hvol : ContinuousOn e.volumeDensity S := he.contDiffOn_volumeDensity.continuousOn.mono hS
  have i1 : IntegrableOn (fun y => w y * g y * e.volumeDensity y) S :=
    (((hw.mul hg).mono hS).mul hvol).integrableOn_compact hc
  have i2 : IntegrableOn (fun y => divergence e (0 : Connection ℝ) J y * e.volumeDensity y) S :=
    (((contDiffOn_divergence he contDiffOn_const a).continuousOn.mono hS).mul hvol).integrableOn_compact hc
  have i3 : IntegrableOn (fun y => M * e.volumeDensity y) S := (hvol.integrableOn_compact hc).const_mul M
  have z := @Fact.out LocalDivergenceTheorem _ _ _ _ _ he hc hS (a.of_le (by exact_mod_cast le_top)) b
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero he.isOpen.measurableSet hS] at z
  swap
  · intro y hy
    have hn : J =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem ((he.isOpen.sdiff hc.isClosed).mem_nhds hy) fun z hz => b z hz.1 hz.2
    rw [(divergence_congr hn).eq_of_nhds]
    simp [divergence, covariantDeriv, covariantDerivAlong]
  calc ∫ y in B, g y * e.volumeDensity y = ∫ y in B, w y * g y * e.volumeDensity y :=
        setIntegral_congr_fun hB fun y hy => by simp [h1 y hy]
    _ ≤ ∫ y in S, w y * g y * e.volumeDensity y :=
        setIntegral_mono_set i1 (.of_forall fun y => mul_nonneg (h0 y) (inv_nonneg.2 (abs_nonneg _)))
          hBS.eventuallyLE
    _ ≤ ∫ y in S, (divergence e (0 : Connection ℝ) J y * e.volumeDensity y + M * e.volumeDensity y) :=
        setIntegral_mono_on i1 (i2.add i3) hc.measurableSet fun y hy => by
          have := mul_le_mul_of_nonneg_right (c y hy) (he.volumeDensity_pos (hS hy)).le
          linarith
    _ = M * ∫ y in S, e.volumeDensity y := by rw [integral_add i2 i3, z, zero_add, integral_const_mul]
    _ ≤ M * v := mul_le_mul_of_nonneg_left hv hM

theorem exists_half_le_abs_det_of_norm_sub_one_le : ∃ η > 0, η ≤ 1 ∧ ∀ P : RealFourSpace →L[ℝ] RealFourSpace, ‖P - 1‖ ≤ η → 1 / 2 ≤ |P.det| := by
  have hc : ContinuousAt (fun P : RealFourSpace →L[ℝ] RealFourSpace => P.det) 1 := ContinuousLinearMap.continuous_det.continuousAt
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  refine ⟨min (η / 2) 1, by positivity, min_le_right _ _, fun P hP => ?_⟩
  have h1 := h (x := P) (by rw [dist_eq_norm]; linarith [min_le_left (η / 2) 1])
  have h2 : (1 : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := by
    simp [ContinuousLinearMap.det, ContinuousLinearMap.one_def]
  rw [h2, Real.dist_eq, abs_lt] at h1
  linarith [le_abs_self P.det]

structure IsCutoffFunction (e : Frame) (U S B : Set RealFourSpace) (χ : RealFourSpace → ℝ) (lam v : ℝ) : Prop where
  isCompact_support : IsCompact S
  support_subset : S ⊆ U
  plateau_subset_support : B ⊆ S
  contDiff : ContDiff ℝ ∞ χ
  nonneg_and_le_one : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1
  eq_zero_of_notMem : ∀ y, y ∉ S → χ y = 0
  eq_one_of_mem_plateau : ∀ y ∈ B, χ y = 1
  norm_covariantDeriv_le : ∀ y ∈ S, ‖covariantDeriv e (0 : Connection ℝ) χ y‖ ≤ lam
  integral_volumeDensity_le : ∫ y in S, e.volumeDensity y ≤ v

theorem norm_piLp_le_two_mul_of_card_le_four {W : Type} [NormedAddCommGroup W] {n : ℕ} (w : PiLp 2 fun _ : Fin n => W) {M : ℝ}
    (h : ∀ i, ‖w i‖ ≤ M) (hM : 0 ≤ M) (hn : n ≤ 4) : ‖w‖ ≤ 2 * M := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin n, M ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  have h2 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  nlinarith [sq_nonneg M]

theorem exists_isCutoffFunction_ball : ∃ L V : ℝ, 0 < L ∧ 0 ≤ V ∧ ∀ K ρ₀ : ℝ, 0 < ρ₀ → ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ →
    ∃ r' > 0, r' ≤ ρ₀ ∧ ∀ (e : Frame) (x : RealFourSpace), e.IsSmoothOn (ball x ρ₀) → FrameBoundedOn e (ball x ρ₀) 4 K →
    ∃ S χ, IsCutoffFunction e (ball x ρ₀) S (ball x r') χ (L / r) (V * r ^ 4) := by
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((b.contDiff (n := 1)).continuous_fderiv (by simp))
  have L0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨η, η0, η1, hη⟩ := exists_half_le_abs_det_of_norm_sub_one_le
  refine ⟨4 * L + 1, 32 * volume.real (ball (0 : RealFourSpace) 1), by positivity, by positivity, fun K₀ ρ₀ hρ => ?_⟩
  obtain ⟨K, hK1, hK⟩ : ∃ K, 1 ≤ K ∧ K₀ ≤ K := ⟨max 1 K₀, le_max_left _ _, le_max_right _ _⟩
  refine ⟨min (ρ₀ / (4 * K)) (η / (2 * K ^ 3)), by positivity, fun r r0 hr => ?_⟩
  have hr1 : r * (4 * K) ≤ ρ₀ := (le_div_iff₀ (by positivity)).1 (hr.trans (min_le_left _ _))
  have hr2 : r * (2 * K ^ 3) ≤ η := (le_div_iff₀ (by positivity)).1 (hr.trans (min_le_right _ _))
  refine ⟨r / K, by positivity, ?_, fun e x he hF => ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hx : x ∈ ball x ρ₀ := mem_ball_self hρ
  have nM : ‖e x‖ ≤ K := by simpa using ((hF x hx).2 0 (by omega)).trans hK
  have nN : ‖e.coframe x‖ ≤ K := (hF x hx).1.trans hK
  let S : Set RealFourSpace := (fun z => x + z) '' (e x '' closedBall 0 (2 * r))
  have mS : ∀ y, y ∈ S ↔ ‖e.coframe x (y - x)‖ ≤ 2 * r := fun y => by
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [he.coframe_apply_frame hx] using hz
    · intro h
      exact ⟨_, ⟨e.coframe x (y - x), by simpa using h, rfl⟩, by simp only [he.frame_apply_coframe hx]; abel⟩
  have dS : ∀ y ∈ S, ‖y - x‖ ≤ K * (2 * r) := fun y hy => by
    rw [← he.frame_apply_coframe hx (y - x)]
    exact (e x).le_of_opNorm_le_of_le nM ((mS y).1 hy)
  have sub : S ⊆ ball x ρ₀ := fun y hy => by
    rw [mem_ball, dist_eq_norm]; nlinarith [dS y hy]
  have hP : ∀ y ∈ S, ‖e.coframe x ∘L e y - 1‖ ≤ η := fun y hy => by
    have h1 : ‖e y - e x‖ ≤ K * ‖y - x‖ := (convex_ball x ρ₀).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z hz => he.differentiableAt he.contDiffOn hz) (fun z hz => by
        simpa [← norm_iteratedFDeriv_fderiv] using ((hF z hz).2 1 (by omega)).trans hK) hx (sub hy)
    have h2 : e.coframe x ∘L e y - 1 = e.coframe x ∘L (e y - e x) := by
      ext1 v; simp [he.coframe_apply_frame hx]
    rw [h2]
    calc _ ≤ ‖e.coframe x‖ * ‖e y - e x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (K * (K * (2 * r))) := by
        gcongr
        exact h1.trans (by gcongr; exact dS y hy)
      _ ≤ η := by nlinarith
  let T : RealFourSpace →L[ℝ] RealFourSpace := r⁻¹ • e.coframe x
  have hT : ∀ y, ‖T (y - x)‖ = ‖e.coframe x (y - x)‖ / r := fun y => by
    simp [T, norm_smul, abs_of_pos r0, div_eq_inv_mul]
  have cS : IsCompact S := ((isCompact_closedBall _ _).image (e x).continuous).image (by fun_prop)
  refine ⟨S, fun y => b (T (y - x)), cS, sub, fun y hy => ?_, ?_, fun y => ⟨b.nonneg, b.le_one⟩,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [mS]
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
    nlinarith [(e.coframe x).le_of_opNorm_le_of_le nN (le_refl ‖y - x‖)]
  · exact b.contDiff.comp (T.contDiff.comp (contDiff_id.sub contDiff_const))
  · refine b.zero_of_le_dist ?_
    rw [mS, not_le] at hy
    rw [dist_zero_right, hT, le_div_iff₀ r0]; exact hy.le
  · refine b.one_of_mem_closedBall ?_
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
    rw [mem_closedBall, dist_zero_right, hT, div_le_iff₀ r0]
    show _ ≤ 1 * r
    nlinarith [(e.coframe x).le_of_opNorm_le_of_le nN (le_refl ‖y - x‖)]
  · have hd : HasFDerivAt (fun y => b (T (y - x))) (fderiv ℝ b (T (y - x)) ∘L T) y := by
      have := (((b.contDiff (n := 1)).differentiable (by simp)) (T (y - x))).hasFDerivAt.comp y
        (T.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))
      simpa [Function.comp_def] using this
    have n2 : ‖e.coframe x ∘L e y‖ ≤ 2 := by
      have := norm_add_le (e.coframe x ∘L e y - 1) 1
      rw [sub_add_cancel] at this
      linarith [hP y hy, ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := RealFourSpace),
        show ‖(1 : RealFourSpace →L[ℝ] RealFourSpace)‖ = ‖ContinuousLinearMap.id ℝ RealFourSpace‖ from rfl]
    refine (norm_piLp_le_two_mul_of_card_le_four _ (M := L * (2 / r)) (fun i => ?_) (by positivity) le_rfl).trans ?_
    · simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd.fderiv, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
        ContinuousLinearMap.comp_apply]
      refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (hL _) ?_
      have := (e.coframe x ∘L e y).le_of_opNorm_le_of_le n2
        (show ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ ≤ 1 by simp)
      simp only [T, ContinuousLinearMap.smul_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos r0,
        Frame.basisVector]
      rw [div_eq_inv_mul]
      gcongr
      simpa using this
    · rw [le_div_iff₀ r0]; field_simp; linarith
  · have d0 : 0 < |(e x).det| := abs_pos.2 (he.det_ne_zero hx)
    have hv : ∀ y ∈ S, ‖e.volumeDensity y‖ ≤ 2 / |(e x).det| := fun y hy => by
      have h1 := hη _ (hP y hy)
      have h2 : (e x).det * (e.coframe x ∘L e y).det = (e y).det := by
        have : e x ∘L (e.coframe x ∘L e y) = e y := by ext1 v; simp [he.frame_apply_coframe hx]
        conv_rhs => rw [← this]
        simp only [ContinuousLinearMap.det]
        rw [← LinearMap.det_comp]; rfl
      rw [Real.norm_eq_abs, abs_of_pos (he.volumeDensity_pos (sub hy)), Frame.volumeDensity, ← h2, abs_mul, le_div_iff₀ d0]
      have : 0 < |(e.coframe x ∘L e y).det| := by linarith
      field_simp; linarith
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) cS.measure_lt_top hv
    have h4 : volume.real S = |(e x).det| * ((2 * r) ^ 4 * volume.real (ball (0 : RealFourSpace) 1)) := by
      simp only [S, Measure.real, image_add_left, measure_preimage_add,
        Measure.addHaar_image_continuousLinearMap]
      rw [Measure.addHaar_closedBall _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal d0.le, ENNReal.toReal_ofReal (by positivity)]
      simp [ContinuousLinearMap.det]
    rw [h4] at h3
    refine (le_abs_self _).trans (h3.trans (le_of_eq ?_))
    field_simp; ring

end CutoffDivergenceEnergyBound
end MonopoleEquations
