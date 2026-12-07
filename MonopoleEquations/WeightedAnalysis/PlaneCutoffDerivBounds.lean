import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology
noncomputable section
namespace MonopoleEquations.PlaneCutoffDerivBounds
open MonopoleEquations.PointwiseJetBound

def planeEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def coordEquivNormSq : ℝ≥0∞ := ENNReal.ofReal (‖(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap‖ ^ 2)

theorem coordEquivNormSq_ne_top : coordEquivNormSq ≠ ⊤ := ENNReal.ofReal_ne_top

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem enorm_le_mul_lintegral_enorm_iteratedFDeriv_two (h : ℂ → V) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (x : ℂ) :
    ‖h x‖ₑ ≤ coordEquivNormSq * ∫⁻ y, ‖iteratedFDeriv ℝ 2 h y‖ₑ := by
  have h1 := enorm_le_lintegral_iteratedFDeriv_piLp 2 (h ∘ planeEquivComplex) (hh.comp planeEquivComplex.contDiff)
    (hs.comp_homeomorph planeEquivComplex.toHomeomorph) (planeEquivComplex.symm x)
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at h1
  refine h1.trans (le_of_eq ?_)
  unfold coordEquivNormSq
  congr 1
  have e : ∀ y, ‖iteratedFDeriv ℝ 2 (h ∘ planeEquivComplex) y‖ₑ = ‖iteratedFDeriv ℝ 2 h (planeEquivComplex y)‖ₑ := fun y => by
    rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simp only [e]
  exact planeEquivComplex.measurePreserving.lintegral_comp
    (hh.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).enorm.measurable

theorem enorm_iteratedFDeriv_sq_le_mul_volume_mul_setLIntegral (h : ℂ → V) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (S : Set ℂ)
    (hS : MeasurableSet S) (hsup : tsupport h ⊆ S) (j : ℕ) (x : ℂ) :
    ‖iteratedFDeriv ℝ j h x‖ₑ ^ 2 ≤
      coordEquivNormSq ^ 2 * volume S * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ ^ 2 := by
  have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j h) := hh.iteratedFDeriv_right
    (by rw [← WithTop.coe_natCast, ← WithTop.coe_add]; exact WithTop.coe_le_coe.2 le_top)
  have h1 := enorm_le_mul_lintegral_enorm_iteratedFDeriv_two _ hd (hs.iteratedFDeriv j) x
  have e : ∀ y, ‖iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ j h) y‖ₑ =
      ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ := fun y => by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_iteratedFDeriv, add_comm]
  simp only [e] at h1
  have hc : Continuous (iteratedFDeriv ℝ (j + 2) h) :=
    hh.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
  have e2 : ∫⁻ y, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ =
      ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ := by
    rw [← lintegral_indicator hS]
    congr 1; funext y
    by_cases hy : y ∈ S
    · simp [hy]
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport
        (fun h' => hy (hsup (tsupport_iteratedFDeriv_subset _ h'))), enorm_zero]
  rw [e2] at h1
  calc ‖iteratedFDeriv ℝ j h x‖ₑ ^ 2
      ≤ (coordEquivNormSq * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le h1 2
    _ = coordEquivNormSq ^ 2 * (∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ coordEquivNormSq ^ 2 * (volume S * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ ^ 2) := by
        gcongr; exact sq_setLIntegral_le _ _ _ hc.enorm.measurable.aemeasurable
    _ = _ := (mul_assoc _ _ _).symm
end

theorem exists_contDiff_tsupport_subset_ball_eventually_one : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ ball 0 (1 / 16) ∧ χ =ᶠ[𝓝 0] fun _ => 1 := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_cutoff_eventuallyEq_one (K := {(0 : ℂ)}) (K' := closedBall 0 (1 / 16))
    isCompact_singleton (by rw [interior_closedBall _ (by norm_num)]; simp)
  rw [interior_closedBall _ (by norm_num)] at h3
  exact ⟨χ, h1, h2, h3, h4 0 rfl⟩

def rescaledCutoff (χ : ℂ → ℝ) (z : ℂ) (ℓ : ℝ) (w : ℂ) : ℝ := χ (ℓ⁻¹ • (w - z))

theorem contDiff_rescaledCutoff {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (z : ℂ) (ℓ : ℝ) :
    ContDiff ℝ ∞ (rescaledCutoff χ z ℓ) :=
  hχ.comp ((contDiff_id.sub contDiff_const).const_smul ℓ⁻¹)

theorem tsupport_rescaledCutoff_subset_closedBall {χ : ℂ → ℝ} (hχ : tsupport χ ⊆ ball 0 (1 / 16)) (z : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    tsupport (rescaledCutoff χ z ℓ) ⊆ closedBall z (ℓ / 16) := by
  refine closure_minimal (fun w hw => ?_) isClosed_closedBall
  have h1 : ℓ⁻¹ • (w - z) ∈ ball (0 : ℂ) (1 / 16) := hχ (subset_tsupport _ hw)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ,
    inv_mul_lt_iff₀ hℓ] at h1
  rw [mem_closedBall, dist_eq_norm]
  linarith

theorem rescaledCutoff_eventuallyEq_one {χ : ℂ → ℝ} (hχ : χ =ᶠ[𝓝 0] fun _ => 1) (z : ℂ) (ℓ : ℝ) :
    rescaledCutoff χ z ℓ =ᶠ[𝓝 z] fun _ => 1 := by
  have ht : Tendsto (fun w : ℂ => ℓ⁻¹ • (w - z)) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => ℓ⁻¹ • (w - z)) := by fun_prop
    simpa using hc.tendsto z
  exact hχ.comp_tendsto ht

theorem exists_bound_scaled_norm_iteratedFDeriv_rescaledCutoff {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (i : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ z ℓ, 0 < ℓ → ∀ w, ℓ ^ i * ‖iteratedFDeriv ℝ i (rescaledCutoff χ z ℓ) w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hs.iteratedFDeriv i).exists_bound_of_continuous
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨max M 0, le_max_right _ _, fun z ℓ hℓ w => ?_⟩
  set L : ℂ →L[ℝ] ℂ := ℓ⁻¹ • ContinuousLinearMap.id ℝ ℂ with hL
  have e : rescaledCutoff χ z ℓ = fun w => (χ ∘ L) (w - z) := by funext w; simp [rescaledCutoff, L]
  have hLn : ‖L‖ ≤ ℓ⁻¹ := by
    rw [hL, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ]
    calc ℓ⁻¹ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ ℓ⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.2 hℓ.le)
      _ = ℓ⁻¹ := mul_one _
  rw [e, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hχ _ (by exact_mod_cast le_top)]
  have h1 := (iteratedFDeriv ℝ i χ (L (w - z))).norm_compContinuousLinearMap_le (fun _ => L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ℓ * ‖L‖ ≤ 1 := by
    calc ℓ * ‖L‖ ≤ ℓ * ℓ⁻¹ := mul_le_mul_of_nonneg_left hLn hℓ.le
      _ = 1 := mul_inv_cancel₀ hℓ.ne'
  have h3 : ℓ ^ i * ‖L‖ ^ i ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h2
  calc ℓ ^ i * ‖(iteratedFDeriv ℝ i χ (L (w - z))).compContinuousLinearMap fun _ => L‖
      ≤ ℓ ^ i * (‖iteratedFDeriv ℝ i χ (L (w - z))‖ * ‖L‖ ^ i) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖iteratedFDeriv ℝ i χ (L (w - z))‖ * (ℓ ^ i * ‖L‖ ^ i) := by ring
    _ ≤ max M 0 * 1 := mul_le_mul (le_max_of_le_left (hM _)) h3 (by positivity)
        (le_max_right _ _)
    _ = max M 0 := mul_one _

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem scaled_norm_iteratedFDeriv_rescaledCutoff_smul_le {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (n : ℕ) (M : ℕ → ℝ)
    (hM : ∀ i, ∀ z ℓ, 0 < ℓ → ∀ w, ℓ ^ i * ‖iteratedFDeriv ℝ i (rescaledCutoff χ z ℓ) w‖ ≤ M i)
    (z : ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℂ → W) (s : Set ℂ) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {w : ℂ} (hw : w ∈ s) :
    ℓ ^ n * ‖iteratedFDeriv ℝ n (fun y => rescaledCutoff χ z ℓ y • f y) w‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
        (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖) := by
  have h1 := norm_iteratedFDerivWithin_smul_le ((contDiff_rescaledCutoff hχ z ℓ).contDiffOn (s := s)) hf
    hs.uniqueDiffOn hw (n := n) (by exact_mod_cast le_top)
  have k1 : ∀ m, iteratedFDerivWithin ℝ m (rescaledCutoff χ z ℓ) s w = iteratedFDeriv ℝ m (rescaledCutoff χ z ℓ) w :=
    fun m => iteratedFDerivWithin_of_isOpen m hs hw
  have k2 : ∀ m, iteratedFDerivWithin ℝ m f s w = iteratedFDeriv ℝ m f w :=
    fun m => iteratedFDerivWithin_of_isOpen m hs hw
  have k3 : iteratedFDerivWithin ℝ n (fun y => rescaledCutoff χ z ℓ y • f y) s w =
      iteratedFDeriv ℝ n (fun y => rescaledCutoff χ z ℓ y • f y) w := iteratedFDerivWithin_of_isOpen n hs hw
  simp only [k1, k2, k3] at h1
  calc ℓ ^ n * ‖iteratedFDeriv ℝ n (fun y => rescaledCutoff χ z ℓ y • f y) w‖
      ≤ ℓ ^ n * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (rescaledCutoff χ z ℓ) w‖ * ‖iteratedFDeriv ℝ (n - i) f w‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          (ℓ ^ i * ‖iteratedFDeriv ℝ i (rescaledCutoff χ z ℓ) w‖) *
          (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have e : ℓ ^ n = ℓ ^ i * ℓ ^ (n - i) := by rw [← pow_add]; congr 1; omega
        rw [e]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM i z ℓ hℓ w) (Nat.cast_nonneg _))
          (by positivity)

theorem exists_sq_scaled_norm_iteratedFDeriv_le_integral_ball (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (z : ℂ) (ℓ : ℝ), 0 < ℓ → ∀ f : ℂ → W,
    ContDiffOn ℝ ∞ f (ball z (ℓ / 4)) →
    (ℓ ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤
      C * ∫ w in ball z (ℓ / 8), (∑ i ∈ Finset.range (j + 3), (ℓ ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2) / ℓ ^ 2 := by
  obtain ⟨χ, hχ, hχs, hχt, hχ1⟩ := exists_contDiff_tsupport_subset_ball_eventually_one
  choose M hM0 hM using exists_bound_scaled_norm_iteratedFDeriv_rescaledCutoff hχ hχs
  set n := j + 2 with hn
  set A : ℝ := ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * M i) ^ 2 with hA
  set K : ℝ := ((n + 1 : ℕ) : ℝ) * A with hKdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hA0
  set volBall := volume (ball (0 : ℂ) 1)
  set c' : ℝ := (coordEquivNormSq ^ 2 * volBall).toReal
  have hc' : 0 ≤ c' := ENNReal.toReal_nonneg
  have hfin : coordEquivNormSq ^ 2 * volBall ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top coordEquivNormSq_ne_top) measure_ball_lt_top.ne
  refine ⟨c' * K / 64, by positivity, fun z ℓ hℓ f hf => ?_⟩
  set S := ball z (ℓ / 8) with hS
  set h : ℂ → W := fun y => rescaledCutoff χ z ℓ y • f y with hhdef
  have hsub : S ⊆ ball z (ℓ / 4) := ball_subset_ball (by linarith)
  have hts : tsupport (rescaledCutoff χ z ℓ) ⊆ closedBall z (ℓ / 16) := tsupport_rescaledCutoff_subset_closedBall hχt z hℓ
  have hcb : closedBall z (ℓ / 16) ⊆ S := closedBall_subset_ball (by linarith)
  have hcb' : closedBall z (ℓ / 16) ⊆ ball z (ℓ / 4) := closedBall_subset_ball (by linarith)
  have hh : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ ball z (ℓ / 4)
    · exact (contDiff_rescaledCutoff hχ z ℓ).contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hy))
    · have h0 : rescaledCutoff χ z ℓ =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 (fun h' => hy (hcb' (hts h')))
      refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with x hx
      simp [h, hx]
  have hts' : tsupport h ⊆ closedBall z (ℓ / 16) := (tsupport_smul_subset_left _ _).trans hts
  have hhs : HasCompactSupport h :=
    (isCompact_closedBall z (ℓ / 16)).of_isClosed_subset (isClosed_tsupport h) hts'
  have hfz : iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j h z := by
    have : f =ᶠ[𝓝 z] h := by
      filter_upwards [rescaledCutoff_eventuallyEq_one hχ1 z ℓ] with y hy
      simp [h, hy]
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  have hP := enorm_iteratedFDeriv_sq_le_mul_volume_mul_setLIntegral h hh hhs S measurableSet_ball (hts'.trans hcb) j z
  set G : ℂ → ℝ := fun w => ∑ i ∈ Finset.range (n + 1), (ℓ ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2
    with hGdef
  have hG0 : ∀ w, 0 ≤ G w := fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ w ∈ S, (ℓ ^ n * ‖iteratedFDeriv ℝ n h w‖) ^ 2 ≤ K * G w := by
    intro w hw
    have h1 := scaled_norm_iteratedFDeriv_rescaledCutoff_smul_le hχ n M hM z hℓ f (ball z (ℓ / 4)) isOpen_ball hf (hsub hw)
    have h2 : 0 ≤ ℓ ^ n * ‖iteratedFDeriv ℝ n h w‖ := by positivity
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun i => (n.choose i : ℝ) * M i * (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖))
    rw [Finset.card_range] at h3
    have hrefl : ∑ i ∈ Finset.range (n + 1), (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖) ^ 2 =
        ∑ i ∈ Finset.range (n + 1), (ℓ ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2 := by
      rw [← Finset.sum_range_reflect (fun i => (ℓ ^ i * ‖iteratedFDeriv ℝ i f w‖) ^ 2) (n + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : n + 1 - 1 - i = n - i := by omega
      rw [e]
    calc (ℓ ^ n * ‖iteratedFDeriv ℝ n h w‖) ^ 2
        ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i *
            (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * M i *
            (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖)) ^ 2 := h3
      _ ≤ ((n + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (n + 1), A *
            (ℓ ^ (n - i) * ‖iteratedFDeriv ℝ (n - i) f w‖) ^ 2 := by
          gcongr with i hi
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun i => ((n.choose i : ℝ) * M i) ^ 2) (fun _ _ => sq_nonneg _) hi) (sq_nonneg _)
      _ = K * G w := by rw [← Finset.mul_sum, hrefl, hKdef, hGdef, mul_assoc]
  have hcD : ∀ i, ContinuousOn (fun w => ‖iteratedFDeriv ℝ i f w‖) (ball z (ℓ / 4)) := fun i =>
    ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) isOpen_ball.uniqueDiffOn).congr
      (fun w hw => (iteratedFDerivWithin_of_isOpen i isOpen_ball hw).symm)).norm
  have hGc : ContinuousOn G (ball z (ℓ / 4)) :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_const.mul (hcD i)).pow 2
  have hI : IntegrableOn G S :=
    ((hGc.mono (closedBall_subset_ball (by linarith))).integrableOn_compact
      (isCompact_closedBall z (ℓ / 8))).mono_set ball_subset_closedBall
  have hL : ∫⁻ w in S, ‖iteratedFDeriv ℝ n h w‖ₑ ^ 2 ≤
      ENNReal.ofReal (K / (ℓ ^ n) ^ 2) * ENNReal.ofReal (∫ w in S, G w) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hG0),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := hpt w hw
    rw [mul_pow] at this
    linarith
  have hV : volume S = ENNReal.ofReal ((ℓ / 8) ^ 2) * volBall := by
    rw [hS, Measure.addHaar_ball (μ := volume) z (r := ℓ / 8) (by positivity),
      Complex.finrank_real_complex]
  have hI0 : 0 ≤ ∫ w in S, G w := setIntegral_nonneg measurableSet_ball fun w _ => hG0 w
  have hmain : ENNReal.ofReal (‖iteratedFDeriv ℝ j h z‖ ^ 2) ≤
      ENNReal.ofReal (c' * ((ℓ / 8) ^ 2 * (K / (ℓ ^ n) ^ 2) * ∫ w in S, G w)) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine hP.trans ?_
    rw [hV]
    calc coordEquivNormSq ^ 2 * (ENNReal.ofReal ((ℓ / 8) ^ 2) * volBall) * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 2) h y‖ₑ ^ 2
        ≤ coordEquivNormSq ^ 2 * (ENNReal.ofReal ((ℓ / 8) ^ 2) * volBall) *
            (ENNReal.ofReal (K / (ℓ ^ n) ^ 2) * ENNReal.ofReal (∫ w in S, G w)) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul hc', ENNReal.ofReal_toReal hfin,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
  rw [hfz, integral_div]
  have e : c' * K / 64 * ((∫ w in S, G w) / ℓ ^ 2) =
      (ℓ ^ j) ^ 2 * (c' * ((ℓ / 8) ^ 2 * (K / (ℓ ^ n) ^ 2) * ∫ w in S, G w)) := by
    rw [hn]; field_simp; ring
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left hreal (by positivity)
end

end MonopoleEquations.PlaneCutoffDerivBounds
