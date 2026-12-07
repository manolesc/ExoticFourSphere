import MonopoleEquations.WeightedAnalysis.PuncturedPlaneWeightSmoothness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

theorem continuousOn_iteratedFDeriv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {s : Set E} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j g) s :=
  (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs.uniqueDiffOn).congr
    (fun _ hx => (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hs hx).symm)

theorem exists_norm_iteratedFDeriv_le_of_homogeneous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (a : ℤ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ x : E, x ≠ 0 → g (c • x) = (c ^ a) • g x) (j : ℕ) :
    ∃ C, ∀ x : E, x ≠ 0 → ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖x‖ ^ (a - j) := by
  have hO : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hcont := continuousOn_iteratedFDeriv_of_contDiffOn hO hg j
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hcont.mono (fun x hx => by
      rintro (rfl : x = 0); simp at hx))
  refine ⟨max C 0, fun x hx => ?_⟩
  have hc : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hu0 : ‖x‖⁻¹ • x ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  set L : E →L[ℝ] E := ‖x‖⁻¹ • ContinuousLinearMap.id ℝ E with hL
  have hLx : L x = ‖x‖⁻¹ • x := by simp [L]
  have hpre : IsOpen (L ⁻¹' {0}ᶜ) := hO.preimage L.continuous
  have hLx0 : L x ∈ ({0}ᶜ : Set E) := by rw [hLx]; exact hu0
  have hxpre : x ∈ L ⁻¹' {0}ᶜ := hLx0
  have key := L.iteratedFDerivWithin_comp_right hg hO.uniqueDiffOn hpre.uniqueDiffOn hLx0
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hpre hxpre, iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hO hLx0,
    hLx] at key
  have heq : (g ∘ L) =ᶠ[𝓝 x] fun y => (‖x‖⁻¹ ^ a) • g y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    simp only [Function.comp_apply, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    exact hh _ (inv_pos.2 hc) y hy
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' ((hg.contDiffAt (hO.mem_nhds hx)).of_le (by exact_mod_cast le_top))] at key
  have hLn : ‖L‖ ≤ ‖x‖⁻¹ := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, norm_norm]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h2 : ‖(iteratedFDeriv ℝ j g (‖x‖⁻¹ • x)).compContinuousLinearMap (fun _ => L)‖ ≤
      max C 0 * ‖x‖⁻¹ ^ j := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul ((hC _ (by rw [mem_sphere_zero_iff_norm]; exact hu)).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) hLn j) (by positivity) (le_max_right _ _)
  rw [← key, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (inv_pos.2 hc) a)] at h2
  have e : ‖x‖ ^ (a - (j : ℤ)) = (‖x‖⁻¹ ^ a)⁻¹ * ‖x‖⁻¹ ^ j := by
    rw [inv_zpow, inv_inv, inv_pow, zpow_sub₀ hc.ne', zpow_natCast, div_eq_mul_inv]
  rw [e]
  have hp : 0 < ‖x‖⁻¹ ^ a := zpow_pos (inv_pos.2 hc) a
  calc ‖iteratedFDeriv ℝ j g x‖ = (‖x‖⁻¹ ^ a)⁻¹ * (‖x‖⁻¹ ^ a * ‖iteratedFDeriv ℝ j g x‖) := by
        field_simp
    _ ≤ (‖x‖⁻¹ ^ a)⁻¹ * (max C 0 * ‖x‖⁻¹ ^ j) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = max C 0 * ((‖x‖⁻¹ ^ a)⁻¹ * ‖x‖⁻¹ ^ j) := by ring

def prodL2Norm (v : ℝ × ℂ) : ℝ := √(v.1 ^ 2 + ‖v.2‖ ^ 2)

theorem contDiffOn_prodL2Norm : ContDiffOn ℝ ∞ prodL2Norm {0}ᶜ := by
  intro v hv
  have hpos : 0 < v.1 ^ 2 + ‖v.2‖ ^ 2 := by
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext (by simpa using h1) (by simpa using h2))
      have := norm_pos_iff.2 h2; positivity
    · have := lt_of_le_of_ne (sq_nonneg v.1) (Ne.symm (pow_ne_zero 2 h1)); positivity
  have hf : ContDiff ℝ ∞ (fun v : ℝ × ℂ => v.1 ^ 2 + ‖v.2‖ ^ 2) :=
    (contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact (hf.contDiffAt.sqrt hpos.ne').contDiffWithinAt

theorem prodL2Norm_smul (c : ℝ) (hc : 0 < c) (v : ℝ × ℂ) (_ : v ≠ 0) : prodL2Norm (c • v) = c ^ (1 : ℤ) • prodL2Norm v := by
  simp only [prodL2Norm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, zpow_one]
  rw [show (c * v.1) ^ 2 + (c * ‖v.2‖) ^ 2 = c ^ 2 * (v.1 ^ 2 + ‖v.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem sqrt_one_add_norm_sq_eq_prodL2Norm_comp : (fun z : ℂ => √(1 + ‖z‖ ^ 2)) =
    (fun v : ℝ × ℂ => prodL2Norm ((1, 0) + v)) ∘ ContinuousLinearMap.inr ℝ ℝ ℂ := by
  ext z; simp [prodL2Norm]

theorem exists_norm_iteratedFDeriv_sqrt_one_add_norm_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C, ∀ z : ℂ, ‖iteratedFDeriv ℝ j (fun z : ℂ => √(1 + ‖z‖ ^ 2)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_homogeneous prodL2Norm 1 contDiffOn_prodL2Norm prodL2Norm_smul j
  refine ⟨max C 0, fun z => ?_⟩
  set U : Set (ℝ × ℂ) := (fun v => (1, 0) + v) ⁻¹' {0}ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
  have hT : ContDiffOn ℝ ∞ (fun v : ℝ × ℂ => prodL2Norm ((1, 0) + v)) U :=
    contDiffOn_prodL2Norm.comp (contDiff_const.add contDiff_id).contDiffOn (fun v hv => hv)
  have hpre : (ContinuousLinearMap.inr ℝ ℝ ℂ) ⁻¹' U = univ := by
    ext w; simp [U]
  have hz : ContinuousLinearMap.inr ℝ ℝ ℂ z ∈ U := by
    rw [← Set.mem_preimage, hpre]; trivial
  have key := (ContinuousLinearMap.inr ℝ ℝ ℂ).iteratedFDerivWithin_comp_right hT hU.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hz (i := j) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) j hU hz,
    iteratedFDeriv_comp_add_left'] at key
  rw [sqrt_one_add_norm_sq_eq_prodL2Norm_comp, key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hv : (1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z ≠ 0 := hz
  have h1 : 1 ≤ ‖(1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z‖ := by simp [Prod.norm_def]
  have h2 : ‖(1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z‖ ^ ((1 : ℤ) - j) ≤ 1 :=
    zpow_le_one_of_nonpos₀ h1 (by omega)
  have h3 := hC _ hv
  have hP : ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)
  have h4 : ‖iteratedFDeriv ℝ j prodL2Norm ((1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z)‖ ≤ max C 0 := by
    refine h3.trans ?_
    have h5 : 0 ≤ ‖(1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z‖ ^ ((1 : ℤ) - j) := by positivity
    calc C * _ ≤ max C 0 * ‖(1, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ z‖ ^ ((1 : ℤ) - j) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h5
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = max C 0 := mul_one _
  calc _ ≤ max C 0 * 1 := mul_le_mul h4 hP (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
    _ = max C 0 := mul_one _

theorem exists_scaled_iteratedFDeriv_le_of_near_of_far {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f originComplement) (τ : ℂ → ℝ) (hτ : ∀ z ∈ originComplement, 0 ≤ τ z) (c : ℝ) (hc : 0 < c)
    (hτc : ∀ z : ℂ, 1 / 4 ≤ ‖z‖ → ‖z‖ ≤ 2 → c ≤ τ z) (j : ℕ)
    (h0 : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 2 → lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * τ z)
    (h1 : ∃ C, ∀ z : ℂ, 1 < ‖z‖ → lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * τ z) :
    ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * τ z := by
  obtain ⟨C0, hC0⟩ := h0
  obtain ⟨C1, hC1⟩ := h1
  set K := Metric.closedBall (0 : ℂ) 2 ∩ (Metric.ball (0 : ℂ) (1 / 4))ᶜ
  have hK : IsCompact K := (isCompact_closedBall 0 _).inter_right Metric.isOpen_ball.isClosed_compl
  have hKO : K ⊆ originComplement := fun z hz => by
    rintro (rfl : z = 0); exact hz.2 (Metric.mem_ball_self (by norm_num))
  have hcont : ContinuousOn (fun z => lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) K :=
    ((contDiffOn_lengthScale.continuousOn.pow j).mul (continuousOn_iteratedFDeriv_of_contDiffOn isOpen_puncturedPlane hf j).norm).mono hKO
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C0 (max C1 (max M 0 / c)), fun z hz => ?_⟩
  have hτz := hτ z hz
  rcases lt_or_ge ‖z‖ (1 / 2) with h | h
  · exact (hC0 z hz h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτz)
  rcases lt_or_ge 1 ‖z‖ with h' | h'
  · exact (hC1 z h').trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hτz)
  have hzK : z ∈ K := ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
    by rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
  have hv := hM z hzK
  rw [Real.norm_eq_abs] at hv
  have hcz := hτc z (by linarith) (by linarith)
  calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ max M 0 := (le_abs_self _).trans (hv.trans (le_max_left _ _))
    _ = max M 0 / c * c := by field_simp
    _ ≤ max M 0 / c * τ z := mul_le_mul_of_nonneg_left hcz (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hτz

theorem scaledJetNormSq_le_of_forall_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (k : ℕ) (z : ℂ)
    (Bd : ℝ) (h : ∀ j ≤ k, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ Bd) : scaledJetNormSq k f z ≤ (k + 1) * Bd ^ 2 := by
  unfold scaledJetNormSq
  calc ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), Bd ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (by have := lengthScale_pos z; positivity)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = (k + 1) * Bd ^ 2 := by simp

theorem exists_scaledJetNormSq_le_of_scaled_iteratedFDeriv_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (τ : ℂ → ℝ)
    (hτ : ∀ z ∈ originComplement, 0 ≤ τ z)
    (h : ∀ j, ∃ C, ∀ z ∈ originComplement, lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ C * τ z) (k : ℕ) :
    ∃ C, ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * τ z ^ 2 := by
  choose Cf hCf using h
  refine ⟨(k + 1) * (∑ j ∈ Finset.range (k + 1), |Cf j|) ^ 2, fun z hz => ?_⟩
  have := scaledJetNormSq_le_of_forall_le f k z ((∑ j ∈ Finset.range (k + 1), |Cf j|) * τ z) (fun j hj =>
    (hCf j z hz).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Cf j|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))) (hτ z hz)))
  rw [mul_pow, ← mul_assoc] at this; exact this

end PuncturedPlaneRadialProfiles
end MonopoleEquations
