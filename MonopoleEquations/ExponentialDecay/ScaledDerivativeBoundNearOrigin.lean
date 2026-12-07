import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeGluing
open PlanarFieldEquations

lemma isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton
lemma mem_puncturedPlane_iff {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := by simp [puncturedPlane]
lemma natCast_le_top (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma contDiffAt_of_contDiffOn_puncturedPlane {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ f z :=
  hf.contDiffAt (isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane_iff.2 hz))

lemma iteratedFDerivWithin_puncturedPlane_eq {z : ℂ} (hz : z ≠ 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (n : ℕ) :
    iteratedFDerivWithin ℝ n f puncturedPlane z = iteratedFDeriv ℝ n f z :=
  iteratedFDerivWithin_of_isOpen n isOpen_puncturedPlane (mem_puncturedPlane_iff.2 hz)

lemma iteratedFDerivNorm_congr_of_eventuallyEq {f f' : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] f') (j : ℕ) : iteratedFDerivNorm j f z = iteratedFDerivNorm j f' z := by
  simp only [iteratedFDerivNorm]; rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

lemma scaledDerivBoundNearOrigin_const_nonneg {a : ℝ} {j : ℕ} {C : ℝ} {f : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f) : 0 ≤ C := by
  have h1 := h 1 one_ne_zero (le_of_eq norm_one)
  rw [norm_one, one_pow, Real.one_rpow, one_mul, mul_one] at h1
  exact le_trans (norm_nonneg _) h1

lemma scaledDerivBoundNearOrigin_mono {a a' : ℝ} {j : ℕ} {C C' : ℝ} {f : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f) (ha : a' ≤ a)
    (hC : C ≤ C') : ScaledDerivBoundNearOrigin a' j C' f := by
  intro z hz h1
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  calc _ ≤ C * ‖z‖ ^ a := h z hz h1
    _ ≤ C * ‖z‖ ^ a' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr h1 ha)
        (scaledDerivBoundNearOrigin_const_nonneg h)
    _ ≤ C' * ‖z‖ ^ a' := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)

lemma scaledDerivBoundNearOrigin_congr {a : ℝ} {j : ℕ} {C : ℝ} {f f' : ℂ → A} (h : ScaledDerivBoundNearOrigin a j C f)
    (heq : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → f =ᶠ[𝓝 z] f') : ScaledDerivBoundNearOrigin a j C f' := by
  intro z hz h1
  rw [← iteratedFDerivNorm_congr_of_eventuallyEq (heq z hz h1) j]; exact h z hz h1

lemma scaledDerivBoundNearOrigin_add {a : ℝ} {j : ℕ} {C C' : ℝ} {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hg : ContDiffOn ℝ ∞ g puncturedPlane) (h1 : ScaledDerivBoundNearOrigin a j C f) (h2 : ScaledDerivBoundNearOrigin a j C' g) :
    ScaledDerivBoundNearOrigin a j (C + C') (fun z => f z + g z) := by
  intro z hz hz1
  have e : iteratedFDeriv ℝ j (f + g) z = iteratedFDeriv ℝ j f z + iteratedFDeriv ℝ j g z :=
    iteratedFDeriv_add_apply ((contDiffAt_of_contDiffOn_puncturedPlane hf hz).of_le (natCast_le_top j)) ((contDiffAt_of_contDiffOn_puncturedPlane hg hz).of_le (natCast_le_top j))
  have hn : iteratedFDerivNorm j (fun z => f z + g z) z ≤ iteratedFDerivNorm j f z + iteratedFDerivNorm j g z := by
    show ‖iteratedFDeriv ℝ j (f + g) z‖ ≤ _
    rw [e]; exact norm_add_le _ _
  have := h1 z hz hz1
  have := h2 z hz hz1
  have hp : 0 ≤ ‖z‖ ^ j := by positivity
  nlinarith

lemma scaledDerivBoundNearOrigin_continuousLinearMap_comp {a : ℝ} {j : ℕ} {C : ℝ} {f : ℂ → A} (L : A →L[ℝ] B) (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (h : ScaledDerivBoundNearOrigin a j C f) : ScaledDerivBoundNearOrigin a j (‖L‖ * C) (fun z => L (f z)) := by
  intro z hz hz1
  have hn : iteratedFDerivNorm j (fun z => L (f z)) z ≤ ‖L‖ * iteratedFDerivNorm j f z :=
    L.norm_iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_puncturedPlane hf hz) (natCast_le_top j)
  have := h z hz hz1
  have hp : 0 ≤ ‖z‖ ^ j := by positivity
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  calc ‖z‖ ^ j * iteratedFDerivNorm j (fun z => L (f z)) z ≤ ‖z‖ ^ j * (‖L‖ * iteratedFDerivNorm j f z) :=
        mul_le_mul_of_nonneg_left hn hp
    _ = ‖L‖ * (‖z‖ ^ j * iteratedFDerivNorm j f z) := by ring
    _ ≤ ‖L‖ * (C * ‖z‖ ^ a) := mul_le_mul_of_nonneg_left this hL
    _ = _ := by ring

lemma scaledDerivBoundNearOrigin_fderiv_apply {a : ℝ} {j : ℕ} {C : ℝ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (v : ℂ)
    (h : ScaledDerivBoundNearOrigin a (j + 1) C f) : ScaledDerivBoundNearOrigin (a - 1) j (‖v‖ * C) (fun z => fderiv ℝ f z v) := by
  intro z hz hz1
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen isOpen_puncturedPlane (m := ∞) (by simp)).contDiffAt
      (isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane_iff.2 hz)))
  have hn : iteratedFDerivNorm j (fun z => fderiv ℝ f z v) z ≤ ‖v‖ * iteratedFDerivNorm (j + 1) f z := by
    have := norm_iteratedFDeriv_clm_apply_const (c := v) hd (natCast_le_top j)
    simp only [iteratedFDerivNorm]; rwa [norm_iteratedFDeriv_fderiv] at this
  have := h z hz hz1
  have hv : 0 ≤ ‖v‖ := norm_nonneg _
  have e1 : ‖z‖ ^ (j + 1) = ‖z‖ ^ j * ‖z‖ := pow_succ _ _
  have e2 : ‖z‖ ^ (a - 1) = ‖z‖ ^ a / ‖z‖ := Real.rpow_sub_one hr.ne' a
  rw [e2]
  have hp : 0 ≤ ‖z‖ ^ j := by positivity
  have key : ‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z ≤ C * ‖z‖ ^ a / ‖z‖ := by
    rw [le_div_iff₀ hr]; rw [e1] at this; linarith
  calc ‖z‖ ^ j * iteratedFDerivNorm j (fun z => fderiv ℝ f z v) z ≤ ‖z‖ ^ j * (‖v‖ * iteratedFDerivNorm (j + 1) f z) :=
        mul_le_mul_of_nonneg_left hn hp
    _ = ‖v‖ * (‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z) := by ring
    _ ≤ ‖v‖ * (C * ‖z‖ ^ a / ‖z‖) := mul_le_mul_of_nonneg_left key hv
    _ = _ := by ring
end

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma scaledDerivBoundNearOrigin_smul_sum_choose {p q : ℝ} {u : ℂ → ℝ} {F : ℂ → A} (hu : ContDiffOn ℝ ∞ u puncturedPlane)
    (hF : ContDiffOn ℝ ∞ F puncturedPlane) (K C : ℕ → ℝ) (hK : ∀ i, ScaledDerivBoundNearOrigin p i (K i) u) (hC : ∀ i, ScaledDerivBoundNearOrigin q i (C i) F)
    (j : ℕ) : ScaledDerivBoundNearOrigin (p + q) j (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * K i * C (j - i))
      (fun z => u z • F z) := by
  intro z hz hz1
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb := norm_iteratedFDerivWithin_smul_le hu hF isOpen_puncturedPlane.uniqueDiffOn (mem_puncturedPlane_iff.2 hz) (natCast_le_top j)
  simp only [iteratedFDerivWithin_puncturedPlane_eq hz] at hb
  have hp : 0 ≤ ‖z‖ ^ j := by positivity
  rw [Real.rpow_add hr, Finset.sum_mul]
  calc ‖z‖ ^ j * iteratedFDerivNorm j (fun z => u z • F z) z
      ≤ ‖z‖ ^ j * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedFDerivNorm i u z * iteratedFDerivNorm (j - i) F z :=
        mul_le_mul_of_nonneg_left hb hp
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (‖z‖ ^ i * iteratedFDerivNorm i u z) *
          (‖z‖ ^ (j - i) * iteratedFDerivNorm (j - i) F z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : ‖z‖ ^ j = ‖z‖ ^ i * ‖z‖ ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
        rw [this]; ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * K i * C (j - i) * (‖z‖ ^ p * ‖z‖ ^ q) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hK i z hz hz1
        have h2 := hC (j - i) z hz hz1
        have a1 : 0 ≤ ‖z‖ ^ i * iteratedFDerivNorm i u z := by positivity
        have a2 : 0 ≤ ‖z‖ ^ (j - i) * iteratedFDerivNorm (j - i) F z := by positivity
        have c0 : (0 : ℝ) ≤ j.choose i := by positivity
        have k0 : 0 ≤ K i * ‖z‖ ^ p := le_trans a1 h1
        calc (j.choose i : ℝ) * (‖z‖ ^ i * iteratedFDerivNorm i u z) * (‖z‖ ^ (j - i) * iteratedFDerivNorm (j - i) F z)
            ≤ (j.choose i : ℝ) * (K i * ‖z‖ ^ p) * (C (j - i) * ‖z‖ ^ q) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h1 c0) h2 a2
              exact mul_nonneg c0 k0
          _ = _ := by ring

lemma exists_upper_bound_on_annulus {f : ℂ → ℝ} (hf : ContinuousOn f puncturedPlane) (a b : ℝ) (ha : 0 < a) :
    ∃ B, 0 ≤ B ∧ ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → f z ≤ B := by
  have hK : IsCompact (closedBall (0 : ℂ) b ∩ (ball (0 : ℂ) a)ᶜ) :=
    (isCompact_closedBall 0 b).inter_right isOpen_ball.isClosed_compl
  have hsub : closedBall (0 : ℂ) b ∩ (ball (0 : ℂ) a)ᶜ ⊆ puncturedPlane := by
    intro z hz
    rw [mem_puncturedPlane_iff]; intro h0; subst h0
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_ball, dist_self] at hz
    exact hz.2 ha
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨max B 0, le_max_right _ _, fun z h1 h2 => ?_⟩
  have hm : z ∈ closedBall (0 : ℂ) b ∩ (ball (0 : ℂ) a)ᶜ := by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right]
    exact ⟨h2, not_lt.2 h1⟩
  exact le_trans (le_abs_self _) (le_trans (hB z hm) (le_max_left _ _))

lemma continuousOn_iteratedFDerivNorm {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (j : ℕ) : ContinuousOn (iteratedFDerivNorm j f) puncturedPlane := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (natCast_le_top j) isOpen_puncturedPlane.uniqueDiffOn
  have h2 : ContinuousOn (iteratedFDeriv ℝ j f) puncturedPlane :=
    h.congr fun z hz => (iteratedFDerivWithin_puncturedPlane_eq (mem_puncturedPlane_iff.1 hz) f j).symm
  exact h2.norm

lemma scaledDerivBoundNearOrigin_of_eqOn_ball {a : ℝ} {f f' : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (ρ : ℝ) (hρ : 0 < ρ)
    (heq : ∀ z : ℂ, ‖z‖ < ρ → f z = f' z) (h' : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f') : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f := by
  intro j
  obtain ⟨C1, hC1⟩ := h' j
  obtain ⟨B, hB0, hB⟩ := exists_upper_bound_on_annulus (continuousOn_iteratedFDerivNorm hf j) ρ 1 hρ
  set m := min (ρ ^ a) 1
  have hm : 0 < m := lt_min (Real.rpow_pos_of_pos hρ a) one_pos
  refine ⟨max C1 (B / m), fun z hz hz1 => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hra : 0 < ‖z‖ ^ a := Real.rpow_pos_of_pos hr a
  rcases lt_or_ge ‖z‖ ρ with hlt | hge
  · have hev : f' =ᶠ[𝓝 z] f := by
      have : ∀ᶠ x in 𝓝 z, ‖x‖ < ρ := (continuous_norm.tendsto z).eventually (gt_mem_nhds hlt)
      exact this.mono fun x hx => (heq x hx).symm
    rw [← iteratedFDerivNorm_congr_of_eventuallyEq hev j]
    exact le_trans (hC1 z hz hz1) (mul_le_mul_of_nonneg_right (le_max_left _ _) hra.le)
  · have hmle : m ≤ ‖z‖ ^ a := by
      rcases le_or_gt 0 a with ha | ha
      · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow hρ.le hge ha)
      · exact le_trans (min_le_right _ _) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hz1 ha.le)
    have h1 : ‖z‖ ^ j ≤ 1 := pow_le_one₀ hr.le hz1
    have h2 := hB z hge hz1
    have h3 : ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ B := by
      calc _ ≤ 1 * iteratedFDerivNorm j f z := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ B := by linarith
    calc _ ≤ B := h3
      _ = B / m * m := by field_simp
      _ ≤ max C1 (B / m) * ‖z‖ ^ a := mul_le_mul (le_max_right _ _) hmle hm.le
          (le_trans (div_nonneg hB0 hm.le) (le_max_right _ _))
end
end GaugeGluing
end MonopoleEquations
