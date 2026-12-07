import MonopoleEquations.RadialAndCylinderGauges.ScaledIteratedFDerivBigO
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledIteratedDerivativeBounds
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {A' : Type} [NormedAddCommGroup A'] [NormedSpace ℝ A']
variable {A'' : Type} [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem puncturedDisc_mono {r r' : ℝ} (h : r' ≤ r) : puncturedDisc r' ⊆ puncturedDisc r :=
  fun _ hz => ⟨ball_subset_ball h hz.1, hz.2⟩

theorem scaledDerivBigONearOrigin_mono_exponent {a a' ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (ha : a' ≤ a) : ScaledDerivBigONearOrigin a' ρ f :=
  ⟨h.1, fun j => scaledIteratedFDerivBigO_mono_exponent ha (h.2 j)⟩

theorem scaledDerivBigONearOrigin_mono_radius {a ρ ρ' : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hρ : ρ' ≤ ρ) : ScaledDerivBigONearOrigin a ρ' f :=
  ⟨h.1.mono (puncturedDisc_mono (by linarith)), fun j => scaledIteratedFDerivBigO_mono_radius hρ (h.2 j)⟩

theorem scaledDerivBigONearOrigin_derivAlongReal {a ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f) :=
  ⟨contDiffOn_derivAlongReal (isOpen_puncturedDisc _) h.1, fun j => scaledIteratedFDerivBigO_derivAlongReal h.1 (h.2 (j + 1))⟩

theorem scaledDerivBigONearOrigin_derivAlongImag {a ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f) :=
  ⟨contDiffOn_derivAlongImag (isOpen_puncturedDisc _) h.1, fun j => scaledIteratedFDerivBigO_derivAlongImag h.1 (h.2 (j + 1))⟩

theorem scaledDerivBigONearOrigin_congr {a ρ : ℝ} {f g : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) (hfg : EqOn f g (puncturedDisc (2 * ρ))) :
    ScaledDerivBigONearOrigin a ρ g :=
  ⟨h.1.congr fun z hz => (hfg hz).symm, fun j => scaledIteratedFDerivBigO_congr hfg (h.2 j)⟩

theorem scaledDerivBigONearOrigin_add {a ρ : ℝ} {f g : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  ⟨hf.1.add hg.1, fun j => scaledIteratedFDerivBigO_add hf.1 hg.1 (hf.2 j) (hg.2 j)⟩

theorem scaledDerivBigONearOrigin_continuousLinearMap {a ρ : ℝ} {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (L : A →L[ℝ] A') :
    ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  ⟨L.contDiff.comp_contDiffOn hf.1, fun j => scaledIteratedFDerivBigO_continuousLinearMap_apply hf.1 L (hf.2 j)⟩

theorem scaledDerivBigONearOrigin_bilinear {a a' ρ : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a' ρ g)
    (B : A →L[ℝ] A' →L[ℝ] A'') : ScaledDerivBigONearOrigin (a + a') ρ fun z => B (f z) (g z) :=
  ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1,
    fun _ => scaledIteratedFDerivBigO_bilinear_apply B hf.1 hg.1 (fun i _ => hf.2 i) (fun i _ => hg.2 i)⟩

theorem scaledDerivBigONearOrigin_prod {a ρ : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => (f z, g z) := by
  have := scaledDerivBigONearOrigin_add (scaledDerivBigONearOrigin_continuousLinearMap hf (ContinuousLinearMap.inl ℝ A A')) (scaledDerivBigONearOrigin_continuousLinearMap hg (ContinuousLinearMap.inr ℝ A A'))
  refine scaledDerivBigONearOrigin_congr this fun z _ => ?_
  simp

theorem exists_norm_le_mul_rpow_of_scaledDerivBigONearOrigin {a ρ : ℝ} {f : ℂ → A} (h : ScaledDerivBigONearOrigin a ρ f) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ C * ‖z‖ ^ a := scaledIteratedFDerivBigO_zero_iff.1 (h.2 0)

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem exists_scaledDerivBound_of_scaledDerivBigONearOrigin {a ρ : ℝ} {f : ℂ → A} (hρ : 0 < ρ) (h : ScaledDerivBigONearOrigin a ρ f) (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (j : ℕ) : ∃ C, ScaledDerivBoundNearOrigin a j C f := by
  obtain ⟨C0, -, hC0⟩ := exists_nonneg_const_of_scaledIteratedFDerivBigO (h.2 j)
  set K : Set ℂ := closedBall 0 1 ∩ {z | ρ ≤ ‖z‖} with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ puncturedPlane := fun z hz => by
    have : ρ ≤ ‖z‖ := hz.2
    intro h0; simp only [Set.mem_singleton_iff] at h0; rw [h0, norm_zero] at this; linarith
  have hcont : ContinuousOn (fun z : ℂ => ‖z‖ ^ j * iteratedFDerivNorm j f z * ‖z‖ ^ (-a)) K := by
    refine (((continuous_norm.pow j).continuousOn).mul ((continuousOn_iteratedFDerivNorm isOpen_puncturedPlane hf j).mono hKO)).mul ?_
    exact continuous_norm.continuousOn.rpow_const fun z hz => Or.inl (norm_ne_zero_iff.2 (hKO hz))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C0 M, fun z hz hr => ?_⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpa : 0 ≤ ‖z‖ ^ a := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_or_gt ‖z‖ ρ with h1 | h1
  · exact (hC0 z hz h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpa)
  · have hzK : z ∈ K := ⟨by simpa using hr, h1.le⟩
    have e : ‖z‖ ^ j * iteratedFDerivNorm j f z = ‖z‖ ^ j * iteratedFDerivNorm j f z * ‖z‖ ^ (-a) * ‖z‖ ^ a := by
      rw [mul_assoc _ (‖z‖ ^ (-a)), ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hpa
    exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hM z hzK : _ ≤ M).trans (le_max_right _ _))

theorem scaledDerivBigONearOrigin_of_scaledDerivBound {a ρ : ℝ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (h : ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f)
    (hρ : ρ ≤ 1) : ScaledDerivBigONearOrigin a ρ f := by
  refine ⟨hf.mono fun z hz => hz.2, fun j => ?_⟩
  obtain ⟨C, hC⟩ := h j
  exact ⟨C, fun z hz hr => hC z hz (hr.trans hρ)⟩

theorem scaledDerivBigONearOrigin_of_norm_le_of_partialDerivs {a ρ : ℝ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (hb : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ C * ‖z‖ ^ a)
    (h1 : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f)) (h2 : ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f)) : ScaledDerivBigONearOrigin a ρ f := by
  refine ⟨hf, fun j => ?_⟩
  cases j with
  | zero => exact scaledIteratedFDerivBigO_zero_iff.2 hb
  | succ j => exact scaledIteratedFDerivBigO_succ_of_derivAlongReal_derivAlongImag hf (h1.2 j) (h2.2 j)

end
end ScaledIteratedDerivativeBounds
end MonopoleEquations
