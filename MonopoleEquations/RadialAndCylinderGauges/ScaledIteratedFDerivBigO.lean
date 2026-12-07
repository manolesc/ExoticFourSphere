import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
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

def ScaledIteratedFDerivBigO (a ρ : ℝ) (j : ℕ) (f : ℂ → A) : Prop :=
  ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ C * ‖z‖ ^ a

lemma natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem isOpen_puncturedDisc (r : ℝ) : IsOpen (puncturedDisc r) := isOpen_ball.sdiff isClosed_singleton

theorem mem_puncturedDisc_two_mul {ρ : ℝ} {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ ≤ ρ) : z ∈ puncturedDisc (2 * ρ) := by
  refine ⟨?_, hz⟩
  have : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [mem_ball, dist_zero_right]; linarith

theorem iteratedFDerivNorm_eq_norm_iteratedFDerivWithin {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (j : ℕ) (f : ℂ → A) :
    iteratedFDerivNorm j f z = ‖iteratedFDerivWithin ℝ j f U z‖ := by
  rw [iteratedFDerivWithin_of_isOpen j hU hz]

theorem contDiffOn_fderiv_apply {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

theorem contDiffOn_derivAlongReal {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongReal f) U := contDiffOn_fderiv_apply hU hf 1

theorem contDiffOn_derivAlongImag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongImag f) U := contDiffOn_fderiv_apply hU hf Complex.I

theorem continuousOn_iteratedFDerivNorm {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDerivNorm j f) U :=
  ((hf.continuousOn_iteratedFDerivWithin (natCast_le_top j) hU.uniqueDiffOn).congr
    (fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm)).norm

theorem iteratedFDerivNorm_congr {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → A} (h : EqOn f g U) {z : ℂ} (hz : z ∈ U)
    (j : ℕ) : iteratedFDerivNorm j f z = iteratedFDerivNorm j g z := by
  rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hz, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hz, iteratedFDerivWithin_congr h.symm hz]

theorem iteratedFDerivNorm_fderiv_apply_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ}
    (hz : z ∈ U) (j : ℕ) (v : ℂ) : iteratedFDerivNorm j (fun y => fderiv ℝ f y v) z ≤ ‖v‖ * iteratedFDerivNorm (j + 1) f z := by
  have h1 := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2
  show ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f z‖
  rw [← iteratedFDerivWithin_of_isOpen (f := fun y => fderiv ℝ f y v) j hU hz,
    ← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen (f := fderiv ℝ f) j hU hz]
  exact norm_iteratedFDerivWithin_clm_apply_const (h1 z hz) hU.uniqueDiffOn hz (natCast_le_top j)

def reSmulRightCLM : A →L[ℝ] (ℂ →L[ℝ] A) := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM
def imSmulRightCLM : A →L[ℝ] (ℂ →L[ℝ] A) := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM

theorem fderiv_eq_reSmulRightCLM_add_imSmulRightCLM (f : ℂ → A) : fderiv ℝ f = fun y => (reSmulRightCLM : A →L[ℝ] _) (derivAlongReal f y) + imSmulRightCLM (derivAlongImag f y) := by
  funext y; ext v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im v).symm
  simp only [reSmulRightCLM, imSmulRightCLM, derivAlongReal, derivAlongImag, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

theorem iteratedFDerivNorm_succ_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) {z : ℂ}
    (hz : z ∈ U) (j : ℕ) :
    iteratedFDerivNorm (j + 1) f z ≤ (‖(reSmulRightCLM : A →L[ℝ] _)‖ + ‖(imSmulRightCLM : A →L[ℝ] _)‖) * (iteratedFDerivNorm j (derivAlongReal f) z + iteratedFDerivNorm j (derivAlongImag f) z) := by
  have h1 := contDiffOn_derivAlongReal hU hf
  have h2 := contDiffOn_derivAlongImag hU hf
  show ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ _ * (‖iteratedFDeriv ℝ j (derivAlongReal f) z‖ + ‖iteratedFDeriv ℝ j (derivAlongImag f) z‖)
  rw [← norm_iteratedFDeriv_fderiv, fderiv_eq_reSmulRightCLM_add_imSmulRightCLM,
    ← iteratedFDerivWithin_of_isOpen (f := fun y => (reSmulRightCLM : A →L[ℝ] _) (derivAlongReal f y) + imSmulRightCLM (derivAlongImag f y)) j hU hz,
    ← iteratedFDerivWithin_of_isOpen (f := derivAlongReal f) j hU hz, ← iteratedFDerivWithin_of_isOpen (f := derivAlongImag f) j hU hz]
  have e : (fun y => (reSmulRightCLM : A →L[ℝ] _) (derivAlongReal f y) + imSmulRightCLM (derivAlongImag f y)) = (reSmulRightCLM ∘ derivAlongReal f) + (imSmulRightCLM ∘ derivAlongImag f) := rfl
  have k1 : ContDiffOn ℝ ∞ ((reSmulRightCLM : A →L[ℝ] _) ∘ derivAlongReal f) U := reSmulRightCLM.contDiff.comp_contDiffOn h1
  have k2 : ContDiffOn ℝ ∞ ((imSmulRightCLM : A →L[ℝ] _) ∘ derivAlongImag f) U := imSmulRightCLM.contDiff.comp_contDiffOn h2
  rw [e, iteratedFDerivWithin_add_apply ((k1 z hz).of_le (natCast_le_top j)) ((k2 z hz).of_le (natCast_le_top j))
    hU.uniqueDiffOn hz]
  refine (norm_add_le _ _).trans ?_
  have b1 := (reSmulRightCLM : A →L[ℝ] _).norm_iteratedFDerivWithin_comp_left (h1 z hz) hU.uniqueDiffOn hz (natCast_le_top j)
  have b2 := (imSmulRightCLM : A →L[ℝ] _).norm_iteratedFDerivWithin_comp_left (h2 z hz) hU.uniqueDiffOn hz (natCast_le_top j)
  have n1 := norm_nonneg (reSmulRightCLM : A →L[ℝ] _)
  have n2 := norm_nonneg (imSmulRightCLM : A →L[ℝ] _)
  have n3 := norm_nonneg (iteratedFDerivWithin ℝ j (derivAlongReal f) U z)
  have n4 := norm_nonneg (iteratedFDerivWithin ℝ j (derivAlongImag f) U z)
  nlinarith

theorem exists_iteratedFDerivNorm_le_of_isCompact {U K : Set ℂ} (hU : IsOpen U) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (j : ℕ) : ∃ M, ∀ z ∈ K, iteratedFDerivNorm j f z ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_iteratedFDerivNorm hU hf j).mono hKU)
  exact ⟨M, fun z hz => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)⟩

theorem scaledIteratedFDerivBigO_zero_iff {a ρ : ℝ} {f : ℂ → A} :
    ScaledIteratedFDerivBigO a ρ 0 f ↔ ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ C * ‖z‖ ^ a := by
  simp only [ScaledIteratedFDerivBigO, pow_zero, one_mul, iteratedFDerivNorm, norm_iteratedFDeriv_zero]

theorem exists_nonneg_const_of_scaledIteratedFDerivBigO {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (h : ScaledIteratedFDerivBigO a ρ j f) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ C * ‖z‖ ^ a := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun z hz hr => (hC z hz hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem scaledIteratedFDerivBigO_congr {a ρ : ℝ} {j : ℕ} {f g : ℂ → A} (h : EqOn f g (puncturedDisc (2 * ρ))) (hf : ScaledIteratedFDerivBigO a ρ j f) :
    ScaledIteratedFDerivBigO a ρ j g := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun z hz hr => ?_⟩
  rw [← iteratedFDerivNorm_congr (isOpen_puncturedDisc _) h (mem_puncturedDisc_two_mul hz hr)]; exact hC z hz hr

theorem scaledIteratedFDerivBigO_mono_radius {a ρ ρ' : ℝ} {j : ℕ} {f : ℂ → A} (hρ : ρ' ≤ ρ) (hf : ScaledIteratedFDerivBigO a ρ j f) : ScaledIteratedFDerivBigO a ρ' j f := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun z hz hr => hC z hz (hr.trans hρ)⟩

theorem scaledIteratedFDerivBigO_mono_exponent {a a' ρ : ℝ} {j : ℕ} {f : ℂ → A} (ha : a' ≤ a) (hf : ScaledIteratedFDerivBigO a ρ j f) : ScaledIteratedFDerivBigO a' ρ j f := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_const_of_scaledIteratedFDerivBigO hf
  refine ⟨C * ρ ^ (a - a'), fun z hz hr => (hC z hz hr).trans ?_⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e : ‖z‖ ^ a = ‖z‖ ^ (a - a') * ‖z‖ ^ a' := by rw [← Real.rpow_add hp]; ring_nf
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.rpow_le_rpow (norm_nonneg _) hr (by linarith)

theorem rpow_eq_mul_rpow_sub_one {r : ℝ} (hp : 0 < r) (a : ℝ) : r ^ a = r * r ^ (a - 1) := by
  rw [Real.rpow_sub_one hp.ne']; field_simp

theorem scaledIteratedFDerivBigO_fderiv_apply {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ))) (v : ℂ)
    (h : ScaledIteratedFDerivBigO a ρ (j + 1) f) : ScaledIteratedFDerivBigO (a - 1) ρ j (fun y => fderiv ℝ f y v) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖v‖ * C, fun z hz hr => ?_⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := iteratedFDerivNorm_fderiv_apply_le (isOpen_puncturedDisc _) hf (mem_puncturedDisc_two_mul hz hr) j v
  have h2 := hC z hz hr
  rw [rpow_eq_mul_rpow_sub_one hp a, pow_succ] at h2
  have h3 : ‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z ≤ C * ‖z‖ ^ (a - 1) := by
    have : ‖z‖ * (‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z) ≤ ‖z‖ * (C * ‖z‖ ^ (a - 1)) := by
      rw [show ‖z‖ * (‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z) = ‖z‖ ^ j * ‖z‖ * iteratedFDerivNorm (j + 1) f z by ring,
        show ‖z‖ * (C * ‖z‖ ^ (a - 1)) = C * (‖z‖ * ‖z‖ ^ (a - 1)) by ring]
      exact h2
    exact le_of_mul_le_mul_left this hp
  calc ‖z‖ ^ j * iteratedFDerivNorm j (fun y => fderiv ℝ f y v) z ≤ ‖z‖ ^ j * (‖v‖ * iteratedFDerivNorm (j + 1) f z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖v‖ * (‖z‖ ^ j * iteratedFDerivNorm (j + 1) f z) := by ring
    _ ≤ ‖v‖ * (C * ‖z‖ ^ (a - 1)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring

theorem scaledIteratedFDerivBigO_derivAlongReal {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (h : ScaledIteratedFDerivBigO a ρ (j + 1) f) : ScaledIteratedFDerivBigO (a - 1) ρ j (derivAlongReal f) := scaledIteratedFDerivBigO_fderiv_apply hf 1 h

theorem scaledIteratedFDerivBigO_derivAlongImag {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (h : ScaledIteratedFDerivBigO a ρ (j + 1) f) : ScaledIteratedFDerivBigO (a - 1) ρ j (derivAlongImag f) := scaledIteratedFDerivBigO_fderiv_apply hf Complex.I h

theorem scaledIteratedFDerivBigO_succ_of_derivAlongReal_derivAlongImag {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (h1 : ScaledIteratedFDerivBigO (a - 1) ρ j (derivAlongReal f)) (h2 : ScaledIteratedFDerivBigO (a - 1) ρ j (derivAlongImag f)) : ScaledIteratedFDerivBigO a ρ (j + 1) f := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ puncturedDisc (2 * ρ),
      iteratedFDerivNorm (j + 1) f z ≤ K * (iteratedFDerivNorm j (derivAlongReal f) z + iteratedFDerivNorm j (derivAlongImag f) z) :=
    ⟨_, by positivity, fun z hz => iteratedFDerivNorm_succ_le (isOpen_puncturedDisc _) hf hz j⟩
  refine ⟨K * (C1 + C2), fun z hz hr => ?_⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have a1 := hC1 z hz hr
  have a2 := hC2 z hz hr
  calc ‖z‖ ^ (j + 1) * iteratedFDerivNorm (j + 1) f z ≤ ‖z‖ ^ (j + 1) * (K * (iteratedFDerivNorm j (derivAlongReal f) z + iteratedFDerivNorm j (derivAlongImag f) z)) :=
        mul_le_mul_of_nonneg_left (hK z (mem_puncturedDisc_two_mul hz hr)) (by positivity)
    _ = K * ‖z‖ * (‖z‖ ^ j * iteratedFDerivNorm j (derivAlongReal f) z + ‖z‖ ^ j * iteratedFDerivNorm j (derivAlongImag f) z) := by ring
    _ ≤ K * ‖z‖ * (C1 * ‖z‖ ^ (a - 1) + C2 * ‖z‖ ^ (a - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
    _ = K * (C1 + C2) * ‖z‖ ^ a := by rw [rpow_eq_mul_rpow_sub_one hp a]; ring

theorem scaledIteratedFDerivBigO_add {a ρ : ℝ} {j : ℕ} {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (hg : ContDiffOn ℝ ∞ g (puncturedDisc (2 * ρ))) (h1 : ScaledIteratedFDerivBigO a ρ j f) (h2 : ScaledIteratedFDerivBigO a ρ j g) :
    ScaledIteratedFDerivBigO a ρ j (fun z => f z + g z) := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨C1 + C2, fun z hz hr => ?_⟩
  have hU := isOpen_puncturedDisc (2 * ρ)
  have hm := mem_puncturedDisc_two_mul hz hr
  have e : iteratedFDerivNorm j (fun z => f z + g z) z ≤ iteratedFDerivNorm j f z + iteratedFDerivNorm j g z := by
    rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm,
      show (fun z => f z + g z) = f + g from rfl,
      iteratedFDerivWithin_add_apply ((hf z hm).of_le (natCast_le_top j)) ((hg z hm).of_le (natCast_le_top j))
        hU.uniqueDiffOn hm]
    exact norm_add_le _ _
  calc _ ≤ ‖z‖ ^ j * (iteratedFDerivNorm j f z + iteratedFDerivNorm j g z) := mul_le_mul_of_nonneg_left e (by positivity)
    _ ≤ C1 * ‖z‖ ^ a + C2 * ‖z‖ ^ a := by rw [mul_add]; exact add_le_add (hC1 z hz hr) (hC2 z hz hr)
    _ = _ := by ring

theorem scaledIteratedFDerivBigO_continuousLinearMap_apply {a ρ : ℝ} {j : ℕ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)))
    (L : A →L[ℝ] A') (h : ScaledIteratedFDerivBigO a ρ j f) : ScaledIteratedFDerivBigO a ρ j (fun z => L (f z)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖L‖ * C, fun z hz hr => ?_⟩
  have hU := isOpen_puncturedDisc (2 * ρ)
  have hm := mem_puncturedDisc_two_mul hz hr
  have e : iteratedFDerivNorm j (fun z => L (f z)) z ≤ ‖L‖ * iteratedFDerivNorm j f z := by
    rw [iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm, iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm]
    exact L.norm_iteratedFDerivWithin_comp_left (hf z hm) hU.uniqueDiffOn hm (natCast_le_top j)
  calc _ ≤ ‖z‖ ^ j * (‖L‖ * iteratedFDerivNorm j f z) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = ‖L‖ * (‖z‖ ^ j * iteratedFDerivNorm j f z) := by ring
    _ ≤ ‖L‖ * (C * ‖z‖ ^ a) := mul_le_mul_of_nonneg_left (hC z hz hr) (norm_nonneg _)
    _ = _ := by ring

theorem scaledIteratedFDerivBigO_bilinear_apply {a a' ρ : ℝ} {n : ℕ} {f : ℂ → A} {g : ℂ → A'} (B : A →L[ℝ] A' →L[ℝ] A'')
    (hf : ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ))) (hg : ContDiffOn ℝ ∞ g (puncturedDisc (2 * ρ)))
    (h1 : ∀ i ≤ n, ScaledIteratedFDerivBigO a ρ i f) (h2 : ∀ i ≤ n, ScaledIteratedFDerivBigO a' ρ i g) :
    ScaledIteratedFDerivBigO (a + a') ρ n (fun z => B (f z) (g z)) := by
  choose! C1 hC10 hC1 using fun i hi => exists_nonneg_const_of_scaledIteratedFDerivBigO (h1 i hi)
  choose! C2 hC20 hC2 using fun i hi => exists_nonneg_const_of_scaledIteratedFDerivBigO (h2 i hi)
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C1 i * C2 (n - i), fun z hz hr => ?_⟩
  have hU := isOpen_puncturedDisc (2 * ρ)
  have hm := mem_puncturedDisc_two_mul hz hr
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hm (natCast_le_top n)
  simp only [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU hm] at e
  calc ‖z‖ ^ n * iteratedFDerivNorm n (fun z => B (f z) (g z)) z
        ≤ ‖z‖ ^ n * (‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i f z * iteratedFDerivNorm (n - i) g z) :=
        mul_le_mul_of_nonneg_left e (by positivity)
    _ = ‖B‖ * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (‖z‖ ^ i * iteratedFDerivNorm i f z) * (‖z‖ ^ (n - i) * iteratedFDerivNorm (n - i) g z) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [show ‖z‖ ^ n = ‖z‖ ^ i * ‖z‖ ^ (n - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (C1 i * ‖z‖ ^ a) * (C2 (n - i) * ‖z‖ ^ a') := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg _)
        have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have c1 := hC10 i hi'
        have c2 := hC20 (n - i) (Nat.sub_le n i)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hC1 i hi' z hz hr) (Nat.cast_nonneg _))
          (hC2 (n - i) (Nat.sub_le n i) z hz hr) (by positivity) (by positivity)
    _ = (‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C1 i * C2 (n - i)) * ‖z‖ ^ (a + a') := by
        rw [Real.rpow_add hp, mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring

end
end ScaledIteratedDerivativeBounds
end MonopoleEquations
