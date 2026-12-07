import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties
import Mathlib.Topology.MetricSpace.Contracting

open scoped Manifold ContDiff Topology
open Set Metric Filter Function

namespace FourManifoldQuotient

namespace ContractiveShear

theorem shear_injective (G : ℂ → ℂ → ℂ) (z : ℂ)
    (hG : ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖)
    (a b : ℂ) (h : G z a = G z b) : a = b := by
  have h1 : (G z a - a) - (G z b - b) = b - a := by rw [h]; ring
  have h2 := hG a b
  rw [h1, norm_sub_rev] at h2
  have h4 : ‖a - b‖ = 0 := by linarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

theorem shear_surjective (G : ℂ → ℂ → ℂ) (z : ℂ)
    (hG : ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖)
    (c : ℂ) : ∃ w, G z w = c := by
  let K : NNReal := 1 / 2
  have hK : K < 1 := by rw [← NNReal.coe_lt_coe]; norm_num [K]
  let f : ℂ → ℂ := fun w => c - (G z w - w)
  have hf : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    rw [show f a - f b = (G z b - b) - (G z a - a) by simp only [f]; ring]
    calc ‖(G z b - b) - (G z a - a)‖ ≤ 1 / 2 * ‖b - a‖ := hG b a
      _ = (K : ℝ) * ‖a - b‖ := by rw [norm_sub_rev]; simp [K]
  refine ⟨ContractingWith.fixedPoint f hf, ?_⟩
  have := hf.fixedPoint_isFixedPt
  simp only [IsFixedPt, f] at this
  linear_combination -this

noncomputable def shearInverse (G : ℂ → ℂ → ℂ) (p : ComplexTwoSpace) : ℂ := Classical.epsilon fun w => G p.1 w = p.2

theorem apply_shearInverse (G : ℂ → ℂ → ℂ) (z c : ℂ)
    (hG : ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖) :
    G z (shearInverse G (z, c)) = c :=
  Classical.epsilon_spec (p := fun w => G z w = c) (shear_surjective G z hG c)

theorem shearInverse_eq_of_apply_eq (G : ℂ → ℂ → ℂ) (z c w : ℂ)
    (hG : ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖)
    (h : G z w = c) : shearInverse G (z, c) = w :=
  shear_injective G z hG _ _ ((apply_shearInverse G z c hG).trans h.symm)

theorem exists_contDiffAt_rightInverse_of_injective_fderiv (φ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) (hφ : ContDiffAt ℝ ∞ φ p) (hinj : Injective (fderiv ℝ φ p)) :
    ∃ h : ComplexTwoSpace → ComplexTwoSpace, ContDiffAt ℝ ∞ h (φ p) ∧ ∀ᶠ y in 𝓝 (φ p), φ (h y) = y := by
  have hs := LinearMap.injective_iff_surjective (f := (fderiv ℝ φ p : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace)).mp hinj
  let e0 : ComplexTwoSpace ≃L[ℝ] ComplexTwoSpace :=
    (LinearEquiv.ofBijective (fderiv ℝ φ p : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) ⟨hinj, hs⟩).toContinuousLinearEquiv
  have he0 : (e0 : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) = fderiv ℝ φ p := ContinuousLinearMap.ext fun _ => rfl
  have hd : HasFDerivAt φ (e0 : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) p := by
    rw [he0]; exact (hφ.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hφ.localInverse hd (by simp), hφ.to_localInverse hd (by simp),
    (hφ.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse⟩

theorem injective_fderiv_shear (G : ℂ → ℂ → ℂ) (p : ComplexTwoSpace)
    (hs : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => G q.1 q.2) p)
    (hG : ∀ w w', ‖(G p.1 w - w) - (G p.1 w' - w')‖ ≤ 1 / 2 * ‖w - w'‖) :
    Injective (fderiv ℝ (fun q : ComplexTwoSpace => (q.1, G q.1 q.2)) p) := by
  set Gp : ComplexTwoSpace → ℂ := fun q => G q.1 q.2 with hGp
  set D := fderiv ℝ Gp p with hDdef
  have hD0 : HasFDerivAt Gp D p := (hs.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fun q : ComplexTwoSpace => (q.1, Gp q)) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod D) p :=
    (hasFDerivAt_fst (p := p)).prodMk hD0
  rw [show (fun q : ComplexTwoSpace => (q.1, G q.1 q.2)) = (fun q : ComplexTwoSpace => (q.1, Gp q)) from rfl, hD.fderiv]
  let hh : ℂ → ℂ := fun w => G p.1 w - w
  have hLip : LipschitzWith (1 / 2 : NNReal) hh := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := hG a b
    simpa using this
  have hinr : HasFDerivAt (fun w : ℂ => ((p.1, w) : ComplexTwoSpace)) (ContinuousLinearMap.inr ℝ ℂ ℂ) p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have hcomp : HasFDerivAt (fun w : ℂ => Gp (p.1, w)) (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) p.2 :=
    HasFDerivAt.comp (g := Gp) p.2 (hD0 : HasFDerivAt Gp D (p.1, p.2)) hinr
  have hh' : HasFDerivAt hh (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ) - ContinuousLinearMap.id ℝ ℂ) p.2 :=
    hcomp.sub (hasFDerivAt_id p.2)
  have hnorm : ‖fderiv ℝ hh p.2‖ ≤ (1 / 2 : NNReal) := norm_fderiv_le_of_lipschitz ℝ hLip
  rw [hh'.fderiv] at hnorm
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have hv' : v = (0, v.2) := Prod.ext h1 rfl
  have hT := (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ) - ContinuousLinearMap.id ℝ ℂ).le_opNorm v.2
  have he : (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ) - ContinuousLinearMap.id ℝ ℂ) v.2 = -v.2 := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply]
    have h2' : D (v.1, v.2) = 0 := h2
    rw [h1] at h2'
    rw [h2']; ring
  rw [he, norm_neg] at hT
  have h5 : ‖v.2‖ = 0 := by
    have : ‖v.2‖ ≤ 1 / 2 * ‖v.2‖ := by
      calc ‖v.2‖ ≤ _ * ‖v.2‖ := hT
        _ ≤ ((1 / 2 : NNReal) : ℝ) * ‖v.2‖ := by gcongr
        _ = 1 / 2 * ‖v.2‖ := by norm_num
    linarith [norm_nonneg v.2]
  exact Prod.ext h1 (norm_eq_zero.mp h5)

theorem exists_contDiffAt_inverse_of_contractive_shear (G : ℂ → ℂ → ℂ) (r : ℝ)
    (hs : ∀ z w, ‖z‖ < r → ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => G p.1 p.2) (z, w))
    (hG : ∀ z, ‖z‖ < r → ∀ w w', ‖(G z w - w) - (G z w' - w')‖ ≤ 1 / 2 * ‖w - w'‖) :
    ∃ g : ComplexTwoSpace → ℂ, ∀ z w, ‖z‖ < r →
      g (z, G z w) = w ∧ G z (g (z, w)) = w ∧ ContDiffAt ℝ ∞ g (z, w) := by
  refine ⟨shearInverse G, fun z w hz => ⟨shearInverse_eq_of_apply_eq G z _ w (hG z hz) rfl, apply_shearInverse G z w (hG z hz), ?_⟩⟩
  let Ψ : ComplexTwoSpace → ComplexTwoSpace := fun q => (q.1, G q.1 q.2)
  have hΨ : ContDiffAt ℝ ∞ Ψ (z, shearInverse G (z, w)) :=
    contDiffAt_fst.prodMk (hs z _ hz)
  have hp : Ψ (z, shearInverse G (z, w)) = (z, w) := by
    simp only [Ψ, apply_shearInverse G z w (hG z hz)]
  obtain ⟨h, hh, hev⟩ := exists_contDiffAt_rightInverse_of_injective_fderiv Ψ (z, shearInverse G (z, w)) hΨ
    (injective_fderiv_shear G (z, shearInverse G (z, w)) (hs z _ hz) (hG z hz))
  rw [hp] at hh hev
  have hopen : ∀ᶠ y in 𝓝 ((z, w) : ComplexTwoSpace), ‖y.1‖ < r :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz
  have heq : shearInverse G =ᶠ[𝓝 ((z, w) : ComplexTwoSpace)] fun y => (h y).2 := by
    filter_upwards [hev, hopen] with y hy1 hy2
    have e := hy1
    simp only [Ψ, Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1] at e2
    exact shearInverse_eq_of_apply_eq G y.1 y.2 (h y).2 (hG y.1 hy2) e2
  exact (contDiffAt_snd.comp _ hh).congr_of_eventuallyEq heq

end ContractiveShear

theorem contractiveShearHasSmoothInverse_holds : ContractiveShearHasSmoothInverse := fun G r hs hG => ContractiveShear.exists_contDiffAt_inverse_of_contractive_shear G r hs hG

instance instFactContractiveShearHasSmoothInverse : Fact ContractiveShearHasSmoothInverse := ⟨contractiveShearHasSmoothInverse_holds⟩

end FourManifoldQuotient
