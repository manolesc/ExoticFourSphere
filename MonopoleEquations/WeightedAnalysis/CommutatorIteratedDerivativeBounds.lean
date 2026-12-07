import Mathlib
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology ContDiff Manifold
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace PlanarMollifierCommutator
open WeightedPuncturedPlane

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_fderiv_apply_eq (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (j : ℕ) (z v : ℂ) :
    iteratedFDeriv ℝ j (fun y => fderiv ℝ h y v) z =
      (ContinuousLinearMap.apply ℝ E v).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (fderiv ℝ h) z) := by
  have : (fun y => fderiv ℝ h y v) = (ContinuousLinearMap.apply ℝ E v) ∘ (fderiv ℝ h) := rfl
  rw [this]
  exact (ContinuousLinearMap.apply ℝ E v).iteratedFDeriv_comp_left
    ((hh.fderiv_right (m := ∞) le_rfl).contDiffAt) (by exact_mod_cast le_top)

theorem norm_continuousLinearMap_apply_le (v : ℂ) : ‖ContinuousLinearMap.apply ℝ E v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun L => by
    simpa [mul_comm] using L.le_opNorm v)

theorem norm_iteratedFDeriv_fderiv_apply_le (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (j : ℕ) (z v : ℂ) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y v) z‖ ≤ ‖iteratedFDeriv ℝ (j + 1) h z‖ * ‖v‖ := by
  rw [iteratedFDeriv_fderiv_apply_eq h hh, ← norm_iteratedFDeriv_fderiv]
  calc _ ≤ ‖ContinuousLinearMap.apply ℝ E v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ h) z‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ h) z‖ :=
        mul_le_mul_of_nonneg_right (norm_continuousLinearMap_apply_le v) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem norm_iteratedFDeriv_succ_le_add (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ (j + 1) h z‖ ≤ ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y 1) z‖ +
      ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y Complex.I) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  set T := iteratedFDeriv ℝ j (fderiv ℝ h) z
  set a := ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y 1) z‖
  set b := ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y Complex.I) z‖
  have ha : ∀ m, T m 1 = iteratedFDeriv ℝ j (fun y => fderiv ℝ h y 1) z m := by
    intro m; rw [iteratedFDeriv_fderiv_apply_eq h hh]; rfl
  have hb : ∀ m, T m Complex.I = iteratedFDeriv ℝ j (fun y => fderiv ℝ h y Complex.I) z m := by
    intro m; rw [iteratedFDeriv_fderiv_apply_eq h hh]; rfl
  have hab : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ContinuousMultilinearMap.opNorm_le_bound hab (fun m => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hab (Finset.prod_nonneg fun i _ => norm_nonneg _))
    (fun v => ?_)
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : ‖T m 1‖ ≤ a * ∏ i, ‖m i‖ := by rw [ha]; exact ContinuousMultilinearMap.le_opNorm _ _
  have h2 : ‖T m Complex.I‖ ≤ b * ∏ i, ‖m i‖ := by rw [hb]; exact ContinuousMultilinearMap.le_opNorm _ _
  have hre : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have him : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have hP : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  rw [hv, map_add, map_smul, map_smul]
  calc ‖v.re • T m 1 + v.im • T m Complex.I‖ ≤ |v.re| * ‖T m 1‖ + |v.im| * ‖T m Complex.I‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (a * ∏ i, ‖m i‖) + ‖v‖ * (b * ∏ i, ‖m i‖) := by
        gcongr
    _ = (a + b) * (∏ i, ‖m i‖) * ‖v.re • (1 : ℂ) + v.im • Complex.I‖ := by
        rw [← hv]; ring

theorem sq_norm_iteratedFDeriv_succ_le (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ (j + 1) h z‖ ^ 2 ≤ 2 * ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y 1) z‖ ^ 2 +
      2 * ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y Complex.I) z‖ ^ 2 := by
  have := norm_iteratedFDeriv_succ_le_add h hh j z
  have h0 := norm_nonneg (iteratedFDeriv ℝ (j + 1) h z)
  nlinarith [sq_nonneg (‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y 1) z‖ -
      ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ h y Complex.I) z‖)]

theorem sq_norm_iteratedFDeriv_add_le (g1 g2 : ℂ → E) (h1 : ContDiff ℝ ∞ g1) (h2 : ContDiff ℝ ∞ g2) (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (g1 + g2) z‖ ^ 2 ≤ 2 * ‖iteratedFDeriv ℝ j g1 z‖ ^ 2 +
      2 * ‖iteratedFDeriv ℝ j g2 z‖ ^ 2 := by
  rw [iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top))
    (h2.contDiffAt.of_le (by exact_mod_cast le_top))]
  have := norm_add_le (iteratedFDeriv ℝ j g1 z) (iteratedFDeriv ℝ j g2 z)
  have h0 := norm_nonneg (iteratedFDeriv ℝ j g1 z + iteratedFDeriv ℝ j g2 z)
  nlinarith [sq_nonneg (‖iteratedFDeriv ℝ j g1 z‖ - ‖iteratedFDeriv ℝ j g2 z‖)]

theorem integrable_sq_norm_iteratedFDeriv (g : ℂ → E) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (j : ℕ) :
    Integrable (fun z => ‖iteratedFDeriv ℝ j g z‖ ^ 2) := by
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ j g z‖ ^ 2) :=
    ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).pow 2
  refine hcont.integrable_of_hasCompactSupport ?_
  exact (hc.iteratedFDeriv j).comp_left (g := fun x => ‖x‖ ^ 2) (by simp)

theorem contDiff_fderiv_apply_and_hasCompactSupport (h : ℂ → E) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (v : ℂ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ h y v) ∧ HasCompactSupport (fun y => fderiv ℝ h y v) := by
  refine ⟨(hh.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const, ?_⟩
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] E => L v) (by simp)

end

theorem exists_smooth_cutoff_eq_one_on (K1 : Set ℂ) (hK1 : IsCompact K1) (hsub : K1 ⊆ originComplement) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ originComplement ∧ ∀ z ∈ K1, χ z = 1 := by
  obtain ⟨η, hη, hη'⟩ := hK1.exists_cthickening_subset_open isOpen_puncturedPlane hsub
  obtain ⟨χ, hd, -, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, ℂ) (n := ⊤)
    (isOpen_thickening (δ := η) (E := K1)) hK1.isClosed (self_subset_thickening hη K1)
  have hts : tsupport χ ⊆ cthickening η K1 := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening η K1
  refine ⟨χ, contMDiff_iff_contDiff.1 hd, ?_, hts.trans hη', fun z hz => (h1 z).1 hz⟩
  exact IsCompact.of_isClosed_subset hK1.cthickening (isClosed_tsupport _) hts

end PlanarMollifierCommutator
end MonopoleEquations
