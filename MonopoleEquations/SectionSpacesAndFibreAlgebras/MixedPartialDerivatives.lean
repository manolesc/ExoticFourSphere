import Mathlib
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

theorem minSmoothness_two_le_top : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top
theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))
theorem natCast_le_top (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

variable {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L] [NormedSpace ℝ L]

def iteratedFDerivSnd (G : ℝ × E → L) (i : ℕ) (p : ℝ × E) : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) L :=
  iteratedFDeriv ℝ i (fun y => G (p.1, y)) p.2

def derivFst {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] (G : ℝ × E → L') (p : ℝ × E) : L' :=
  fderiv ℝ G p (1, 0)

theorem iteratedFDerivSnd_zero (G : ℝ × E → L) (p : ℝ × E) :
    iteratedFDerivSnd G 0 p = (continuousMultilinearCurryFin0 ℝ E L).symm (G p) := by
  simp [iteratedFDerivSnd, iteratedFDeriv_zero_eq_comp]

theorem iteratedFDerivSnd_succ (G : ℝ × E → L) (i : ℕ) (p : ℝ × E) :
    iteratedFDerivSnd G (i + 1) p = (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
      (fderiv ℝ (fun y => iteratedFDerivSnd G i (p.1, y)) p.2) := by
  simp only [iteratedFDerivSnd, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]

theorem hasDerivAt_derivFst {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] {H : ℝ × E → L'} {s : ℝ}
    {x : E} (hd : DifferentiableAt ℝ H (s, x)) :
    HasDerivAt (fun s => H (s, x)) (derivFst H (s, x)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact hd.hasFDerivAt.comp_hasDerivAt s h1

theorem hasFDerivAt_slice_snd {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] {H : ℝ × E → L'} {s : ℝ}
    {x : E} (hd : DifferentiableAt ℝ H (s, x)) :
    HasFDerivAt (fun y => H (s, y)) ((fderiv ℝ H (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  exact hd.hasFDerivAt.comp x h1

section
variable {G : ℝ × E → L} {U : Set E}

theorem mem_univ_prod {U : Set E} {p : ℝ × E} (hp : p.2 ∈ U) : p ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hp⟩

theorem univ_prod_mem_nhds {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p.2 ∈ U) :
    (univ : Set ℝ) ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds (mem_univ_prod hp)

theorem contDiffAt_iteratedFDerivSnd (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) (i : ℕ) :
    ∀ p : ℝ × E, p.2 ∈ U → ContDiffAt ℝ ∞ (iteratedFDerivSnd G i) p := by
  induction i with
  | zero =>
    intro p hp
    have he : iteratedFDerivSnd G 0 = fun p => (continuousMultilinearCurryFin0 ℝ E L).symm (G p) :=
      funext fun p => iteratedFDerivSnd_zero G p
    rw [he]
    exact (continuousMultilinearCurryFin0 ℝ E L).symm.contDiff.contDiffAt.comp p
      (hG.contDiffAt (univ_prod_mem_nhds hU hp))
  | succ i ih =>
    intro p hp
    have he : iteratedFDerivSnd G (i + 1) = fun p =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          (fderiv ℝ (fun y => iteratedFDerivSnd G i (p.1, y)) p.2) := funext fun p => iteratedFDerivSnd_succ G i p
    rw [he]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm.contDiff.contDiffAt.comp p ?_
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × E) (y : E) => iteratedFDerivSnd G i (q.1, y)) (p, p.2) := by
      have hm : ContDiff ℝ ∞ (fun w : (ℝ × E) × E => (w.1.1, w.2)) :=
        contDiff_fst.fst.prodMk contDiff_snd
      have h2 := (ih (p.1, p.2) hp).comp (p, p.2) hm.contDiffAt
      exact h2
    exact ContDiffAt.fderiv (f := fun (q : ℝ × E) (y : E) => iteratedFDerivSnd G i (q.1, y)) (g := Prod.snd) hf
      contDiffAt_snd top_add_one_le_top

theorem contDiffOn_derivFst (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (derivFst G) (univ ×ˢ U) :=
  (hG.fderiv_of_isOpen (isOpen_univ.prod hU) top_add_one_le_top).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn_prod (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) {p : ℝ × E} (hp : p.2 ∈ U) :
    DifferentiableAt ℝ G p :=
  (hG.contDiffAt (univ_prod_mem_nhds hU hp)).differentiableAt (by simp)

end
end SectionAndBilinearPaths
end MonopoleEquations

namespace MonopoleEquations
namespace SectionAndBilinearPaths
variable {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {G : ℝ × E → L} {U : Set E}

theorem hasDerivAt_iteratedFDerivSnd (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) (i : ℕ) :
    ∀ x ∈ U, ∀ s : ℝ, HasDerivAt (fun s => iteratedFDerivSnd G i (s, x)) (iteratedFDerivSnd (derivFst G) i (s, x)) s := by
  induction i with
  | zero =>
    intro x hx s
    have h := hasDerivAt_derivFst (differentiableAt_of_contDiffOn_prod hG hU (p := (s, x)) hx)
    have h2 := (continuousMultilinearCurryFin0 ℝ E L).symm.hasFDerivAt.comp_hasDerivAt s h
    rw [show (fun s => iteratedFDerivSnd G 0 (s, x)) = fun s => (continuousMultilinearCurryFin0 ℝ E L).symm (G (s, x))
      from funext fun s => iteratedFDerivSnd_zero _ _, iteratedFDerivSnd_zero]
    exact h2
  | succ i ih =>
    intro x hx s
    have hΦ : ∀ p : ℝ × E, p.2 ∈ U → ContDiffAt ℝ ∞ (iteratedFDerivSnd G i) p := contDiffAt_iteratedFDerivSnd hG hU i
    have hdΦ : ∀ p : ℝ × E, p.2 ∈ U → DifferentiableAt ℝ (iteratedFDerivSnd G i) p := fun p hp =>
      (hΦ p hp).differentiableAt (by simp)
    have hdΦ' : ∀ p : ℝ × E, p.2 ∈ U → DifferentiableAt ℝ (fderiv ℝ (iteratedFDerivSnd G i)) p := fun p hp =>
      ((hΦ p hp).fderiv_right top_add_one_le_top).differentiableAt (by simp)
    have h1 : ∀ s' : ℝ, iteratedFDerivSnd G (i + 1) (s', x) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((fderiv ℝ (iteratedFDerivSnd G i) (s', x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      intro s'
      rw [iteratedFDerivSnd_succ]
      congr 1
      exact (hasFDerivAt_slice_snd (hdΦ (s', x) hx)).fderiv
    have h2 : iteratedFDerivSnd (derivFst G) (i + 1) (s, x) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((derivFst (fderiv ℝ (iteratedFDerivSnd G i)) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      rw [iteratedFDerivSnd_succ]
      congr 1
      have heq : (fun y => iteratedFDerivSnd (derivFst G) i (s, y)) =ᶠ[𝓝 x] fun y => fderiv ℝ (iteratedFDerivSnd G i) (s, y) (1, 0) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (ih y hy s).unique (hasDerivAt_derivFst (hdΦ (s, y) hy))
      have hF : HasFDerivAt (fun y => fderiv ℝ (iteratedFDerivSnd G i) (s, y) (1, 0))
          (((fderiv ℝ (fderiv ℝ (iteratedFDerivSnd G i)) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) x := by
        have := (hasFDerivAt_slice_snd (hdΦ' (s, x) hx)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
        simpa using this
      show fderiv ℝ (fun y => iteratedFDerivSnd (derivFst G) i (s, y)) x = _
      rw [heq.fderiv_eq, hF.fderiv]
      ext w : 1
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, derivFst]
      exact (hΦ (s, x) hx).isSymmSndFDerivAt minSmoothness_two_le_top _ _
    rw [show (fun s => iteratedFDerivSnd G (i + 1) (s, x)) = fun s =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((fderiv ℝ (iteratedFDerivSnd G i) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) from funext h1, h2]
    have h3 := (hasDerivAt_derivFst (hdΦ' (s, x) hx)).clm_comp
      (hasDerivAt_const s (ContinuousLinearMap.inr ℝ ℝ E))
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h3
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm.hasFDerivAt.comp_hasDerivAt s h3

theorem exists_norm_iteratedFDerivSnd_sub_sub_smul_le_mul_sq (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (t : ℝ) (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ x ∈ K,
      ‖iteratedFDerivSnd G i (t + h, x) - iteratedFDerivSnd G i (t, x) - h • iteratedFDerivSnd (derivFst G) i (t, x)‖ ≤ C * h ^ 2 := by
  have hG1 := contDiffOn_derivFst hG hU
  have hG2 := contDiffOn_derivFst hG1 hU
  have hc : ContinuousOn (iteratedFDerivSnd (derivFst (derivFst G)) i) (Icc (t - 1) (t + 1) ×ˢ K) := fun p hp =>
    (contDiffAt_iteratedFDerivSnd hG2 hU i p (hKU hp.2)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun h hh x hx => ?_⟩
  have hxU := hKU hx
  have s1 : ∀ s ∈ Icc (t - 1) (t + 1),
      ‖iteratedFDerivSnd (derivFst G) i (s, x) - iteratedFDerivSnd (derivFst G) i (t, x)‖ ≤ max C 0 * |s - t| := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => iteratedFDerivSnd (derivFst G) i (s, x))
      (f' := fun s => iteratedFDerivSnd (derivFst (derivFst G)) i (s, x)) (s := Icc (t - 1) (t + 1)) (C := max C 0)
      (fun s _ => (hasDerivAt_iteratedFDerivSnd hG1 hU i x hxU s).hasDerivWithinAt)
      (fun s hs => (hC (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)) (convex_Icc _ _)
      (x := t) (y := s) ⟨by linarith, by linarith⟩ hs
    simpa [Real.norm_eq_abs] using this
  have hb : ∀ s ∈ uIcc t (t + h), ‖iteratedFDerivSnd (derivFst G) i (s, x) - iteratedFDerivSnd (derivFst G) i (t, x)‖ ≤ max C 0 * |h| := by
    intro s hs
    have hs' : |s - t| ≤ |h| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have h1 := abs_le.mp (hs'.trans hh)
    exact (s1 s ⟨by linarith [h1.1], by linarith [h1.2]⟩).trans
      (mul_le_mul_of_nonneg_left hs' (le_max_right _ _))
  have s2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => iteratedFDerivSnd G i (s, x) - (s - t) • iteratedFDerivSnd (derivFst G) i (t, x))
    (f' := fun s => iteratedFDerivSnd (derivFst G) i (s, x) - iteratedFDerivSnd (derivFst G) i (t, x)) (s := uIcc t (t + h))
    (C := max C 0 * |h|)
    (fun s _ => by
      have h1 := hasDerivAt_iteratedFDerivSnd hG hU i x hxU s
      have h2 := ((hasDerivAt_id s).sub_const t).smul_const (iteratedFDerivSnd (derivFst G) i (t, x))
      have h3 := h1.sub h2
      simp only [one_smul] at h3
      exact h3.hasDerivWithinAt) hb (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  have e1 : (iteratedFDerivSnd G i (t + h, x) - (t + h - t) • iteratedFDerivSnd (derivFst G) i (t, x)) -
      (iteratedFDerivSnd G i (t, x) - (t - t) • iteratedFDerivSnd (derivFst G) i (t, x)) =
      iteratedFDerivSnd G i (t + h, x) - iteratedFDerivSnd G i (t, x) - h • iteratedFDerivSnd (derivFst G) i (t, x) := by
    rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero]; abel
  calc ‖iteratedFDerivSnd G i (t + h, x) - iteratedFDerivSnd G i (t, x) - h • iteratedFDerivSnd (derivFst G) i (t, x)‖
      = ‖(iteratedFDerivSnd G i (t + h, x) - (t + h - t) • iteratedFDerivSnd (derivFst G) i (t, x)) -
          (iteratedFDerivSnd G i (t, x) - (t - t) • iteratedFDerivSnd (derivFst G) i (t, x))‖ := by rw [e1]
    _ ≤ max C 0 * |h| * ‖t + h - t‖ := s2
    _ = max C 0 * (|h| * |h|) := by rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc]
    _ = max C 0 * h ^ 2 := by rw [abs_mul_abs_self]; ring

theorem contDiffAt_comp_mk_of_contDiffOn {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] {H : ℝ × E → L'}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U)) (hU : IsOpen U) {x : E} (hx : x ∈ U) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun y => H (s, y)) x :=
  (hH.contDiffAt (univ_prod_mem_nhds hU (p := (s, x)) hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem iteratedFDeriv_sub_sub_smul_derivFst_eq (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (t h : ℝ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun y => G (t + h, y) - G (t, y) - h • derivFst G (t, y)) x =
      iteratedFDerivSnd G i (t + h, x) - iteratedFDerivSnd G i (t, x) - h • iteratedFDerivSnd (derivFst G) i (t, x) := by
  have ha := contDiffAt_comp_mk_of_contDiffOn hG hU hx (t + h)
  have hb := contDiffAt_comp_mk_of_contDiffOn hG hU hx t
  have hc := contDiffAt_comp_mk_of_contDiffOn (contDiffOn_derivFst hG hU) hU hx t
  rw [fun_iteratedFDeriv_sub_apply ((ha.sub hb).of_le (natCast_le_top i))
    ((hc.const_smul h).of_le (natCast_le_top i)),
    fun_iteratedFDeriv_sub_apply (ha.of_le (natCast_le_top i)) (hb.of_le (natCast_le_top i)),
    iteratedFDeriv_const_smul_apply' (hc.of_le (natCast_le_top i))]
  rfl

end SectionAndBilinearPaths
end MonopoleEquations
