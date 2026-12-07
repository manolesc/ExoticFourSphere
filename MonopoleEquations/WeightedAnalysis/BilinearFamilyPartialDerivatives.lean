import Mathlib
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator

theorem minSmoothness_real_two_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top
theorem infty_add_one_le_infty : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))
theorem natCast_le_infty (i : ℕ) : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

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

theorem hasDerivAt_apply_prodMk_fst {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] {H : ℝ × E → L'} {s : ℝ}
    {x : E} (hd : DifferentiableAt ℝ H (s, x)) :
    HasDerivAt (fun s => H (s, x)) (derivFst H (s, x)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact hd.hasFDerivAt.comp_hasDerivAt s h1

theorem hasFDerivAt_apply_prodMk_snd {L' : Type} [NormedAddCommGroup L'] [NormedSpace ℝ L'] {H : ℝ × E → L'} {s : ℝ}
    {x : E} (hd : DifferentiableAt ℝ H (s, x)) :
    HasFDerivAt (fun y => H (s, y)) ((fderiv ℝ H (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  exact hd.hasFDerivAt.comp x h1

section
variable {G : ℝ × E → L} {U : Set E}

theorem mem_univ_prod_of_snd_mem {U : Set E} {p : ℝ × E} (hp : p.2 ∈ U) : p ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hp⟩

theorem univ_prod_mem_nhds {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p.2 ∈ U) :
    (univ : Set ℝ) ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds (mem_univ_prod_of_snd_mem hp)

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
      contDiffAt_snd infty_add_one_le_infty

theorem contDiffOn_derivFst (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (derivFst G) (univ ×ˢ U) :=
  (hG.fderiv_of_isOpen (isOpen_univ.prod hU) infty_add_one_le_infty).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn_univ_prod (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) {p : ℝ × E} (hp : p.2 ∈ U) :
    DifferentiableAt ℝ G p :=
  (hG.contDiffAt (univ_prod_mem_nhds hU hp)).differentiableAt (by simp)

end
end SmoothFamilyBilinearOperator
end MonopoleEquations

namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
variable {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L] [NormedSpace ℝ L]
  {G : ℝ × E → L} {U : Set E}

theorem hasDerivAt_iteratedFDerivSnd (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (hU : IsOpen U) (i : ℕ) :
    ∀ x ∈ U, ∀ s : ℝ, HasDerivAt (fun s => iteratedFDerivSnd G i (s, x)) (iteratedFDerivSnd (derivFst G) i (s, x)) s := by
  induction i with
  | zero =>
    intro x hx s
    have h := hasDerivAt_apply_prodMk_fst (differentiableAt_of_contDiffOn_univ_prod hG hU (p := (s, x)) hx)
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
      ((hΦ p hp).fderiv_right infty_add_one_le_infty).differentiableAt (by simp)
    have h1 : ∀ s' : ℝ, iteratedFDerivSnd G (i + 1) (s', x) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((fderiv ℝ (iteratedFDerivSnd G i) (s', x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      intro s'
      rw [iteratedFDerivSnd_succ]
      congr 1
      exact (hasFDerivAt_apply_prodMk_snd (hdΦ (s', x) hx)).fderiv
    have h2 : iteratedFDerivSnd (derivFst G) (i + 1) (s, x) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((derivFst (fderiv ℝ (iteratedFDerivSnd G i)) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      rw [iteratedFDerivSnd_succ]
      congr 1
      have heq : (fun y => iteratedFDerivSnd (derivFst G) i (s, y)) =ᶠ[𝓝 x] fun y => fderiv ℝ (iteratedFDerivSnd G i) (s, y) (1, 0) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (ih y hy s).unique (hasDerivAt_apply_prodMk_fst (hdΦ (s, y) hy))
      have hF : HasFDerivAt (fun y => fderiv ℝ (iteratedFDerivSnd G i) (s, y) (1, 0))
          (((fderiv ℝ (fderiv ℝ (iteratedFDerivSnd G i)) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) x := by
        have := (hasFDerivAt_apply_prodMk_snd (hdΦ' (s, x) hx)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
        simpa using this
      show fderiv ℝ (fun y => iteratedFDerivSnd (derivFst G) i (s, y)) x = _
      rw [heq.fderiv_eq, hF.fderiv]
      ext w : 1
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, derivFst]
      exact (hΦ (s, x) hx).isSymmSndFDerivAt minSmoothness_real_two_le_infty _ _
    rw [show (fun s => iteratedFDerivSnd G (i + 1) (s, x)) = fun s =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm
          ((fderiv ℝ (iteratedFDerivSnd G i) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) from funext h1, h2]
    have h3 := (hasDerivAt_apply_prodMk_fst (hdΦ' (s, x) hx)).clm_comp
      (hasDerivAt_const s (ContinuousLinearMap.inr ℝ ℝ E))
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h3
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) L).symm.hasFDerivAt.comp_hasDerivAt s h3

end SmoothFamilyBilinearOperator
end MonopoleEquations

namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator

theorem norm_sub_sub_smul_le_mul_sq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ φ1 φ2 : ℝ → F} {t M : ℝ}
    (h1 : ∀ s, HasDerivAt φ (φ1 s) s) (h2 : ∀ s, HasDerivAt φ1 (φ2 s) s)
    (hM : ∀ s ∈ Icc (t - 1) (t + 1), ‖φ2 s‖ ≤ M) (h : ℝ) (hh : |h| ≤ 1) :
    ‖φ (t + h) - φ t - h • φ1 t‖ ≤ M * h ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ⟨by linarith, by linarith⟩)
  have s1 : ∀ s ∈ Icc (t - 1) (t + 1), ‖φ1 s - φ1 t‖ ≤ M * |s - t| := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ1) (f' := φ2)
      (s := Icc (t - 1) (t + 1)) (C := M) (fun s _ => (h2 s).hasDerivWithinAt)
      (fun s hs => hM s hs) (convex_Icc _ _) (x := t) (y := s) ⟨by linarith, by linarith⟩ hs
    simpa [Real.norm_eq_abs] using this
  have hb : ∀ s ∈ uIcc t (t + h), ‖φ1 s - φ1 t‖ ≤ M * |h| := by
    intro s hs
    have hs' : |s - t| ≤ |h| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have h1 := abs_le.mp (hs'.trans hh)
    exact (s1 s ⟨by linarith [h1.1], by linarith [h1.2]⟩).trans
      (mul_le_mul_of_nonneg_left hs' hM0)
  have s2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ s - (s - t) • φ1 t)
    (f' := fun s => φ1 s - φ1 t) (s := uIcc t (t + h)) (C := M * |h|)
    (fun s _ => by
      have h3 := (h1 s).sub (((hasDerivAt_id s).sub_const t).smul_const (φ1 t))
      simp only [one_smul] at h3
      exact h3.hasDerivWithinAt) hb (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  have e1 : (φ (t + h) - (t + h - t) • φ1 t) - (φ t - (t - t) • φ1 t) =
      φ (t + h) - φ t - h • φ1 t := by
    rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero]; abel
  calc ‖φ (t + h) - φ t - h • φ1 t‖
      = ‖(φ (t + h) - (t + h - t) • φ1 t) - (φ t - (t - t) • φ1 t)‖ := by rw [e1]
    _ ≤ M * |h| * ‖t + h - t‖ := s2
    _ = M * (|h| * |h|) := by rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc]
    _ = M * h ^ 2 := by rw [abs_mul_abs_self]; ring

theorem contDiff_of_hasDerivAt_succ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℕ → ℝ → F)
    (h : ∀ n t, HasDerivAt (g n) (g (n + 1) t) t) : ContDiff ℝ ∞ (g 0) := by
  have key : ∀ N : ℕ, ∀ n, ContDiff ℝ N (g n) := by
    intro N
    induction N with
    | zero => intro n; exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (h n t).continuousAt)
    | succ N ih =>
      intro n
      have hd : deriv (g n) = g (n + 1) := funext fun t => (h n t).deriv
      rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv, hd]
      exact ⟨fun t => (h n t).differentiableAt, fun h' => absurd h' (by simp), ih (n + 1)⟩
  exact contDiff_infty.mpr fun N => key N 0

theorem hasDerivAt_of_norm_sub_sub_smul_le_mul_sq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (f' : F)
    (t C : ℝ) (hb : ∀ h : ℝ, |h| ≤ 1 → ‖f (t + h) - f t - h • f'‖ ≤ C * h ^ 2) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
  have hh' : |h| ≤ 1 := by simpa [Real.dist_eq] using hh
  rw [norm_pow, Real.norm_eq_abs, sq_abs]
  exact hb h hh'

end SmoothFamilyBilinearOperator
end MonopoleEquations
