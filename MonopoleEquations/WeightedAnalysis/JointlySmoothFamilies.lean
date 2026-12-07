import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedLocalization
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {A A' A'' X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

def timeDeriv (β : ℝ → ℂ → X) : ℝ → ℂ → X := fun t w => deriv (fun s => β s w) t
def planeFDeriv (β : ℝ → ℂ → X) : ℝ → ℂ → (ℂ →L[ℝ] X) := fun t z => fderiv ℝ (β t) z
def IsJointlySmooth (β : ℝ → ℂ → X) : Prop := ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (univ ×ˢ originComplement)
def EqOnPuncturedPlane (β β' : ℝ → ℂ → X) : Prop := ∀ t, EqOn (β t) (β' t) originComplement

theorem isOpen_univ_prod_puncturedPlane : IsOpen (univ ×ˢ originComplement : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_puncturedPlane
theorem mk_mem_univ_prod_puncturedPlane {t : ℝ} {w : ℂ} (hw : w ∈ originComplement) : ((t, w) : ℝ × ℂ) ∈ (univ ×ˢ originComplement : Set (ℝ × ℂ)) :=
  ⟨mem_univ _, hw⟩

theorem iteratedDeriv_eq_timeDeriv_iterate (β : ℝ → ℂ → X) (i : ℕ) (t : ℝ) (w : ℂ) :
    iteratedDeriv i (fun s => β s w) t = (timeDeriv^[i] β) t w := by
  induction i generalizing β with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (timeDeriv β)]
    rfl

theorem EqOnPuncturedPlane.refl_family {β : ℝ → ℂ → X} : EqOnPuncturedPlane β β := fun _ _ _ => rfl
theorem EqOnPuncturedPlane.trans_family {β β' β'' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') (h' : EqOnPuncturedPlane β' β'') : EqOnPuncturedPlane β β'' :=
  fun t _ hz => (h t hz).trans (h' t hz)
theorem EqOnPuncturedPlane.symm_family {β β' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') : EqOnPuncturedPlane β' β := fun t _ hz => (h t hz).symm

theorem timeDeriv_congr {β β' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') : EqOnPuncturedPlane (timeDeriv β) (timeDeriv β') := by
  intro t w hw
  show deriv (fun s => β s w) t = deriv (fun s => β' s w) t
  congr 1; funext s; exact h s hw

theorem timeDeriv_iterate_congr {β β' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') (i : ℕ) : EqOnPuncturedPlane (timeDeriv^[i] β) (timeDeriv^[i] β') := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact timeDeriv_congr ih

theorem isJointlySmooth_congr {β β' : ℝ → ℂ → X} (h : EqOnPuncturedPlane β β') (hβ : IsJointlySmooth β) : IsJointlySmooth β' :=
  hβ.congr fun q hq => (h q.1 hq.2).symm

theorem IsJointlySmooth.contDiffOn_fixedTime {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (t : ℝ) : ContDiffOn ℝ ∞ (β t) originComplement :=
  hβ.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => mk_mem_univ_prod_puncturedPlane hz

theorem IsJointlySmooth.hasFDerivAt_uncurry {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) {t : ℝ} {w : ℂ} (hw : w ∈ originComplement) :
    HasFDerivAt (fun q : ℝ × ℂ => β q.1 q.2) (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) (t, w)) (t, w) :=
  ((hβ.contDiffAt (isOpen_univ_prod_puncturedPlane.mem_nhds (mk_mem_univ_prod_puncturedPlane hw))).differentiableAt (by simp)).hasFDerivAt

theorem IsJointlySmooth.hasDerivAt_fderiv_uncurry_apply_one_zero {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (t : ℝ) {w : ℂ} (hw : w ∈ originComplement) :
    HasDerivAt (fun s => β s w) (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) (t, w) (1, 0)) t := by
  have h := (hβ.hasFDerivAt_uncurry (t := t) hw).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))
  exact h

theorem IsJointlySmooth.hasDerivAt_timeDeriv {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (t : ℝ) {w : ℂ} (hw : w ∈ originComplement) :
    HasDerivAt (fun s => β s w) (timeDeriv β t w) t := by
  have h := hβ.hasDerivAt_fderiv_uncurry_apply_one_zero t hw
  rw [show timeDeriv β t w = _ from h.deriv]; exact h

theorem IsJointlySmooth.isJointlySmooth_timeDeriv {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) : IsJointlySmooth (timeDeriv β) := by
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) q (1, 0))
      (univ ×ˢ originComplement) := (hβ.fderiv_of_isOpen isOpen_univ_prod_puncturedPlane (by simp)).clm_apply contDiffOn_const
  exact h.congr fun q hq => (hβ.hasDerivAt_fderiv_uncurry_apply_one_zero q.1 hq.2).deriv

theorem IsJointlySmooth.timeDeriv_iterate {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (i : ℕ) : IsJointlySmooth (timeDeriv^[i] β) := by
  induction i with
  | zero => exact hβ
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.isJointlySmooth_timeDeriv

theorem IsJointlySmooth.fderiv_apply_eq_fderiv_uncurry_comp_inr {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (t : ℝ) {w : ℂ} (hw : w ∈ originComplement) :
    fderiv ℝ (β t) w =
      (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
  ((hβ.hasFDerivAt_uncurry hw).comp w (hasFDerivAt_prodMk_right t w)).fderiv

theorem IsJointlySmooth.fderiv_plane {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) : IsJointlySmooth (planeFDeriv β) := by
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) q).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) (univ ×ˢ originComplement) :=
    (hβ.fderiv_of_isOpen isOpen_univ_prod_puncturedPlane (by simp)).clm_comp contDiffOn_const
  exact h.congr fun q hq => hβ.fderiv_apply_eq_fderiv_uncurry_comp_inr q.1 hq.2

theorem timeDeriv_planeFDeriv_comm {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) : EqOnPuncturedPlane (timeDeriv (planeFDeriv β)) (planeFDeriv (timeDeriv β)) := by
  intro t w hw
  set B := fun q : ℝ × ℂ => β q.1 q.2 with hB
  have hΦ : ContDiffOn ℝ ∞ (fderiv ℝ B) (univ ×ˢ originComplement) := hβ.fderiv_of_isOpen isOpen_univ_prod_puncturedPlane (by simp)
  have hΦd : ∀ s : ℝ, ∀ w ∈ originComplement,
      HasFDerivAt (fderiv ℝ B) (fderiv ℝ (fderiv ℝ B) (s, w)) (s, w) := fun s w' hw' =>
    ((hΦ.contDiffAt (isOpen_univ_prod_puncturedPlane.mem_nhds (mk_mem_univ_prod_puncturedPlane hw'))).differentiableAt (by simp)).hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ B (t, w) :=
    (hβ.contDiffAt (isOpen_univ_prod_puncturedPlane.mem_nhds (mk_mem_univ_prod_puncturedPlane hw))).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; first | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤) | exact le_top | decide | simp)
  have h1 : HasDerivAt (fun s => fderiv ℝ B (s, w)) (fderiv ℝ (fderiv ℝ B) (t, w) (1, 0)) t := by
    have h := (hΦd t w hw).comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))
    exact h
  have h2 := h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ ℂ))
  have e : (fun s => planeFDeriv β s w) =
      fun s => (fderiv ℝ B (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    funext s; exact hβ.fderiv_apply_eq_fderiv_uncurry_comp_inr s hw
  have h3 := ((hΦd t w hw).comp w (hasFDerivAt_prodMk_right t w)).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) w)
  have h4 : HasFDerivAt (timeDeriv β t) _ w := h3.congr_of_eventuallyEq (by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hw] with z hz
    exact (hβ.hasDerivAt_fderiv_uncurry_apply_one_zero t hz).deriv)
  show deriv (fun s => planeFDeriv β s w) t = fderiv ℝ (timeDeriv β t) w
  rw [e, h2.deriv, h4.fderiv]
  ext v
  simp
  exact hsym _ _

end TameFamilyCalculus
end MonopoleEquations
