import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.TraceSecondDerivCalculus
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma natCast_two_le_infty : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]; exact_mod_cast le_top

lemma contDiffAt_of_isSmoothNear {u : E → F} {z : E} (h : IsSmoothNear u z) : ContDiffAt ℝ ∞ u z := h.self_of_nhds

lemma contDiffAt_two_of_isSmoothNear {u : E → F} {z : E} (h : IsSmoothNear u z) : ContDiffAt ℝ (2 : ℕ) u z := (contDiffAt_of_isSmoothNear h).of_le natCast_two_le_infty

lemma eventually_hasFDerivAt_of_isSmoothNear {u : E → F} {z : E} (h : IsSmoothNear u z) : ∀ᶠ y in 𝓝 z, HasFDerivAt u (fderiv ℝ u y) y :=
  h.mono fun _ hy => (hy.differentiableAt infty_ne_zero).hasFDerivAt

lemma contDiffAt_fderiv_of_isSmoothNear {u : E → F} {z : E} (h : IsSmoothNear u z) : ContDiffAt ℝ ∞ (fderiv ℝ u) z :=
  (contDiffAt_of_isSmoothNear h).fderiv_right infty_add_one_le

lemma hasFDerivAt_fderiv_of_isSmoothNear {u : E → F} {z : E} (h : IsSmoothNear u z) :
    HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
  ((contDiffAt_fderiv_of_isSmoothNear h).differentiableAt infty_ne_zero).hasFDerivAt

lemma differentiableAt_deriv_of_isSmoothNear {G : ℝ → ℝ} {x : ℝ} (h : IsSmoothNear G x) : DifferentiableAt ℝ (deriv G) x := by
  have : ContDiffAt ℝ ∞ (fun y => fderiv ℝ G y 1) x := (contDiffAt_fderiv_of_isSmoothNear h).clm_apply contDiffAt_const
  exact this.differentiableAt infty_ne_zero

lemma fderiv_fderiv_eq_of_eventually_hasFDerivAt {f : E → F} {L : E → E →L[ℝ] F} {L' : E →L[ℝ] E →L[ℝ] F} {z : E}
    (hL : ∀ᶠ y in 𝓝 z, HasFDerivAt f (L y) y) (hL' : HasFDerivAt L L' z) :
    fderiv ℝ (fderiv ℝ f) z = L' :=
  (hL'.congr_of_eventuallyEq (hL.mono fun _ hy => hy.fderiv)).fderiv

lemma fderiv_eq_of_eventually_hasFDerivAt {f : E → F} {L : E → E →L[ℝ] F} {z : E}
    (hL : ∀ᶠ y in 𝓝 z, HasFDerivAt f (L y) y) : fderiv ℝ f z = L z := hL.self_of_nhds.fderiv

lemma traceSecondDeriv_eq_fderiv_fderiv (u : ℂ → ℝ) (z : ℂ) :
    traceSecondDeriv u z = fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I := by
  simp [traceSecondDeriv, iteratedFDeriv_two_apply]

lemma fderiv_fderiv_comp_affine {g : F → ℝ} {A : ℂ →L[ℝ] F} {c : F} {y : ℂ} (hg : IsSmoothNear g (c + A y)) (a b : ℂ) :
    fderiv ℝ (fderiv ℝ (fun t => g (c + A t))) y a b = fderiv ℝ (fderiv ℝ g) (c + A y) (A a) (A b) := by
  have hι : ∀ t, HasFDerivAt (fun t => c + A t) A t := fun t => A.hasFDerivAt.const_add c
  have hc : Continuous fun t => c + A t := continuous_const.add A.continuous
  have hg' : ∀ᶠ t in 𝓝 y, HasFDerivAt g (fderiv ℝ g (c + A t)) (c + A t) :=
    (hc.continuousAt.tendsto).eventually (eventually_hasFDerivAt_of_isSmoothNear hg)
  have hL : ∀ᶠ t in 𝓝 y, HasFDerivAt (fun t => g (c + A t)) ((fderiv ℝ g (c + A t)).comp A) t :=
    hg'.mono fun t ht => ht.comp t (hι t)
  have hL' := ((hasFDerivAt_fderiv_of_isSmoothNear hg).comp y (hι y)).clm_comp (hasFDerivAt_const A y)
  rw [fderiv_fderiv_eq_of_eventually_hasFDerivAt hL hL']
  simp

end MonopoleEquations.TraceSecondDerivCalculus
