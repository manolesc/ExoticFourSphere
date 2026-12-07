import MonopoleEquations.CuspNeckDensities.PeriodicCosecantProfilePeriodicity
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {sm : ℝ → ℝ}

lemma withTop_one_le_top : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

lemma withTop_one_add_one_le_top : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact WithTop.coe_le_coe.mpr le_top

lemma withTop_top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by
  intro h; have := withTop_one_le_top; rw [h] at this; exact absurd this (by norm_num)

lemma isOpen_twoLogCosecantProfile_domain (τ : ℝ) : IsOpen {a : ℝ | 0 < a ∧ |τ * a| < 1} :=
  (isOpen_lt continuous_const continuous_id).and (isOpen_lt (by fun_prop) continuous_const)

lemma contDiffOn_twoLogCosecantProfile (L : TwoLogCosecantProfileProperties) (τ : ℝ) : ContDiffOn ℝ ∞ (twoLogCosecantProfile τ) {a | 0 < a ∧ |τ * a| < 1} :=
  L.contDiffOn.comp (f := fun a : ℝ => (τ, a)) (by fun_prop) (fun _ ha => ha)

lemma deriv_deriv_comp_of_contDiffOn {F g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hg : ContDiff ℝ ∞ g) {x : ℝ} (hx : g x ∈ U) :
    deriv (deriv (fun y => F (g y))) x =
      deriv (deriv F) (g x) * deriv g x ^ 2 + deriv F (g x) * deriv (deriv g) x := by
  have hF1 : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU withTop_one_add_one_le_top
  have hg1 : ContDiffOn ℝ 1 (deriv g) univ := hg.contDiffOn.deriv_of_isOpen isOpen_univ withTop_one_add_one_le_top
  have hgd : Differentiable ℝ g := hg.differentiable withTop_top_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, g y ∈ U := hg.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
  have hd : deriv (fun y => F (g y)) =ᶠ[𝓝 x] fun y => deriv F (g y) * deriv g y := by
    filter_upwards [hev] with y hy
    exact deriv_comp (h₂ := F) (h := g) y
      ((hF.differentiableOn withTop_top_ne_zero).differentiableAt (hU.mem_nhds hy)) (hgd y)
  rw [hd.deriv_eq]
  have hA : HasDerivAt (fun y => deriv F (g y)) (deriv (deriv F) (g x) * deriv g x) x :=
    ((hF1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasDerivAt.comp x
      (hgd x).hasDerivAt
  have hB : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg1.differentiableOn one_ne_zero).differentiableAt univ_mem).hasDerivAt
  have hM : HasDerivAt (fun y => deriv F (g y) * deriv g y) _ x := hA.mul hB
  rw [hM.deriv]; ring

lemma deriv_deriv_twoLogCosecantProfile_comp_smoothAbs (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {τ s c x : ℝ} (ha : 0 < sm (x - c) + s)
    (hτ : |τ * (sm (x - c) + s)| < 1) :
    deriv (deriv (fun y => twoLogCosecantProfile τ (sm (y - c) + s))) x =
      deriv (deriv (twoLogCosecantProfile τ)) (sm (x - c) + s) * deriv sm (x - c) ^ 2 +
        deriv (twoLogCosecantProfile τ) (sm (x - c) + s) * deriv (deriv sm) (x - c) := by
  have hg : ContDiff ℝ ∞ (fun y => sm (y - c) + s) :=
    (hsm.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => y - c)).add contDiff_const
  have h1 : deriv (fun y => sm (y - c) + s) = fun y => deriv sm (y - c) := by
    funext y; rw [deriv_add_const, deriv_comp_sub_const]
  rw [deriv_deriv_comp_of_contDiffOn (isOpen_twoLogCosecantProfile_domain τ) (contDiffOn_twoLogCosecantProfile L τ) hg (x := x) ⟨ha, hτ⟩, h1, deriv_comp_sub_const]

lemma deriv_deriv_twoLogCosecantProfile_comp_sub (L : TwoLogCosecantProfileProperties) {τ c x : ℝ} (ha : 0 < x - c) (hτ : |τ * (x - c)| < 1) :
    deriv (deriv (fun y => twoLogCosecantProfile τ (y - c))) x = deriv (deriv (twoLogCosecantProfile τ)) (x - c) := by
  have hg : ContDiff ℝ ∞ (fun y : ℝ => y - c) := by fun_prop
  have h1 : deriv (fun y : ℝ => y - c) = fun _ => 1 := by
    funext y; simp
  rw [deriv_deriv_comp_of_contDiffOn (isOpen_twoLogCosecantProfile_domain τ) (contDiffOn_twoLogCosecantProfile L τ) hg (x := x) ⟨ha, hτ⟩, h1]; simp

end MonopoleEquations.PeriodicCosecantProfile
