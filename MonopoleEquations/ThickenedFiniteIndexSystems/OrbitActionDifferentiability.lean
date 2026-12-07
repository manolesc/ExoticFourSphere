import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrbitTangentSpace
open ParametrizedGaugeSystem

theorem one_le_coe_top : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
theorem zero_add_one_le_coe_top : (0 : WithTop ℕ∞) + 1 ≤ ∞ := by rw [zero_add]; exact one_le_coe_top
theorem coe_top_add_one_le_coe_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem action_eq_action_zero_add (h : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) :
    𝒢.action t g x = 𝒢.action t g 0 + (𝒢.configurationAction g : X →L[ℝ] X) x := by
  have := h.act_sub_act t g x 0
  rw [sub_zero] at this
  simp [← this]

theorem hasFDerivAt_action (h : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) :
    HasFDerivAt (fun y => 𝒢.action t g y) (𝒢.configurationAction g : X →L[ℝ] X) x := by
  have : (fun y => 𝒢.action t g y) = fun y => 𝒢.action t g 0 + (𝒢.configurationAction g : X →L[ℝ] X) y :=
    funext (action_eq_action_zero_add h t g)
  rw [this]
  exact (𝒢.configurationAction g : X →L[ℝ] X).hasFDerivAt.const_add _

theorem contDiff_infinitesimalAction_uncurry (h : 𝒢.IsAdmissible) : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.infinitesimalAction z.1 z.2 := by
  have H : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × X) (ξ : L) => 𝒢.action z.1 (𝒢.expMap ξ) z.2) :=
    h.contDiff_act_exp.comp (by fun_prop : ContDiff ℝ ∞ fun p : (ℝ × X) × L => (p.2, p.1.1, p.1.2))
  exact H.fderiv (contDiff_const (c := (0 : L))) coe_top_add_one_le_coe_top

theorem contDiff_configurationAction_expMap (h : 𝒢.IsAdmissible) : ContDiff ℝ ∞ fun ξ => (𝒢.configurationAction (𝒢.expMap ξ) : X →L[ℝ] X) := by
  have H : ContDiff ℝ ∞ (Function.uncurry fun (ξ : L) (y : X) => 𝒢.action 0 (𝒢.expMap ξ) y) :=
    h.contDiff_act_exp.comp (by fun_prop : ContDiff ℝ ∞ fun p : L × X => (p.1, (0 : ℝ), p.2))
  have H2 := H.fderiv (contDiff_const (c := (0 : X))) coe_top_add_one_le_coe_top
  convert H2 using 1
  funext ξ
  exact ((hasFDerivAt_action h 0 (𝒢.expMap ξ) 0).fderiv).symm

theorem contDiff_action_uncurry (h : 𝒢.IsAdmissible) (g : G) : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.action z.1 g z.2 := by
  have H : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.action z.1 g 0 + (𝒢.configurationAction g : X →L[ℝ] X) z.2 :=
    ((h.contDiff_act_zero g).comp contDiff_fst).add ((𝒢.configurationAction g : X →L[ℝ] X).contDiff.comp contDiff_snd)
  convert H using 1
  funext z
  exact action_eq_action_zero_add h z.1 g z.2

theorem contDiffAt_fieldEquation (h : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.domain) :
    ContDiffAt ℝ ∞ (𝒢.fieldEquation t) x := by
  have hF : ContDiffAt ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) (t, x) :=
    h.contDiffOn_equation.contDiffAt (h.isOpen_domain.mem_nhds hz)
  exact hF.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun y : X => (t, y)) x)

theorem hasFDerivAt_fieldEquation (h : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.domain) :
    HasFDerivAt (𝒢.fieldEquation t) (𝒢.linearizedEquation t x) x :=
  ((contDiffAt_fieldEquation h hz).differentiableAt (by simp)).hasFDerivAt

theorem continuousAt_linearizedEquation (h : 𝒢.IsAdmissible) (z : ℝ × X) (hz : z ∈ 𝒢.domain) :
    ContinuousAt (fun z : ℝ × X => 𝒢.linearizedEquation z.1 z.2) z := by
  have hF : ContDiffAt ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) z := h.contDiffOn_equation.contDiffAt (h.isOpen_domain.mem_nhds hz)
  have hF' : ContDiffAt ℝ ∞ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2)
      ((fun p : (ℝ × X) × X => (p.1.1, p.2)) (z, z.2)) := hF
  have H0 := hF'.comp (z, z.2) (by fun_prop : ContDiffAt ℝ ∞ (fun p : (ℝ × X) × X => (p.1.1, p.2)) (z, z.2))
  have H : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × X) (y : X) => 𝒢.fieldEquation w.1 y) (z, z.2) := H0
  exact (H.fderiv (g := fun w : ℝ × X => w.2) (m := 0) contDiffAt_snd zero_add_one_le_coe_top).continuousAt

theorem continuousOn_deformationOperator (h : 𝒢.IsAdmissible) : ContinuousOn (fun z : ℝ × X => 𝒢.deformationOperator z.1 z.2) 𝒢.domain := by
  intro z hz
  have h1 := (continuousAt_linearizedEquation h z hz).continuousWithinAt (s := 𝒢.domain)
  have h2 := h.continuousOn_gaugeFixing z hz
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp_continuousWithinAt (h1.prodMk h2)

theorem contDiff_action_expMap (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) :
    ContDiff ℝ ∞ fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x :=
  h.contDiff_act_exp.comp (by fun_prop : ContDiff ℝ ∞ fun ξ : L => (ξ, t, x))

theorem hasFDerivAt_action_expMap_zero (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) :
    HasFDerivAt (fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) (𝒢.infinitesimalAction t x) 0 :=
  (((contDiff_action_expMap h t x).differentiable (by simp)) 0).hasFDerivAt

theorem action_expMap_zero (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) : 𝒢.action t (𝒢.expMap 0) x = x := by
  rw [h.exp_zero, h.act_one]

theorem linearizedEquation_comp_infinitesimalAction_of_eq_zero (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (hz : (t, x) ∈ 𝒢.domain) (h0 : 𝒢.fieldEquation t x = 0) :
    𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 := by
  have hF' : HasFDerivAt (𝒢.fieldEquation t) (𝒢.linearizedEquation t x) (𝒢.action t (𝒢.expMap 0) x) := by
    rw [action_expMap_zero h]; exact hasFDerivAt_fieldEquation h hz
  have H := hF'.comp (0 : L) (hasFDerivAt_action_expMap_zero h t x)
  have hc : (𝒢.fieldEquation t ∘ fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) = fun _ => 0 := by
    funext ξ
    simp only [Function.comp_apply]
    rw [h.equation_act t x _ hz, h0, map_zero]
  rw [hc] at H
  exact H.unique (hasFDerivAt_const 0 0)

theorem linearizedEquation_action_comp_configurationAction (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) (hz : (t, x) ∈ 𝒢.domain) :
    𝒢.linearizedEquation t (𝒢.action t g x) ∘L (𝒢.configurationAction g : X →L[ℝ] X) = (𝒢.equationAction g : Y →L[ℝ] Y) ∘L 𝒢.linearizedEquation t x := by
  have hz' := h.act_mem_domain t x g hz
  have H1 := (hasFDerivAt_fieldEquation h hz').comp x (hasFDerivAt_action h t g x)
  have H2 := (𝒢.equationAction g : Y →L[ℝ] Y).hasFDerivAt.comp x (hasFDerivAt_fieldEquation h hz)
  have hev : (𝒢.fieldEquation t ∘ fun y => 𝒢.action t g y) =ᶠ[𝓝 x] ((𝒢.equationAction g : Y →L[ℝ] Y) ∘ 𝒢.fieldEquation t) := by
    have : ∀ᶠ y in 𝓝 x, (t, y) ∈ 𝒢.domain :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (h.isOpen_domain.mem_nhds hz)
    filter_upwards [this] with y hy
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact h.equation_act t y g hy
  exact H1.unique (H2.congr_of_eventuallyEq hev)

theorem deformationOperator_action (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) (hz : (t, x) ∈ 𝒢.domain) :
    𝒢.deformationOperator t (𝒢.action t g x) = conjugate (𝒢.configurationAction g) ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)) (𝒢.deformationOperator t x) := by
  ext1 w
  obtain ⟨v, rfl⟩ : ∃ v, w = 𝒢.configurationAction g v := ⟨(𝒢.configurationAction g).symm w, by simp⟩
  have h1 := congrArg (fun A => A v) (linearizedEquation_action_comp_configurationAction h t x g hz)
  have h2 := h.gaugeFixing_act t x g v hz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
  simp [conjugate, ParametrizedGaugeSystem.deformationOperator, h1, h2]

end OrbitTangentSpace
end MonopoleEquations
