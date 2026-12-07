import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.SuperpositionOperator
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open scoped Topology ContDiff
open Set Filter Function Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

universe u

abbrev SymmetricUnitInterval : Type := Icc (-1 : ℝ) 1

lemma SymmetricUnitInterval.neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

scoped instance instZeroSymmetricUnitInterval : Zero SymmetricUnitInterval := ⟨⟨0, by norm_num, by norm_num⟩⟩
scoped instance instOneSymmetricUnitInterval : One SymmetricUnitInterval := ⟨⟨1, by norm_num, by norm_num⟩⟩

@[simp] lemma SymmetricUnitInterval.coe_zero : ((0 : SymmetricUnitInterval) : ℝ) = 0 := rfl
@[simp] lemma SymmetricUnitInterval.coe_one : ((1 : SymmetricUnitInterval) : ℝ) = 1 := rfl

variable {E : Type u} [NormedAddCommGroup E]

def extendToReal (η : C(SymmetricUnitInterval, E)) : ℝ → E := IccExtend SymmetricUnitInterval.neg_one_le_one η

lemma continuous_extendToReal (η : C(SymmetricUnitInterval, E)) : Continuous (extendToReal η) := η.continuous.Icc_extend'

@[simp] lemma extendToReal_apply_coe (η : C(SymmetricUnitInterval, E)) (t : SymmetricUnitInterval) : extendToReal η t = η t := IccExtend_val SymmetricUnitInterval.neg_one_le_one η t

lemma norm_extendToReal_le (η : C(SymmetricUnitInterval, E)) (s : ℝ) : ‖extendToReal η s‖ ≤ ‖η‖ := by
  rw [extendToReal, IccExtend_apply]
  exact η.norm_coe_le_norm _

lemma extendToReal_comp {E' : Type*} [TopologicalSpace E'] (Fc : C(E, E')) (η : C(SymmetricUnitInterval, E)) (s : ℝ) :
    IccExtend SymmetricUnitInterval.neg_one_le_one (Fc.comp η) s = Fc (extendToReal η s) := rfl

lemma extendToReal_eventuallyEq_of_mem_Ioo (η : C(SymmetricUnitInterval, E)) {g : ℝ → E} (hg : ∀ s : SymmetricUnitInterval, g s = η s) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : extendToReal η =ᶠ[𝓝 s] g := by
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with σ hσ
  have h := hg ⟨σ, hσ⟩
  rw [← extendToReal_apply_coe] at h
  exact h.symm

variable [NormedSpace ℝ E]

variable (E) in
def primitiveOperator : C(SymmetricUnitInterval, E) →L[ℝ] C(SymmetricUnitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun η => ⟨fun t : SymmetricUnitInterval => ∫ s in (0 : ℝ)..t, extendToReal η s,
        (intervalIntegral.continuous_primitive
          (fun a b => (continuous_extendToReal η).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun η₁ η₂ => by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add ((continuous_extendToReal η₁).intervalIntegrable _ _)
          ((continuous_extendToReal η₂).intervalIntegrable _ _)]
        rfl
      map_smul' := fun c η => by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [← intervalIntegral.integral_smul]
        rfl }
    1 fun η => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      calc ‖∫ s in (0 : ℝ)..t, extendToReal η s‖ ≤ ‖η‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => norm_extendToReal_le η s
        _ ≤ ‖η‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [sub_zero]
            exact abs_le.mpr t.2
        _ = ‖η‖ := mul_one _

variable (E) in
def constPathCLM : E →L[ℝ] C(SymmetricUnitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const SymmetricUnitInterval x
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
    1 fun x => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t; exact le_rfl

@[simp] lemma constPathCLM_apply (x : E) (t : SymmetricUnitInterval) : constPathCLM E x t = x := rfl

lemma primitiveOperator_apply (η : C(SymmetricUnitInterval, E)) (t : SymmetricUnitInterval) : primitiveOperator E η t = ∫ s in (0 : ℝ)..t, extendToReal η s := rfl

section

variable {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem contDiffAt_of_implicit_solution {f : E₁ × E₂ → G} {n : WithTop ℕ∞} {ψ : E₁ → E₂} {p : E₁}
    (hf : ContDiffAt ℝ n f (p, ψ p)) (hn : n ≠ 0) (hψ : ContinuousAt ψ p)
    (hsol : ∀ᶠ q in 𝓝 p, f (q, ψ q) = f (p, ψ p))
    (hinv : (fderiv ℝ f (p, ψ p) ∘L .inr ℝ E₁ E₂).IsInvertible) : ContDiffAt ℝ n ψ p := by
  have hT : Tendsto (fun q => (q, ψ q)) (𝓝 p) (𝓝 (p, ψ p)) :=
    (continuous_id.tendsto p).prodMk_nhds hψ
  have heq : ∀ᶠ q in 𝓝 p, hf.implicitFunction hn hinv q = ψ q := by
    filter_upwards [hsol, hT.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hinv)]
      with q h1 h2 using h2.1 h1
  exact (hf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq
    (heq.mono fun q h => h.symm)

end

section

variable (Fc : C(E, E)) {n : ℕ∞}

def integralCurveEquation (p : (E × ℝ) × C(SymmetricUnitInterval, E)) : C(SymmetricUnitInterval, E) :=
  p.2 - constPathCLM E p.1.1 - p.1.2 • primitiveOperator E (Fc.comp p.2)

lemma integralCurveEquation_eq_zero_iff {p : (E × ℝ) × C(SymmetricUnitInterval, E)} :
    integralCurveEquation Fc p = 0 ↔ ∀ s : SymmetricUnitInterval, p.2 s = p.1.1 + p.1.2 • ∫ σ in (0 : ℝ)..s, Fc (extendToReal p.2 σ) := by
  rw [integralCurveEquation, sub_sub, sub_eq_zero, ContinuousMap.ext_iff]
  refine forall_congr' fun s => ?_
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, constPathCLM_apply, primitiveOperator_apply]
  rfl

variable {Fc}

lemma contDiff_integralCurveEquation (hF : ContDiff ℝ n Fc) : ContDiff ℝ n (integralCurveEquation Fc) :=
  (contDiff_snd.sub ((constPathCLM E).contDiff.comp (contDiff_fst.comp contDiff_fst))).sub
    ((contDiff_snd.comp contDiff_fst).smul
      ((primitiveOperator E).contDiff.comp ((SuperpositionOperator.contDiff_comp Fc hF).comp contDiff_snd)))

lemma integralCurveEquation_zero_const (x₀ : E) : integralCurveEquation Fc ((x₀, 0), ContinuousMap.const SymmetricUnitInterval x₀) = 0 := by
  rw [integralCurveEquation_eq_zero_iff]
  intro s
  simp

lemma fderiv_integralCurveEquation_comp_inr (hF : ContDiff ℝ n Fc) (hn : (n : WithTop ℕ∞) ≠ 0) (x x₀ : E) :
    fderiv ℝ (integralCurveEquation Fc) ((x, 0), ContinuousMap.const SymmetricUnitInterval x₀) ∘L .inr ℝ (E × ℝ) C(SymmetricUnitInterval, E) =
      ContinuousLinearMap.id ℝ C(SymmetricUnitInterval, E) := by
  set γ₀ : C(SymmetricUnitInterval, E) := ContinuousMap.const SymmetricUnitInterval x₀
  have h1 : HasFDerivAt (fun γ : C(SymmetricUnitInterval, E) => integralCurveEquation Fc ((x, 0), γ))
      (ContinuousLinearMap.id ℝ C(SymmetricUnitInterval, E)) γ₀ := by
    have : (fun γ : C(SymmetricUnitInterval, E) => integralCurveEquation Fc ((x, 0), γ)) = fun γ => γ - constPathCLM E x := by
      funext γ; simp [integralCurveEquation]
    rw [this]
    exact (hasFDerivAt_id γ₀).sub_const _
  have hd : DifferentiableAt ℝ (integralCurveEquation Fc) ((x, 0), γ₀) :=
    ((contDiff_integralCurveEquation hF).differentiable hn).differentiableAt
  have h2 : HasFDerivAt (fun γ : C(SymmetricUnitInterval, E) => integralCurveEquation Fc ((x, 0), γ))
      (fderiv ℝ (integralCurveEquation Fc) ((x, 0), γ₀) ∘L .inr ℝ (E × ℝ) C(SymmetricUnitInterval, E)) γ₀ :=
    hd.hasFDerivAt.comp γ₀ (hasFDerivAt_prodMk_right ((x, (0 : ℝ))) γ₀)
  exact h2.unique h1

end

section

variable [CompleteSpace E]

lemma hasDerivAt_integral_extendToReal (η : C(SymmetricUnitInterval, E)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, extendToReal η s) (extendToReal η t) t :=
  ((continuous_extendToReal η).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg b) hb

lemma mem_symmetricUnitInterval_of_abs_le {a : ℝ} (ha : |a| ≤ 1) : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp ha

lemma abs_le_one_of_mem_symmetricUnitInterval (s : SymmetricUnitInterval) : |(s : ℝ)| ≤ 1 := abs_le.mpr s.2

theorem exists_local_flow_contDiff {F : E → E} {n : ℕ∞} (hF : ContDiff ℝ n F) (hn : 1 ≤ n)
    (x₀ : E) :
    ∃ ε > (0 : ℝ), ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ φ : ℝ × E → E,
      ContDiffOn ℝ n φ (Ioo (-ε) ε ×ˢ U) ∧ (∀ x ∈ U, φ (0, x) = x) ∧
        ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => φ (s, x)) (F (φ (t, x))) t := by
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    WithTop.coe_ne_zero.mpr (ENat.one_le_iff_ne_zero.mp hn)
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  let Fc : C(E, E) := ⟨F, hF.continuous⟩
  have hFc : ContDiff ℝ n Fc := hF
  let Φ : (E × ℝ) × C(SymmetricUnitInterval, E) → C(SymmetricUnitInterval, E) := integralCurveEquation Fc
  have hΦ : ContDiff ℝ n Φ := contDiff_integralCurveEquation hFc
  let γ₀ : C(SymmetricUnitInterval, E) := ContinuousMap.const SymmetricUnitInterval x₀
  let p₀ : E × ℝ := (x₀, 0)
  have hΦ0 : Φ (p₀, γ₀) = 0 := integralCurveEquation_zero_const x₀
  have cdf : ContDiffAt ℝ n Φ (p₀, γ₀) := hΦ.contDiffAt
  have hinv : (fderiv ℝ Φ (p₀, γ₀) ∘L .inr ℝ (E × ℝ) C(SymmetricUnitInterval, E)).IsInvertible := by
    rw [fderiv_integralCurveEquation_comp_inr hFc hn0]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  set ψ : E × ℝ → C(SymmetricUnitInterval, E) := cdf.implicitFunction hn0 hinv with hψdef
  have hψ0 : ψ p₀ = γ₀ := cdf.implicitFunction_apply_self hn0 hinv
  have hsol : ∀ᶠ p in 𝓝 p₀, Φ (p, ψ p) = 0 :=
    (cdf.eventually_apply_implicitFunction hn0 hinv).mono fun p hp => hp.trans hΦ0
  have huniq : ∀ᶠ v in 𝓝 (p₀, γ₀), Φ v = 0 → ψ v.1 = v.2 :=
    (cdf.eventually_apply_eq_iff_implicitFunction hn0 hinv).mono fun v hv h =>
      hv.1 (h.trans hΦ0.symm)
  have hψn : ContDiffAt ℝ n ψ p₀ := cdf.contDiffAt_implicitFunction hn0 hinv
  have hT : Tendsto (fun p => (p, ψ p)) (𝓝 p₀) (𝓝 (p₀, γ₀)) := by
    rw [← hψ0]
    exact (continuous_id.tendsto p₀).prodMk_nhds hψn.continuousAt
  have hcont : ∀ᶠ p in 𝓝 p₀, ContinuousAt ψ p :=
    ((hψn.of_le hn1).eventually (by simp)).mono fun p hp => hp.continuousAt
  have hinv' : ∀ᶠ p in 𝓝 p₀,
      (fderiv ℝ Φ (p, ψ p) ∘L .inr ℝ (E × ℝ) C(SymmetricUnitInterval, E)).IsInvertible := by
    have hopen : IsOpen {L : C(SymmetricUnitInterval, E) →L[ℝ] C(SymmetricUnitInterval, E) | L.IsInvertible} :=
      ContinuousLinearEquiv.isOpen
    have hc : Continuous fun v => fderiv ℝ Φ v ∘L .inr ℝ (E × ℝ) C(SymmetricUnitInterval, E) :=
      (hΦ.continuous_fderiv hn0).clm_comp continuous_const
    exact hT.eventually ((hopen.preimage hc).mem_nhds hinv)
  have hsmooth : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n ψ p := by
    filter_upwards [hcont, hsol.eventually_nhds, hinv'] with p hc hs hi
    refine contDiffAt_of_implicit_solution hΦ.contDiffAt hn0 hc ?_ hi
    exact hs.mono fun q hq => by rw [hq, hs.self_of_nhds]
  obtain ⟨r₁, hr₁, huniq'⟩ : ∃ r₁ > 0, ∀ p ∈ ball p₀ r₁, ∀ γ ∈ ball γ₀ r₁,
      Φ (p, γ) = 0 → ψ p = γ := by
    obtain ⟨r₁, hr₁, h⟩ := Metric.eventually_nhds_iff_ball.mp huniq
    refine ⟨r₁, hr₁, fun p hp γ hγ hΦ => h (p, γ) ?_ hΦ⟩
    rw [← ball_prod_same]
    exact ⟨hp, hγ⟩
  have hclose : ∀ᶠ p in 𝓝 p₀, dist (ψ p) γ₀ < r₁ := by
    have : Tendsto ψ (𝓝 p₀) (𝓝 γ₀) := hψ0 ▸ hψn.continuousAt
    exact this (ball_mem_nhds γ₀ hr₁)
  obtain ⟨r, hr, hP⟩ : ∃ r > 0, ∀ p ∈ ball p₀ r,
      ContDiffAt ℝ n ψ p ∧ Φ (p, ψ p) = 0 ∧ dist (ψ p) γ₀ < r₁ ∧ dist p p₀ < r₁ :=
    Metric.eventually_nhds_iff_ball.mp
      (hsmooth.and (hsol.and (hclose.and (ball_mem_nhds p₀ hr₁))))
  have hmem : ∀ x ∈ ball x₀ r, ∀ t : ℝ, |t| < r → (x, t) ∈ ball p₀ r := by
    intro x hx t ht
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx, by rwa [Real.dist_eq, sub_zero]⟩
  have htraj : ∀ p ∈ ball p₀ r, ∀ s : SymmetricUnitInterval,
      ψ p s = p.1 + p.2 • ∫ σ in (0 : ℝ)..s, F (extendToReal (ψ p) σ) :=
    fun p hp => (integralCurveEquation_eq_zero_iff Fc).mp (hP p hp).2.1
  have hderiv : ∀ p ∈ ball p₀ r, ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (extendToReal (ψ p)) (p.2 • F (extendToReal (ψ p) s)) s := by
    intro p hp s hs
    have h1 : HasDerivAt (fun u : ℝ => p.1 + p.2 • ∫ σ in (0 : ℝ)..u, F (extendToReal (ψ p) σ))
        (p.2 • F (extendToReal (ψ p) s)) s :=
      ((hasDerivAt_integral_extendToReal (Fc.comp (ψ p)) s).const_smul p.2).const_add p.1
    exact h1.congr_of_eventuallyEq
      (extendToReal_eventuallyEq_of_mem_Ioo (ψ p) (fun s' => (htraj p hp s').symm) hs)
  have hrep : ∀ p ∈ ball p₀ r, ∀ s₀ : ℝ, |s₀| ≤ 1 → ∀ σ : SymmetricUnitInterval,
      ψ (p.1, p.2 * s₀) σ = extendToReal (ψ p) (s₀ * σ) := by
    intro p hp s₀ hs₀
    have hJ : ∀ σ : SymmetricUnitInterval, s₀ * σ ∈ Icc (-1 : ℝ) 1 := fun σ =>
      mem_symmetricUnitInterval_of_abs_le (abs_mul_le_one hs₀ (abs_le_one_of_mem_symmetricUnitInterval σ))
    let η : C(SymmetricUnitInterval, E) := ⟨fun σ => extendToReal (ψ p) (s₀ * σ),
      (continuous_extendToReal _).comp (continuous_const.mul continuous_subtype_val)⟩
    have hη : Φ ((p.1, p.2 * s₀), η) = 0 := by
      rw [integralCurveEquation_eq_zero_iff]
      intro σ
      change extendToReal (ψ p) (s₀ * σ) = p.1 + (p.2 * s₀) • ∫ ρ in (0 : ℝ)..σ, F (extendToReal η ρ)
      have hI : ∫ ρ in (0 : ℝ)..σ, F (extendToReal η ρ) = ∫ ρ in (0 : ℝ)..σ, F (extendToReal (ψ p) (s₀ * ρ)) := by
        refine intervalIntegral.integral_congr fun ρ hρ => ?_
        have hρ' : ρ ∈ Icc (-1 : ℝ) 1 :=
          uIcc_subset_Icc (mem_symmetricUnitInterval_of_abs_le (by norm_num)) σ.2 hρ
        change F (extendToReal η ρ) = F (extendToReal (ψ p) (s₀ * ρ))
        rw [extendToReal, IccExtend_of_mem SymmetricUnitInterval.neg_one_le_one η hρ']
        rfl
      have h3 : s₀ • ∫ ρ in (0 : ℝ)..σ, F (extendToReal (ψ p) (s₀ * ρ)) =
          ∫ ρ in s₀ * 0..s₀ * σ, F (extendToReal (ψ p) ρ) :=
        intervalIntegral.smul_integral_comp_mul_left (f := fun y => F (extendToReal (ψ p) y)) s₀
      rw [hI, mul_smul, h3, mul_zero]
      have h4 := htraj p hp ⟨_, hJ σ⟩
      rw [← extendToReal_apply_coe (ψ p)] at h4
      exact h4
    have h1 : (p.1, p.2 * s₀) ∈ ball p₀ r₁ := by
      have hp' := (hP p hp).2.2.2
      rw [Prod.dist_eq, max_lt_iff] at hp'
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hp'.1, lt_of_le_of_lt ?_ hp'.2⟩
      rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hs₀
    have h2 : η ∈ ball γ₀ r₁ := by
      refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr fun σ => ?_) (hP p hp).2.2.1
      change dist (extendToReal (ψ p) (s₀ * σ)) x₀ ≤ dist (ψ p) γ₀
      have h5 := (ψ p).dist_apply_le_dist (g := γ₀) ⟨_, hJ σ⟩
      rw [← extendToReal_apply_coe (ψ p)] at h5
      exact h5
    intro σ
    rw [huniq' _ h1 η h2 hη]
    rfl
  let φ : ℝ × E → E := fun q => ψ (q.2, q.1) 1
  refine ⟨r, hr, ball x₀ r, isOpen_ball, mem_ball_self hr, φ, ?_, ?_, ?_⟩
  · intro q hq
    have hq' : (q.2, q.1) ∈ ball p₀ r := hmem q.2 hq.2 q.1 (abs_lt.mpr hq.1)
    have h1 : ContDiffAt ℝ n (fun q : ℝ × E => ψ (q.2, q.1)) q :=
      ContDiffAt.comp (f := fun q : ℝ × E => (q.2, q.1)) q (hP _ hq').1
        (contDiff_snd.prodMk contDiff_fst).contDiffAt
    exact ((ContinuousMap.evalCLM ℝ (1 : SymmetricUnitInterval)).contDiff.contDiffAt.comp q h1).contDiffWithinAt
  · intro x hx
    have hp : (x, (0 : ℝ)) ∈ ball p₀ r := hmem x hx 0 (by simpa using hr)
    have := htraj (x, 0) hp 1
    simpa using this
  · intro x hx t ht
    have htabs : |t| < r := abs_lt.mpr ht
    set t' : ℝ := (|t| + r) / 2 with ht'def
    have ht'0 : 0 < t' := by positivity
    have htt' : |t| < t' := by rw [ht'def]; linarith
    have ht'r : t' < r := by rw [ht'def]; linarith
    have hp' : (x, t') ∈ ball p₀ r := hmem x hx t' (by rwa [abs_of_pos ht'0])
    have hloc : ∀ u : ℝ, |u| < t' → φ (u, x) = extendToReal (ψ (x, t')) (u / t') := by
      intro u hu
      have hs₀ : |u / t'| ≤ 1 := by
        rw [abs_div, abs_of_pos ht'0]
        exact (div_le_one ht'0).mpr hu.le
      have h := hrep (x, t') hp' (u / t') hs₀ 1
      have e1 : t' * (u / t') = u := by field_simp
      have e2 : u / t' * ((1 : SymmetricUnitInterval) : ℝ) = u / t' := by rw [SymmetricUnitInterval.coe_one, mul_one]
      rw [e1, e2] at h
      exact h
    have hev : (fun s => φ (s, x)) =ᶠ[𝓝 t] ((extendToReal (ψ (x, t'))) ∘ fun u => id u / t') := by
      filter_upwards [Ioo_mem_nhds (show -t' < t by linarith [neg_abs_le t])
        (show t < t' from lt_of_le_of_lt (le_abs_self t) htt')] with u hu
      exact hloc u (abs_lt.mpr hu)
    have hd := hderiv (x, t') hp' (t / t') (by
      constructor
      · rw [lt_div_iff₀ ht'0, neg_one_mul]; linarith [neg_abs_le t]
      · rw [div_lt_one ht'0]; exact lt_of_le_of_lt (le_abs_self t) htt')
    have h := (hd.scomp t ((hasDerivAt_id t).div_const t')).congr_of_eventuallyEq hev
    refine h.congr_deriv ?_
    change (1 / t') • ((t' : ℝ) • F (extendToReal (ψ (x, t')) (t / t'))) = F (φ (t, x))
    rw [smul_smul, one_div, inv_mul_cancel₀ ht'0.ne', one_smul, hloc t htt']

end

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
