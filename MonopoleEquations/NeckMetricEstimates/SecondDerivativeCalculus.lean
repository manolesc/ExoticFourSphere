import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.ProfileSecondDerivLowerBound

section
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem isSmoothNear_fderiv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : E → A} {x : E} (h : IsSmoothNear f x) :
    IsSmoothNear (fderiv ℝ f) x := by
  filter_upwards [h] with z hz
  exact hz.fderiv_right (by simp)

theorem eventually_differentiableAt_of_isSmoothNear {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : E → A} {x : E} (h : IsSmoothNear f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [h] with z hz
  exact hz.differentiableAt (by simp)

theorem isSmoothNear_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : E' → A} {h : E → E'} {x : E}
    (hF : IsSmoothNear F (h x)) (hh : IsSmoothNear h x) : IsSmoothNear (fun y => F (h y)) x := by
  have hc : ContinuousAt h x := hh.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hh] with y h1 h2
  exact h1.comp y h2

theorem isSmoothNear_of_contDiff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : E → A} (hf : ContDiff ℝ ∞ f) (x : E) :
    IsSmoothNear f x := Eventually.of_forall fun _ => hf.contDiffAt

theorem isSmoothNear_add {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.add h2

theorem isSmoothNear_sub {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.sub h2

theorem isSmoothNear_mul {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.mul h2

theorem fderiv_eq_and_second_fderiv_eq_of_eqOn_open {f g : E → ℝ} {x : E} {U : Set E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) (hU : IsOpen U)
    (hx : x ∈ closure U) (h : ∀ᶠ q in 𝓝 x, q ∈ U → f q = g q) :
    fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have h1 : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g := by
    refine ((mem_closure_iff_frequently.1 hx).and_eventually h.eventually_nhds).mono ?_
    rintro y ⟨hy, hy'⟩
    filter_upwards [hy', hU.mem_nhds hy] with z h1 h2 using h1 h2
  refine ⟨tendsto_nhds_unique_of_frequently_eq (isSmoothNear_fderiv hf).self_of_nhds.continuousAt
    (isSmoothNear_fderiv hg).self_of_nhds.continuousAt (h1.mono fun y hy => hy.fderiv_eq),
    tendsto_nhds_unique_of_frequently_eq (isSmoothNear_fderiv (isSmoothNear_fderiv hf)).self_of_nhds.continuousAt
    (isSmoothNear_fderiv (isSmoothNear_fderiv hg)).self_of_nhds.continuousAt (h1.mono fun y hy => hy.fderiv.fderiv_eq)⟩

theorem second_fderiv_add_apply {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y => f y + g y) x v w =
      fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ g) x v w := by
  have e : (fderiv ℝ fun y => f y + g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [eventually_differentiableAt_of_isSmoothNear hf, eventually_differentiableAt_of_isSmoothNear hg] with y h1 h2 using fderiv_fun_add h1 h2
  rw [e.fderiv_eq, fderiv_fun_add (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_fderiv hf)).self_of_nhds (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_fderiv hg)).self_of_nhds]
  rfl

theorem fderiv_comp_affine_add_const {T : E' → ℝ} {ψ : E → E'} (L : E →L[ℝ] E') (hψ : ∀ y, HasFDerivAt ψ L y) {x : E}
    (hT : IsSmoothNear T (ψ x)) (k : ℝ) (v w : E) :
    fderiv ℝ (fun y => T (ψ y) + k) x v = fderiv ℝ T (ψ x) (L v) ∧
    fderiv ℝ (fderiv ℝ fun y => T (ψ y) + k) x v w = fderiv ℝ (fderiv ℝ T) (ψ x) (L v) (L w) := by
  have e : (fderiv ℝ fun y => T (ψ y) + k) =ᶠ[𝓝 x] fun y => (fderiv ℝ T (ψ y)).comp L := by
    filter_upwards [(hψ x).continuousAt.eventually (eventually_differentiableAt_of_isSmoothNear hT)] with y h1
    exact ((h1.hasFDerivAt.comp y (hψ y)).add_const k).fderiv
  refine ⟨by rw [e.eq_of_nhds]; rfl, ?_⟩
  have h2 := ((eventually_differentiableAt_of_isSmoothNear (isSmoothNear_fderiv hT)).self_of_nhds.hasFDerivAt.comp x (hψ x)).clm_comp (hasFDerivAt_const L x)
  rw [e.fderiv_eq]
  have := h2.fderiv
  simp only [Function.comp_def] at this
  rw [this]
  simp

theorem second_fderiv_eq_deriv_deriv_mul {g : ℝ → ℝ} {y : ℝ} (hg : IsSmoothNear g y) (v w : ℝ) :
    fderiv ℝ (fderiv ℝ g) y v w = deriv (deriv g) y * v * w := by
  have h1 := (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_fderiv hg)).self_of_nhds.hasFDerivAt
  have h2 := (h1.clm_apply (hasFDerivAt_const (1 : ℝ) y)).fderiv
  have e : deriv g = fun z => fderiv ℝ g z 1 := rfl
  have h3 : deriv (deriv g) y = fderiv ℝ (fderiv ℝ g) y 1 1 := by
    rw [e, ← fderiv_apply_one_eq_deriv, h2]; simp
  rw [h3]
  have : fderiv ℝ (fderiv ℝ g) y v w = fderiv ℝ (fderiv ℝ g) y (v • (1 : ℝ)) (w • (1 : ℝ)) := by simp
  rw [this, map_smul, map_smul]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem second_fderiv_comp_linear_apply {g : ℝ → ℝ} {ψ : E → ℝ} (L : E →L[ℝ] ℝ) (hψ : ∀ y, HasFDerivAt ψ L y) {x : E}
    (hg : IsSmoothNear g (ψ x)) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y => g (ψ y)) x v w = deriv (deriv g) (ψ x) * L v * L w := by
  have := (fderiv_comp_affine_add_const L hψ hg 0 v w).2
  simp only [add_zero] at this
  rw [this, second_fderiv_eq_deriv_deriv_mul hg]

theorem abs_fderiv_fderiv_apply_le_of_norm_iteratedFDeriv_le (f : E → ℝ) (x : E) {C : ℝ} (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ ≤ C) (v w : E) :
    |fderiv ℝ f x v| ≤ C * ‖v‖ ∧ |fderiv ℝ (fderiv ℝ f) x v w| ≤ C * ‖v‖ * ‖w‖ := by
  constructor
  · have h1 := h 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    exact ((fderiv ℝ f x).le_opNorm v).trans (by gcongr)
  · have h1 := h 2 le_rfl
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h1
    exact ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ v w).trans (by gcongr)
end

def affineRescale (a b β : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / a, 1 + (q.2 - b) / β)

theorem fderiv_eq_of_eventuallyEq_comp_affineRescale {f T : ℝ × ℝ → ℝ} {a b β k : ℝ} {U : Set (ℝ × ℝ)} (ha : a ≠ 0) (hf : IsSmoothNear f (a, b))
    (hT : IsSmoothNear T (1, 1)) (hU : IsOpen U) (hx : (a, b) ∈ closure U)
    (h : ∀ᶠ q in 𝓝 (a, b), q ∈ U → f q = T (affineRescale a b β q) + k) (s t s' t' : ℝ) :
    fderiv ℝ f (a, b) (s, t) = fderiv ℝ T (1, 1) (s / a, t / β) ∧
    fderiv ℝ (fderiv ℝ f) (a, b) (s, t) (s', t') =
      fderiv ℝ (fderiv ℝ T) (1, 1) (s / a, t / β) (s' / a, t' / β) := by
  have e : affineRescale a b β (a, b) = (1, 1) := by simp [affineRescale, ha]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (β⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ s t, L (s, t) = (s / a, t / β) := fun s t => by simp [L, div_eq_inv_mul]
  have e2 : affineRescale a b β = fun q => (0, 1 - b / β) + L q := by
    funext ⟨s, t⟩
    rw [hL]; simp [affineRescale]; ring
  have hψ : ∀ y, HasFDerivAt (affineRescale a b β) L y := fun y => by
    rw [e2]; exact L.hasFDerivAt.const_add _
  have hs : IsSmoothNear (affineRescale a b β) (a, b) := isSmoothNear_of_contDiff (by rw [e2]; exact contDiff_const.add L.contDiff) _
  rw [← e] at hT
  have hg : IsSmoothNear (fun q => T (affineRescale a b β q) + k) (a, b) :=
    isSmoothNear_add (isSmoothNear_comp hT hs) (isSmoothNear_of_contDiff contDiff_const _)
  obtain ⟨h1, h2⟩ := fderiv_eq_and_second_fderiv_eq_of_eqOn_open hf hg hU hx h
  obtain ⟨h3, h4⟩ := fderiv_comp_affine_add_const L hψ hT k (s, t) (s', t')
  rw [h1, h2, h3, h4, e, hL, hL]
  exact ⟨rfl, rfl⟩

theorem mem_closure_setOf_snd_lt (a b : ℝ) : (a, b) ∈ closure {q : ℝ × ℝ | q.2 < b} := by
  have : {q : ℝ × ℝ | q.2 < b} = univ ×ˢ Iio b := by ext q; simp
  rw [this, closure_prod_eq, closure_Iio]; simp

theorem mem_closure_setOf_lt_snd (a b : ℝ) : (a, b) ∈ closure {q : ℝ × ℝ | b < q.2} := by
  have : {q : ℝ × ℝ | b < q.2} = univ ×ˢ Ioi b := by ext q; simp
  rw [this, closure_prod_eq, closure_Ioi]; simp

end MonopoleEquations.ProfileSecondDerivLowerBound
