import MonopoleEquations.ConnectionsAndCurvature.FactorProjectionTrace
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorProjectionParallel
variable {r s : ℕ}

def traceCLM : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ (InfinitesimalGaugeAlgebra r s)).comp (ContinuousLinearMap.coeLM ℝ))

theorem traceCLM_apply (T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) : traceCLM T = endTrace T := rfl

theorem inner_bracket_self_eq_zero (η ξ : InfinitesimalGaugeAlgebra r s) : ⟪InfinitesimalGaugeAlgebra.bracket η ξ, ξ⟫ = 0 := by
  have h1 := InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket η ξ ξ
  have h2 := real_inner_comm ξ (InfinitesimalGaugeAlgebra.bracket η ξ)
  linarith

theorem natCast_eq_of_dist_lt_half {a b : ℕ} (h : dist (a : ℝ) (b : ℝ) < 1 / 2) : (a : ℝ) = b := by
  rw [Real.dist_eq, abs_lt] at h
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith [h.1]
  · rw [hab]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    linarith [h.2]

theorem endTrace_eventuallyEq_of_idempotent {U : Set RealFourSpace} (hU : IsOpen U) {τ : RealFourSpace → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)}
    (hτ : ContinuousOn τ U) (hp : ∀ x ∈ U, τ x * τ x = τ x) {x : RealFourSpace} (hx : x ∈ U) :
    (fun y => endTrace (τ y)) =ᶠ[𝓝 x] fun _ => endTrace (τ x) := by
  have hc : ContinuousAt (fun y => traceCLM (τ y)) x :=
    traceCLM.continuous.continuousAt.comp (hτ.continuousAt (hU.mem_nhds hx))
  have hev := (Metric.tendsto_nhds.1 hc) (1 / 2) (by norm_num)
  filter_upwards [hev, hU.mem_nhds hx] with y hy hyU
  simp only [traceCLM_apply] at hy
  rw [endTrace_eq_finrank_range_of_idempotent (hp y hyU), endTrace_eq_finrank_range_of_idempotent (hp x hx)] at hy ⊢
  exact natCast_eq_of_dist_lt_half hy

theorem isParallel_const_of_commute {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {U : Set RealFourSpace} {Γ : Connection W} {c : W →L[ℝ] W} (hc : ∀ x ∈ U, ∀ i, Γ x i ∘L c = c ∘L Γ x i) :
    IsParallel e U Γ Γ (fun _ => c) :=
  ⟨contDiffOn_const, fun x hx i => by simp [hc x hx i]⟩

theorem isParallel_sub {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {U : Set RealFourSpace} (hU : IsOpen U) {Γ : Connection W} {κ₁ κ₂ : RealFourSpace → (W →L[ℝ] W)}
    (h1 : IsParallel e U Γ Γ κ₁) (h2 : IsParallel e U Γ Γ κ₂) :
    IsParallel e U Γ Γ (fun x => κ₁ x - κ₂ x) := by
  refine ⟨h1.contDiffOn.sub h2.contDiffOn, fun x hx i => ?_⟩
  have hd1 : DifferentiableAt ℝ κ₁ x :=
    (h1.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hd2 : DifferentiableAt ℝ κ₂ x :=
    (h2.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  rw [Frame.directionalDeriv_sub hd1 hd2, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ← h1.frameDeriv_add_comp_eq_comp x hx i, ← h2.frameDeriv_add_comp_eq_comp x hx i]
  abel

theorem isParallel_mul_factorProjection {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s}
    {π : RealFourSpace → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)} (h : IsParallel e U (adjointConnection A) (adjointConnection A) π) (f : Fin r) :
    IsParallel e U (adjointConnection A) (adjointConnection A) (fun x => π x * factorProjection f) := by
  refine ⟨h.contDiffOn.clm_comp contDiffOn_const, fun x hx i => ?_⟩
  have hd : DifferentiableAt ℝ π x :=
    (h.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have e1 : e.directionalDeriv i (fun y => π y * factorProjection f) x = e.directionalDeriv i π x * factorProjection f := by
    have := Frame.directionalDeriv_clm_comp (e := e) (i := i) hd (differentiableAt_const (factorProjection f))
    simp only [Frame.directionalDeriv_const, ContinuousLinearMap.comp_zero, add_zero] at this
    exact this
  have e2 : (e.directionalDeriv i π x + adjointConnection A x i * π x) * factorProjection f = π x * adjointConnection A x i * factorProjection f :=
    congrArg (· * factorProjection f) (h.frameDeriv_add_comp_eq_comp x hx i)
  have e3 : factorProjection f * adjointConnection A x i = adjointConnection A x i * factorProjection f := factorProjection_comp_bracket f (A x i)
  show e.directionalDeriv i (fun y => π y * factorProjection f) x + adjointConnection A x i * (π x * factorProjection f) = π x * factorProjection f * adjointConnection A x i
  rw [e1, ← mul_assoc, ← add_mul, e2, mul_assoc, mul_assoc, e3]

theorem isParallel_factorProjection {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (f : Fin r) :
    IsParallel e U (adjointConnection A) (adjointConnection A) (fun _ => factorProjection f) :=
  isParallel_const_of_commute fun x _ i => (factorProjection_comp_bracket f (A x i)).symm

theorem covariantDeriv_eq_zero_of_unit_spans_parallel_line {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s}
    {τ : RealFourSpace → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)} (hτ : IsParallel e U (adjointConnection A) (adjointConnection A) τ)
    {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hξ : ContDiffOn ℝ ∞ ξ U) (hn : ∀ x ∈ U, ‖ξ x‖ = 1)
    (hf : ∀ x ∈ U, ∀ w, τ x w = ⟪ξ x, w⟫ • ξ x) : ∀ x ∈ U, covariantDeriv e (adjointConnection A) ξ x = 0 := by
  intro x hx
  have hdξ : DifferentiableAt ℝ ξ x :=
    (hξ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hdτ : DifferentiableAt ℝ τ x :=
    (hτ.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hfix : ∀ y ∈ U, τ y (ξ y) = ξ y := fun y hy => by
    rw [hf y hy, real_inner_self_eq_norm_sq, hn y hy]; simp
  have hev : (fun y => τ y (ξ y)) =ᶠ[𝓝 x] ξ := Filter.eventually_of_mem (hU.mem_nhds hx) hfix
  have key : ∀ i, covariantDerivAlong e (adjointConnection A) i ξ x = 0 := by
    intro i
    have h1 : covariantDerivAlong e (adjointConnection A) i ξ x = τ x (covariantDerivAlong e (adjointConnection A) i ξ x) := by
      have hc : covariantDerivAlong e (adjointConnection A) i (fun y => τ y (ξ y)) x = covariantDerivAlong e (adjointConnection A) i ξ x :=
        (covariantDerivAlong_congr hev i).eq_of_nhds
      have hh := congrArg (fun L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s => L (ξ x)) (hτ.frameDeriv_add_comp_eq_comp x hx i)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at hh
      have hT : covariantDerivAlong e (adjointConnection A) i (fun y => τ y (ξ y)) x = τ x (covariantDerivAlong e (adjointConnection A) i ξ x) := by
        show e.directionalDeriv i (fun y => τ y (ξ y)) x + adjointConnection A x i (τ x (ξ x)) =
          τ x (e.directionalDeriv i ξ x + adjointConnection A x i (ξ x))
        rw [Frame.directionalDeriv_clm_apply hdτ hdξ, map_add, ← hh]
        abel
      exact hc.symm.trans hT
    have h2 : ⟪covariantDerivAlong e (adjointConnection A) i ξ x, ξ x⟫ = 0 := by
      have hconst : (fun y => ⟪ξ y, ξ y⟫) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by
          show ⟪ξ y, ξ y⟫ = 1
          rw [real_inner_self_eq_norm_sq, hn y hy]; norm_num
      have hd0 : e.directionalDeriv i (fun y => ⟪ξ y, ξ y⟫) x = 0 := by
        rw [Frame.directionalDeriv_congr hconst, Frame.directionalDeriv_const]
      rw [Frame.directionalDeriv_inner hdξ hdξ] at hd0
      have h3 := real_inner_comm (e.directionalDeriv i ξ x) (ξ x)
      show ⟪e.directionalDeriv i ξ x + InfinitesimalGaugeAlgebra.bracket (A x i) (ξ x), ξ x⟫ = 0
      rw [inner_add_left, inner_bracket_self_eq_zero]
      linarith
    rw [h1, hf x hx, real_inner_comm, h2, zero_smul]
  unfold covariantDeriv
  simp only [key]
  rfl

end FactorProjectionParallel
end MonopoleEquations
