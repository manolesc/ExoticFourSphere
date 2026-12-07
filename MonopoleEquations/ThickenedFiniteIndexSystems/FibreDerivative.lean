import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionSmoothness

theorem exists_leftInverse_of_injective {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (A : E →L[ℝ] X) (hA : Function.Injective A) :
    ∃ Λ : X →L[ℝ] E, ∀ u, Λ (A u) = u := by
  classical
  let p : Submodule ℝ X := LinearMap.range (A : E →ₗ[ℝ] X)
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional p
  let e : E ≃ₗ[ℝ] p := LinearEquiv.ofInjective (A : E →ₗ[ℝ] X) hA
  let es : p →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : p →ₗ[ℝ] E)
  refine ⟨es ∘L P, fun u => ?_⟩
  have h1 : P (A u) = e u := by
    rw [← hP (e u)]
    rfl
  show es (P (A u)) = u
  rw [h1]
  simp [es]

theorem det_ne_zero_of_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : Function.Injective A) : A.det ≠ 0 := by
  intro h
  have h2 := LinearMap.bot_lt_ker_of_det_eq_zero (f := (A : E →ₗ[ℝ] E)) h
  have h3 : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥ := LinearMap.ker_eq_bot.mpr hA
  rw [h3] at h2
  exact lt_irrefl _ h2

theorem exists_contDiffAt_leftInverse_of_injective_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : E → E) (a : E) (hH : ContDiffAt ℝ ∞ H a) (hinj : Function.Injective (fderiv ℝ H a)) :
    ∃ Hi : E → E, ContDiffAt ℝ ∞ Hi (H a) ∧ ∀ᶠ x in 𝓝 a, Hi (H x) = x := by
  let f' : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ H a : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt H (f' : E →L[ℝ] E) a := by
    have : (f' : E →L[ℝ] E) = fderiv ℝ H a := by ext x; rfl
    rw [this]
    exact (hH.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hH.localInverse hf' hn, hH.to_localInverse hf' hn,
    (hH.hasStrictFDerivAt' hf' hn).eventually_left_inverse⟩

variable {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem fderiv_apply_prodMk_left (Φ : E × F → A) (p : E × F) (hΦ : DifferentiableAt ℝ Φ p) :
    fderiv ℝ (fun ξ => Φ (ξ, p.2)) p.1 = fderiv ℝ Φ p ∘L ContinuousLinearMap.inl ℝ E F := by
  obtain ⟨a, b⟩ := p
  have h : HasFDerivAt (fun ξ : E => ((ξ, b) : E × F)) (ContinuousLinearMap.inl ℝ E F) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  exact (hΦ.hasFDerivAt.comp a h).fderiv

theorem fderiv_apply_prodMk_right (Φ : E × F → A) (p : E × F) (hΦ : DifferentiableAt ℝ Φ p) :
    fderiv ℝ (fun x => Φ (p.1, x)) p.2 = fderiv ℝ Φ p ∘L ContinuousLinearMap.inr ℝ E F := by
  obtain ⟨a, b⟩ := p
  have h : HasFDerivAt (fun x : F => ((a, x) : E × F)) (ContinuousLinearMap.inr ℝ E F) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  exact (hΦ.hasFDerivAt.comp b h).fderiv

theorem differentiableAt_apply_prodMk_right {f : E × F → A} {p : E × F} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x => f (p.1, x)) p.2 := by
  have h : DifferentiableAt ℝ (fun x : F => ((p.1, x) : E × F)) p.2 := by fun_prop
  exact DifferentiableAt.comp (f := fun x : F => ((p.1, x) : E × F)) p.2 (by simpa using hf) h

theorem fibreFderiv_eq_fderiv_comp_inr {r : ℕ} (f : ℝ × RealCoordinateSpace r → A) (v : ℝ × RealCoordinateSpace r) (hf : DifferentiableAt ℝ f v) :
    ParametrizedGaugeSystem.fibreFderiv f v = fderiv ℝ f v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r) :=
  fderiv_apply_prodMk_right f v hf

theorem fibreFderiv_congr_of_eventuallyEq {r : ℕ} {f g : ℝ × RealCoordinateSpace r → A} {v : ℝ × RealCoordinateSpace r} (h : f =ᶠ[𝓝 v] g) :
    ParametrizedGaugeSystem.fibreFderiv f v = ParametrizedGaugeSystem.fibreFderiv g v := by
  unfold ParametrizedGaugeSystem.fibreFderiv
  apply Filter.EventuallyEq.fderiv_eq
  have hc : Continuous (fun u : RealCoordinateSpace r => ((v.1, u) : ℝ × RealCoordinateSpace r)) := by fun_prop
  have ht : Tendsto (fun u : RealCoordinateSpace r => ((v.1, u) : ℝ × RealCoordinateSpace r)) (𝓝 v.2) (𝓝 v) := by
    simpa using hc.tendsto v.2
  exact ht.eventually h

theorem fibreFderiv_comp_of_fst_eq {r : ℕ} (g : ℝ × RealCoordinateSpace r → A) (τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r) (v : ℝ × RealCoordinateSpace r)
    (hτ : ∀ w, (τ w).1 = w.1) (hg : DifferentiableAt ℝ g (τ v)) (hτd : DifferentiableAt ℝ τ v) :
    ParametrizedGaugeSystem.fibreFderiv (fun w => g (τ w)) v = ParametrizedGaugeSystem.fibreFderiv g (τ v) ∘L ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v := by
  unfold ParametrizedGaugeSystem.fibreFderiv
  have e1 : (fun u : RealCoordinateSpace r => g (τ (v.1, u))) =
      (fun u' => g ((τ v).1, u')) ∘ (fun u => (τ (v.1, u)).2) := by
    funext u
    simp only [Function.comp]
    congr 1
    ext
    · simp [hτ]
    · rfl
  rw [e1]
  have h2 : DifferentiableAt ℝ (fun u => (τ (v.1, u)).2) v.2 :=
    differentiableAt_apply_prodMk_right (f := fun w => (τ w).2) (p := v) (by fun_prop)
  have h1 : DifferentiableAt ℝ (fun u' => g ((τ v).1, u')) ((fun u => (τ (v.1, u)).2) v.2) := by
    show DifferentiableAt ℝ (fun u' => g ((τ v).1, u')) (τ v).2
    exact differentiableAt_apply_prodMk_right hg
  exact fderiv_comp v.2 h1 h2

end ChartTransitionSmoothness
end MonopoleEquations
