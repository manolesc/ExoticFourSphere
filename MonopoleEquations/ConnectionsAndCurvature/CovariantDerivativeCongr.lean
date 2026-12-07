import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U U' : Set RealFourSpace} {x : RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {u v : RealFourSpace → W}

namespace CovariantDerivCongr
theorem directionalDeriv_congr_of_eventuallyEq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e e' : Frame}
    {f g : RealFourSpace → A} {y : RealFourSpace} (he : e y = e' y) (h : f =ᶠ[𝓝 y] g) (i : Fin 4) :
    e.directionalDeriv i f y = e'.directionalDeriv i g y := by
  unfold Frame.directionalDeriv Frame.basisVector; rw [he, h.fderiv_eq]

theorem covariantDerivAlong_eventuallyEq_of_frame_connection {Γ₂ : Connection W} {e' : Frame} (he : e =ᶠ[𝓝 x] e') (hΓ : Γ =ᶠ[𝓝 x] Γ₂)
    (h : u =ᶠ[𝓝 x] v) (i : Fin 4) : covariantDerivAlong e Γ i u =ᶠ[𝓝 x] covariantDerivAlong e' Γ₂ i v := by
  filter_upwards [h.eventuallyEq_nhds, he, hΓ] with y hy hey hΓy
  simp only [covariantDerivAlong, directionalDeriv_congr_of_eventuallyEq hey hy i, hΓy, hy.eq_of_nhds]

theorem divergence_eventuallyEq {w w' : RealFourSpace → CotangentTensor W} (h : w =ᶠ[𝓝 x] w') : divergence e Γ w =ᶠ[𝓝 x] divergence e Γ w' := by
  have : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, covariantDerivAlong e (Γ.cotangentTensor e) i w y = covariantDerivAlong e (Γ.cotangentTensor e) i w' y := by
    simp only [Filter.eventually_all]
    exact fun i => covariantDerivAlong_eventuallyEq_of_frame_connection (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _) h i
  filter_upwards [this] with y hy
  simp only [divergence, covariantDeriv_apply, hy]

theorem fderiv_const_smul_real {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : ℝ)
    (f : RealFourSpace → A) : fderiv ℝ (fun y => a • f y) x = a • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_fun_const_smul hf a
  · by_cases ha : a = 0
    · subst ha; simp
    · have : ¬ DifferentiableAt ℝ (fun y => a • f y) x := by
        intro h'
        apply hf
        have h2 : DifferentiableAt ℝ (fun y => a⁻¹ • (a • f y)) x := h'.const_smul a⁻¹
        simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
        exact h2
      rw [fderiv_zero_of_not_differentiableAt this, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]
end CovariantDerivCongr
open CovariantDerivCongr

theorem covariantDerivAlong_congr (h : u =ᶠ[𝓝 x] v) (i : Fin 4) : covariantDerivAlong e Γ i u =ᶠ[𝓝 x] covariantDerivAlong e Γ i v :=
  covariantDerivAlong_eventuallyEq_of_frame_connection (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _) h i
theorem covariantDeriv_congr (h : u =ᶠ[𝓝 x] v) : covariantDeriv e Γ u =ᶠ[𝓝 x] covariantDeriv e Γ v := by
  have : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, covariantDerivAlong e Γ i u y = covariantDerivAlong e Γ i v y := by
    simp only [Filter.eventually_all]
    exact fun i => covariantDerivAlong_congr h i
  filter_upwards [this] with y hy
  simp only [covariantDeriv, hy]
theorem iteratedCovariantDeriv_congr (h : u =ᶠ[𝓝 x] v) (k : ℕ) : iteratedCovariantDerivTensor e Γ k u =ᶠ[𝓝 x] iteratedCovariantDerivTensor e Γ k v := by
  induction k with
  | zero => filter_upwards [h] with y hy; simp only [iteratedCovariantDerivTensor, hy]
  | succ k ih =>
    have : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, covariantDerivAlong e (Γ.cotangentTensorPow e k) i (iteratedCovariantDerivTensor e Γ k u) y =
        covariantDerivAlong e (Γ.cotangentTensorPow e k) i (iteratedCovariantDerivTensor e Γ k v) y := by
      simp only [Filter.eventually_all]
      exact fun i => covariantDerivAlong_congr ih i
    filter_upwards [this] with y hy
    simp only [iteratedCovariantDerivTensor, hy]
theorem firstOrderOperator_congr (h : u =ᶠ[𝓝 x] v) (γ : Fin 4 → (W →L[ℝ] W')) :
    covariantFirstOrderOperator e Γ γ u =ᶠ[𝓝 x] covariantFirstOrderOperator e Γ γ v := by
  have : ∀ᶠ y in 𝓝 x, ∀ i : Fin 4, covariantDerivAlong e Γ i u y = covariantDerivAlong e Γ i v y := by
    simp only [Filter.eventually_all]
    exact fun i => covariantDerivAlong_congr h i
  filter_upwards [this] with y hy
  simp only [covariantFirstOrderOperator, hy]
theorem divergence_congr {w w' : RealFourSpace → CotangentTensor W} (h : w =ᶠ[𝓝 x] w') : divergence e Γ w =ᶠ[𝓝 x] divergence e Γ w' :=
  divergence_eventuallyEq h
theorem curvature_congr {e' : Frame} {Γ₂ : Connection W} (he : e =ᶠ[𝓝 x] e') (hΓ : Γ =ᶠ[𝓝 x] Γ₂) :
    curvature e Γ =ᶠ[𝓝 x] curvature e' Γ₂ := by
  have hc : ∀ᶠ y in 𝓝 x, ∀ i j m : Fin 4, e.structureCoeff i j m y = e'.structureCoeff i j m y := by
    simp only [Filter.eventually_all]
    exact fun i j m => Frame.structureCoeff_eventuallyEq he i j m
  filter_upwards [hc, he, hΓ, he.eventuallyEq_nhds, hΓ.eventuallyEq_nhds] with y hcy hey hΓy hen hΓn
  funext i j
  have h1 : ∀ a : Fin 4, (fun z => Γ z a) =ᶠ[𝓝 y] (fun z => Γ₂ z a) :=
    fun a => hΓn.mono fun z hz => by simp only [hz]
  simp only [curvature, directionalDeriv_congr_of_eventuallyEq hey (h1 j) i, directionalDeriv_congr_of_eventuallyEq hey (h1 i) j, hΓy, hcy]

theorem covariantDerivAlong_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    covariantDerivAlong e Γ i (fun y => u y + v y) x = covariantDerivAlong e Γ i u x + covariantDerivAlong e Γ i v x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_add hu hv, add_apply, map_add]; abel
theorem covariantDerivAlong_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    covariantDerivAlong e Γ i (fun y => u y - v y) x = covariantDerivAlong e Γ i u x - covariantDerivAlong e Γ i v x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_sub hu hv, sub_apply, map_sub]; abel
theorem covariantDerivAlong_neg (i : Fin 4) : covariantDerivAlong e Γ i (fun y => -u y) x = -covariantDerivAlong e Γ i u x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_neg, neg_apply, map_neg]; abel
theorem covariantDerivAlong_const_smul (a : ℝ) (i : Fin 4) :
    covariantDerivAlong e Γ i (fun y => a • u y) x = a • covariantDerivAlong e Γ i u x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_const_smul_real, smul_apply, map_smul,
    smul_add]
theorem covariantDerivAlong_smul {φ : RealFourSpace → ℝ} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (i : Fin 4) : covariantDerivAlong e Γ i (fun y => φ y • u y) x = e.directionalDeriv i φ x • u x + φ x • covariantDerivAlong e Γ i u x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_smul hφ hu, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel
theorem covariantDerivAlong_finset_sum {ι : Type} (s : Finset ι) {f : ι → RealFourSpace → W}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 4) :
    covariantDerivAlong e Γ i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, covariantDerivAlong e Γ i (f a) x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_sum hf, sum_apply, map_sum,
    Finset.sum_add_distrib]
theorem iteratedCovariantDerivTensor_const_smul (a : ℝ) (k : ℕ) :
    iteratedCovariantDerivTensor e Γ k (fun y => a • u y) x = a • iteratedCovariantDerivTensor e Γ k u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hf : iteratedCovariantDerivTensor e Γ k (fun y => a • u y) = fun y => a • iteratedCovariantDerivTensor e Γ k u y := funext fun y => ih
    refine PiLp.ext fun I => ?_
    rw [iteratedCovariantDeriv_succ_apply, hf, covariantDerivAlong_const_smul]
    rfl
theorem directionalDeriv_inner_of_isMetricOn (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    e.directionalDeriv i (fun y => ⟪u y, v y⟫) x = ⟪covariantDerivAlong e Γ i u x, v x⟫ + ⟪u x, covariantDerivAlong e Γ i v x⟫ := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_inner_apply ℝ hu hv, inner_add_left, inner_add_right,
    hΓ.inner_apply_eq_neg x hx]
  ring
end MonopoleEquations
