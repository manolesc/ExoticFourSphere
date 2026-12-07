import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorConstruction

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem principalSymbol_apply (γ : Fin 4 → (W →L[ℝ] W')) (t : CotangentTensor W) : principalSymbol γ t = ∑ i, γ i (t i) := by
  simp [principalSymbol]
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W] [CompleteSpace W']

def adjointRealCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) where
  toFun A := ContinuousLinearMap.adjoint A
  map_add' A B := by simp
  map_smul' c A := by simp
  cont := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := W) (F := W')).continuous

theorem adjointRealCLM_apply (A : W →L[ℝ] W') : adjointRealCLM A = ContinuousLinearMap.adjoint A := rfl

theorem adjoint_comp_eq_comp_adjoint_of_comp_eq {T : W →L[ℝ] W} {T' : W' →L[ℝ] W'} {Ti : W →L[ℝ] W}
    (hT : ∀ v w, ⟪T v, T w⟫ = ⟪v, w⟫) (hT' : ∀ v w, ⟪T' v, T' w⟫ = ⟪v, w⟫)
    (hTi : ∀ t, T (Ti t) = t) (M N : W →L[ℝ] W') (h : M ∘L T = T' ∘L N) :
    ContinuousLinearMap.adjoint M ∘L T' = T ∘L ContinuousLinearMap.adjoint N := by
  ext1 v
  apply ext_inner_right ℝ
  intro t
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have h1 : M t = T' (N (Ti t)) := by
    have := congrArg (fun F => F (Ti t)) h
    simpa [hTi] using this
  rw [h1, hT', ← ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [← hTi t]
  rw [hT]

theorem adjoint_principalSymbol_apply {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)}
    (hadj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫) (v : W') :
    ContinuousLinearMap.adjoint (principalSymbol γ) v = WithLp.toLp 2 (fun i => γs i v) := by
  apply ext_inner_left ℝ
  intro t
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [principalSymbol, PiLp.inner_apply, hadj, sum_inner]

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem differentiableAt_of_contDiffOn_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

theorem directionalDeriv_add {e : Frame} {i : Fin 4} {f g : RealFourSpace → W} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]
  rw [show fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x from
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem directionalDeriv_smul {e : Frame} {i : Fin 4} {f : RealFourSpace → W} {x : RealFourSpace} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : e.directionalDeriv i (fun y => c • f y) x = c • e.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv]
  rw [show fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x from
    (hf.hasFDerivAt.const_smul c).fderiv]
  rfl

theorem directionalDeriv_clm_apply {e : Frame} {i : Fin 4} {f : RealFourSpace → W} {x : RealFourSpace} (L : W →L[ℝ] W')
    (hf : DifferentiableAt ℝ f x) : e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  have := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [Frame.directionalDeriv]
  rw [show (fun y => L (f y)) = ⇑L ∘ f from rfl, this]
  rfl

theorem firstOrderOperator_eq_sum_directionalDeriv_add (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ f x = ∑ i, γ i (e.directionalDeriv i f x) + (∑ i, γ i ∘L Γ x i) (f x) := by
  simp [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib]

theorem firstOrderOperator_eq_principalSymbol_covariantDeriv (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (f : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ f x = principalSymbol γ (covariantDeriv e Γ f x) := by
  rw [principalSymbol_apply]
  simp [covariantFirstOrderOperator, covariantDeriv]
end

end FirstOrderOperatorConstruction
end MonopoleEquations
