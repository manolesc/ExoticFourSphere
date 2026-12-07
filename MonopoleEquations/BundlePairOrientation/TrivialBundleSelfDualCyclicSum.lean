import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCodiffSelfDualKernel

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem directionalDeriv_congr (e : Frame) (i : Fin 4) {f g : RealFourSpace → W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) :
    e.directionalDeriv i f x = e.directionalDeriv i g x := by
  unfold Frame.directionalDeriv; rw [h.fderiv_eq]

theorem covariantDeriv_congr (e : Frame) (Γ : Connection W) {f g : RealFourSpace → W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) :
    covariantDeriv e Γ f x = covariantDeriv e Γ g x := by
  unfold covariantDeriv covariantDerivAlong
  simp only [directionalDeriv_congr e _ h, h.eq_of_nhds]

theorem divergence_congr (e : Frame) (Γ : Connection W) {f g : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) :
    divergence e Γ f x = divergence e Γ g x := by
  unfold divergence; rw [covariantDeriv_congr e _ h]

theorem firstOrderOperator_congr (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') {f g : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : covariantFirstOrderOperator e Γ γ f x = covariantFirstOrderOperator e Γ γ g x := by
  unfold covariantFirstOrderOperator covariantDerivAlong
  simp only [directionalDeriv_congr e _ h, h.eq_of_nhds]

theorem directionalDeriv_const {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : Frame) (i : Fin 4) (c : Y)
    (x : RealFourSpace) : e.directionalDeriv i (fun _ => c) x = 0 := by
  simp [Frame.directionalDeriv]

theorem directionalDeriv_continuousLinearMap_comp {Y Y' : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (e : Frame) (L : Y →L[ℝ] Y') {f : RealFourSpace → Y} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x)
    (i : Fin 4) : e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  unfold Frame.directionalDeriv
  rw [show (fun y => L (f y)) = L ∘ f from rfl, (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl

theorem covariantDeriv_zero_apply (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) (i : Fin 4) :
    covariantDeriv e (0 : Connection ℝ) f x i = e.directionalDeriv i f x := by
  simp [covariantDeriv, covariantDerivAlong]

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection ℝ) x i j = 0 := by
  simp [curvature, Frame.directionalDeriv]
end

theorem inner_eq_zero_of_symm_of_antisymm (B C : CotangentTensor (CotangentTensor ℝ)) (hB : ∀ i j, B i j = B j i) (hC : ∀ i j, C j i = -C i j) :
    ⟪B, C⟫ = 0 := by
  have h1 : ⟪B, C⟫ = ∑ i, ∑ j, B i j * C i j := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : ∑ i : Fin 4, ∑ j : Fin 4, B i j * C i j = -∑ i : Fin 4, ∑ j : Fin 4, B i j * C i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hB j i, hC i j]; ring
  rw [h1]; linarith

theorem antiSelfDualPart_apply (F : CotangentTensor (CotangentTensor ℝ)) : antiSelfDualComponents ℝ F 0 = F 0 1 - F 2 3 ∧ antiSelfDualComponents ℝ F 1 = F 0 2 - F 3 1 ∧
    antiSelfDualComponents ℝ F 2 = F 0 3 - F 1 2 := by
  simp [antiSelfDualComponents, cotangentTensorEntry]

def selfDualMatrix (a b c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, a, b, c], ![-a, 0, c, -b], ![-b, -c, 0, a], ![-c, b, -a, 0]]

theorem selfDualMatrix_cyclic_sum_eq_zero_of_trace (a b c : Fin 4 → ℝ) (hv : ∀ k, ∑ i, selfDualMatrix (a i) (b i) (c i) i k = 0) (i j k : Fin 4) :
    selfDualMatrix (a i) (b i) (c i) j k + selfDualMatrix (a j) (b j) (c j) k i + selfDualMatrix (a k) (b k) (c k) i j = 0 := by
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  simp [Fin.sum_univ_four, selfDualMatrix] at hv0 hv1 hv2 hv3
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [selfDualMatrix] <;> linarith

theorem cyclic_sum_eq_zero_of_selfDual_of_trace_eq_zero (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (hs : ∀ i j k, T i k j = -T i j k)
    (hd : ∀ i, T i 0 1 = T i 2 3 ∧ T i 0 2 = T i 3 1 ∧ T i 0 3 = T i 1 2)
    (hv : ∀ k, ∑ i, T i i k = 0) (i j k : Fin 4) : T i j k + T j k i + T k i j = 0 := by
  have hM : ∀ i j k, T i j k = selfDualMatrix (T i 0 1) (T i 0 2) (T i 0 3) j k := by
    intro i j k
    have h00 := hs i 0 0; have h11 := hs i 1 1; have h22 := hs i 2 2; have h33 := hs i 3 3
    have h10 := hs i 0 1; have h20 := hs i 0 2; have h30 := hs i 0 3; have h21 := hs i 1 2
    have h31 := hs i 1 3; have h32 := hs i 2 3
    obtain ⟨d1, d2, d3⟩ := hd i
    fin_cases j <;> fin_cases k <;> simp [selfDualMatrix] <;> linarith
  have hv' : ∀ k, ∑ i, selfDualMatrix (T i 0 1) (T i 0 2) (T i 0 3) i k = 0 := by
    intro k; rw [← hv k]; exact Finset.sum_congr rfl fun i _ => (hM i i k).symm
  rw [hM i j k, hM j k i, hM k i j]
  exact selfDualMatrix_cyclic_sum_eq_zero_of_trace (fun i => T i 0 1) (fun i => T i 0 2) (fun i => T i 0 3) hv' i j k

section
variable (hFA : TwoFormDecomposition)
include hFA

theorem eq_zero_of_antisymm_of_parts_eq_zero (F : CotangentTensor (CotangentTensor ℝ)) (hF : ∀ i j, F j i = -F i j) (hP : selfDualComponents ℝ F = 0)
    (hM : antiSelfDualComponents ℝ F = 0) : F = 0 := by
  have := (hFA.eq_selfDual_add_antiSelfDual_of_skew F hF).1
  rw [this, hP, hM]; simp

theorem covariantDeriv_selfDualInclusion (e : Frame) (w : RealFourSpace → SelfDualTensor ℝ) (x : RealFourSpace) (hw : DifferentiableAt ℝ w x) (i : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor (0 : Connection ℝ) e).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (w y)) x i =
      selfDualToTwoTensor ℝ (covariantDerivAlong e ((0 : Connection ℝ).selfDualTensor e) i w x) := by
  have hpar := ((hFA.inclusions_projections_isParallel e Set.univ (0 : Connection ℝ)).1).frameDeriv_add_comp_eq_comp x (Set.mem_univ _) i
  rw [directionalDeriv_const] at hpar
  simp only [zero_add] at hpar
  have hd : e.directionalDeriv i (fun y => selfDualToTwoTensor ℝ (w y)) x = selfDualToTwoTensor ℝ (e.directionalDeriv i w x) := directionalDeriv_continuousLinearMap_comp e (selfDualToTwoTensor ℝ) hw i
  simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, hd, map_add]
  rw [← ContinuousLinearMap.comp_apply, hpar, ContinuousLinearMap.comp_apply]

theorem cyclicSum_covariantDeriv_selfDualInclusion_eq_zero (e : Frame) (w : RealFourSpace → SelfDualTensor ℝ) (x : RealFourSpace) (hw : DifferentiableAt ℝ w x)
    (hdv : divergence e (Connection.cotangentTensor (0 : Connection ℝ) e) (fun y => selfDualToTwoTensor ℝ (w y)) x = 0) (i j k : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (w y)) x i j k +
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (w y)) x j k i +
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (w y)) x k i j = 0 := by
  refine cyclic_sum_eq_zero_of_selfDual_of_trace_eq_zero (fun i j k => covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (fun y => selfDualToTwoTensor ℝ (w y)) x i j k)
    ?_ ?_ ?_ i j k
  · intro i j k
    simp only [covariantDeriv_selfDualInclusion hFA e w x hw]
    exact ((hFA.parts_of_inclusions _).2.2.2.2.2.2.1 j k)
  · intro i
    simp only [covariantDeriv_selfDualInclusion hFA e w x hw]
    have h0 := (hFA.parts_of_inclusions (covariantDerivAlong e ((0 : Connection ℝ).selfDualTensor e) i w x)).2.2.2.1
    have h1 := (hFA.parts_of_inclusions (covariantDerivAlong e ((0 : Connection ℝ).selfDualTensor e) i w x)).2.2.2.2.2.2.1
    obtain ⟨a, b, c⟩ := antiSelfDualPart_apply (selfDualToTwoTensor ℝ (covariantDerivAlong e ((0 : Connection ℝ).selfDualTensor e) i w x))
    rw [h0] at a b c
    simp at a b c
    have := h1 1 3
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro k
    have := congrArg (fun v : CotangentTensor ℝ => v k) hdv
    simpa [divergence] using this
end

end TrivialBundleCodiffSelfDualKernel
end MonopoleEquations
