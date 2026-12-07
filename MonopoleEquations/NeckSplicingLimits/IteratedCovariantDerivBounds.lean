import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledWordBounds
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivAlong_smul (e : Frame) (Γ : Connection W) (c : ℝ) (u : RealFourSpace → W) (I : List (Fin 4)) :
    iteratedCovariantDerivAlong e Γ I (fun x => c • u x) = fun x => c • iteratedCovariantDerivAlong e Γ I u x := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    show covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I fun x => c • u x) x = c • covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u) x
    rw [ih]
    have h : fderiv ℝ (fun y => c • iteratedCovariantDerivAlong e Γ I u y) x = c • fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) x :=
      congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedCovariantDerivAlong e Γ I u) c) x
    simp only [covariantDerivAlong, Frame.directionalDeriv, smul_add, map_smul, h, _root_.smul_apply]

theorem iteratedCovariantDerivNormSq_smul (e : Frame) (Γ : Connection W) (c : ℝ) (u : RealFourSpace → W) (m : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ m (fun x => c • u x) x = c ^ 2 * iteratedCovariantDerivNormSq e Γ m u x := by
  simp only [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem sq_norm_iteratedCovariantDerivAlong_le (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
    (fun J _ => by positivity) (Finset.mem_univ (fun i => I.get i))
  simpa [List.ofFn_get] using h

theorem flat_isSmoothOn (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem uniformlyBoundedFrames_mono {ι : Type} {l : Filter ι} {U U' : Set RealFourSpace} {e : ι → Frame} (h : UniformlyBoundedFrames l (fun _ => U) e)
    (hU' : IsOpen U') (hs : U' ⊆ U) : UniformlyBoundedFrames l (fun _ => U') e := by
  intro k
  obtain ⟨K, hK⟩ := h k
  refine ⟨K, hK.mono fun n hn => ⟨⟨hU', hn.1.contDiffOn.mono hs, fun x hx => hn.1.isInvertible x (hs hx)⟩,
    fun x hx => hn.2 x (hs hx)⟩⟩

theorem pow_mul_le_abs_of_le {a lam M : ℝ} {d : ℕ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (h : a ≤ M) (ha : 0 ≤ a) :
    lam ^ d * a ≤ |M| :=
  (mul_le_of_le_one_left ha (pow_le_one₀ hl0 hl1)).trans (h.trans (le_abs_self M))

end RescaledWordBounds
end MonopoleEquations
