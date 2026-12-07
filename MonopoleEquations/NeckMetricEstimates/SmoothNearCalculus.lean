import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PotentialFrameSmoothness

def complexPairCLE : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairCLE : (complexPairCLE : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairCLE_symm : (complexPairCLE.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← congrFun coe_complexPairCLE z, ← congrFun coe_complexPairCLE_symm, ContinuousLinearEquiv.symm_apply_apply]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  rw [← congrFun coe_complexPairCLE, ← congrFun coe_complexPairCLE_symm v, ContinuousLinearEquiv.apply_symm_apply]
theorem contDiff_realFourSpaceToComplexPair : ContDiff ℝ ∞ realFourSpaceToComplexPair := by rw [← coe_complexPairCLE_symm]; exact complexPairCLE.symm.contDiff
theorem complexPairToRealFourSpace_zero : complexPairToRealFourSpace 0 = 0 := by rw [← coe_complexPairCLE]; exact map_zero complexPairCLE
theorem realFourSpaceToComplexPair_fst_re (v : RealFourSpace) : (realFourSpaceToComplexPair v).1.re = v 0 := rfl
theorem baseMapLift_id (x : RealFourSpace) : BubbleGluing.BubblingData.baseMapLift id x = x := by
  show complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1, (realFourSpaceToComplexPair x).2) = x
  exact complexPairToRealFourSpace_realFourSpaceToComplexPair x

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem isSmoothNear_comp {f : B → C} {g : A → B} {x : A} (hf : IsSmoothNear f (g x)) (hg : IsSmoothNear g x) : IsSmoothNear (f ∘ g) x := by
  have hc : ContinuousAt g x := hg.self_of_nhds.continuousAt
  filter_upwards [hg, hc.tendsto.eventually hf] with y h1 h2
  exact h2.comp y h1
theorem isSmoothNear_of_eventuallyEq {f g : A → B} {x : A} (hf : IsSmoothNear f x) (h : f =ᶠ[𝓝 x] g) : IsSmoothNear g x := by
  filter_upwards [hf, h.eventually_nhds] with y h1 h2
  exact h1.congr_of_eventuallyEq (Filter.EventuallyEq.symm (show f =ᶠ[𝓝 y] g from h2))
theorem isSmoothNear_of_contDiff {f : A → B} (hf : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Eventually.of_forall fun _ => hf.contDiffAt
theorem isSmoothNear_add {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.add h2
theorem isSmoothNear_mul {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.mul h2
theorem isSmoothNear_neg {f : A → ℝ} {x : A} (hf : IsSmoothNear f x) : IsSmoothNear (fun y => -f y) x := by
  filter_upwards [hf] with y h1; exact h1.neg
theorem isSmoothNear_const (c : B) (x : A) : IsSmoothNear (fun _ : A => c) x := isSmoothNear_of_contDiff contDiff_const x
theorem isSmoothNear_prodMk {f : A → B} {g : A → C} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.prodMk h2
end

theorem isSmoothNear_logNorm {w : ℂ} (hw : w ≠ 0) : IsSmoothNear logNorm w := by
  have : ∀ᶠ y in 𝓝 w, y ≠ 0 := isOpen_ne.mem_nhds hw
  filter_upwards [this] with y hy
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) y := contDiffAt_norm ℝ hy
  have h2 : ContDiffAt ℝ ∞ Real.log ‖y‖ := Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)
  exact h2.comp y h1

theorem contDiffAt_of_contDiffAt_comp_of_isInvertible {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : ℂ → ℂ} {g : ℂ → F}
    {a : ℂ} (hZ : ContDiffAt ℝ ∞ Z a) (hinv : (fderiv ℝ Z a).IsInvertible)
    (hg : ContDiffAt ℝ ∞ (g ∘ Z) a) : ContDiffAt ℝ ∞ g (Z a) := by
  obtain ⟨e, he⟩ := hinv
  have hd : HasFDerivAt Z (e : ℂ →L[ℝ] ℂ) a := by
    rw [he]; exact (hZ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hZ.hasStrictFDerivAt' hd hn
  have h1 := hZ.to_localInverse hd hn
  have h2 : ContDiffAt ℝ ∞ ((g ∘ Z) ∘ hZ.localInverse hd hn) (Z a) := by
    apply ContDiffAt.comp _ _ h1
    rw [hZ.localInverse_apply_image hd hn]; exact hg
  apply h2.congr_of_eventuallyEq
  filter_upwards [hs.eventually_right_inverse] with y hy
  simp only [Function.comp_apply, ContDiffAt.localInverse]
  rw [hy]

theorem isSmoothNear_of_eventually_comp_eq {Z : ℂ → ℂ} {G G0 : ℂ → ℝ} {z : ℂ}
    (hZ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ Z y ∧ (fderiv ℝ Z y).IsInvertible) (hG0 : IsSmoothNear G0 z)
    (hG : ∀ᶠ y in 𝓝 z, G (Z y) = G0 y) : IsSmoothNear G (Z z) := by
  obtain ⟨hZz, ⟨L, hL⟩⟩ := hZ.self_of_nhds
  have hd : HasFDerivAt Z (L : ℂ →L[ℝ] ℂ) z := by
    rw [hL]; exact (hZz.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt Z (L : ℂ →L[ℝ] ℂ) z := hZz.hasStrictFDerivAt' hd (by simp)
  have hP : ∀ᶠ y in 𝓝 z, (ContDiffAt ℝ ∞ Z y ∧ (fderiv ℝ Z y).IsInvertible) ∧
      (∀ᶠ y' in 𝓝 y, G (Z y') = G0 y') ∧ ContDiffAt ℝ ∞ G0 y := by
    filter_upwards [hZ, hG.eventually_nhds, hG0] with y h1 h2 h3; exact ⟨h1, h2, h3⟩
  have ht : Tendsto (HasStrictFDerivAt.localInverse Z L z hs) (𝓝 (Z z)) (𝓝 z) := by
    have := hs.localInverse_continuousAt.tendsto
    rwa [hs.localInverse_apply_image] at this
  filter_upwards [ht.eventually hP, hs.eventually_right_inverse] with w hw hw'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  rw [← hw']
  apply contDiffAt_of_contDiffAt_comp_of_isInvertible h1 h2
  exact h4.congr_of_eventuallyEq (h3.mono fun y hy => by simp [hy])

theorem eventually_eq_add_const_of_fderiv_eq {f g : ℂ → ℂ} {z : ℂ} (hf : IsSmoothNear f z) (hg : IsSmoothNear g z)
    (h : ∀ᶠ y in 𝓝 z, fderiv ℝ f y = fderiv ℝ g y) : ∀ᶠ y in 𝓝 z, f y = g y + (f z - g z) := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (hg.and h))
  have : EqOn f (fun y => g y + (f z - g z)) (ball z ε) := by
    apply IsOpen.eqOn_of_fderiv_eq (𝕜 := ℝ) isOpen_ball (convex_ball z ε).isPreconnected
    · intro y hy; exact ((hb y hy).1.differentiableAt (by simp)).differentiableWithinAt
    · intro y hy
      exact (((hb y hy).2.1.differentiableAt (by simp)).add_const _).differentiableWithinAt
    · intro y hy; rw [fderiv_add_const]; exact (hb y hy).2.2
    · exact mem_ball_self hε
    · ring
  exact Filter.mem_of_superset (ball_mem_nhds z hε) this

theorem isInvertible_of_det_ne_zero {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.det ≠ 0) : A.IsInvertible := by
  let v := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hu : IsUnit (LinearMap.toMatrix v v (A : RealFourSpace →ₗ[ℝ] RealFourSpace)).det := by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr h
  refine ⟨(LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  simp

theorem det_ne_zero_of_mem_posDefOperators {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H ∈ posDefOperators) : H.det ≠ 0 := by
  intro h0
  have hk : LinearMap.ker (H : RealFourSpace →ₗ[ℝ] RealFourSpace) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have := h.2 v hne
    have hv' : H v = 0 := hv
    simp [hv'] at this
  have hu := (LinearMap.isUnit_iff_ker_eq_bot _).2 hk
  rw [LinearMap.isUnit_iff_isUnit_det] at hu
  exact hu.ne_zero h0

end MonopoleEquations.PotentialFrameSmoothness
