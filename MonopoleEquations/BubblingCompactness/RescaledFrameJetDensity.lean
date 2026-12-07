import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledFrameLimit

def linearIsometryEquivOfNormEq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace :=
  LinearIsometry.toLinearIsometryEquiv ⟨O.toLinearMap, hO⟩ rfl

theorem linearIsometryEquivOfNormEq_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) (v : RealFourSpace) : linearIsometryEquivOfNormEq O hO v = O v := rfl

theorem isInvertible_of_norm_map_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) : O.IsInvertible :=
  ⟨(linearIsometryEquivOfNormEq O hO).toContinuousLinearEquiv, by ext v; rfl⟩

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [EuclideanSpace.basisFun_apply]

theorem sum_matrixEntry_mul_matrixEntry_of_norm_map_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) (j m : Fin 4) :
    ∑ i, matrixEntry O j i * matrixEntry O m i = if j = m then 1 else 0 := by
  set Q := linearIsometryEquivOfNormEq O hO
  have h1 : ∀ i a, matrixEntry O a i = (Q.symm (EuclideanSpace.single a 1)) i := by
    intro i a
    have := Q.inner_map_eq_flip (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single a 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, one_mul,
      map_one, linearIsometryEquivOfNormEq_apply, Q] at this
    simpa [matrixEntry] using this
  simp only [h1]
  have h2 := Q.symm.inner_map_map (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single m 1)
  rw [PiLp.inner_apply] at h2
  simp only [RCLike.inner_apply, conj_trivial] at h2
  rw [show (∑ i, (Q.symm (EuclideanSpace.single j 1)) i * (Q.symm (EuclideanSpace.single m 1)) i) =
    ∑ i, (Q.symm (EuclideanSpace.single m 1)) i * (Q.symm (EuclideanSpace.single j 1)) i from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h2]
  simp [EuclideanSpace.inner_single_left]

theorem sum_mul_mul_eq_trace_of_orthonormal (c : Fin 4 → Fin 4 → ℝ) (hc : ∀ j m, ∑ i, c j i * c m i = if j = m then 1 else 0)
    (b : Fin 4 → Fin 4 → ℝ) : ∑ i, ∑ m, ∑ j, c m i * c j i * b m j = ∑ j, b j j := by
  calc ∑ i, ∑ m, ∑ j, c m i * c j i * b m j = ∑ m, ∑ j, ∑ i, c m i * c j i * b m j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ j, (∑ i, c m i * c j i) * b m j := by simp [Finset.sum_mul]
    _ = ∑ j, b j j := by simp [hc, ite_mul, Finset.sum_ite_eq]

section
variable (e : Frame) (z : RealFourSpace) (lam : ℝ) (L O : RealFourSpace →L[ℝ] RealFourSpace)

theorem hasFDerivAt_add_smul (y : RealFourSpace) : HasFDerivAt (fun y => z + lam • L y) (lam • L) y :=
  ((L.hasFDerivAt).const_smul lam).const_add z

theorem directionalDeriv_comp_affine (hL : L.IsInvertible) {f : RealFourSpace → ℝ} {y : RealFourSpace}
    (hf : DifferentiableAt ℝ f (z + lam • L y)) (i : Fin 4) :
    Frame.directionalDeriv (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i (fun y => f (z + lam • L y)) y =
      lam * ∑ j, matrixEntry O j i * e.directionalDeriv j f (z + lam • L y) := by
  have hc : HasFDerivAt (fun y => f (z + lam • L y))
      ((fderiv ℝ f (z + lam • L y)).comp (lam • L)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_add_smul z lam L y)
  simp only [Frame.directionalDeriv, Frame.basisVector, hc.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, hL.self_apply_inverse, map_smul, smul_eq_mul]
  congr 1
  conv_lhs => rw [eq_sum_smul_single (O (EuclideanSpace.single i 1))]
  simp [map_sum, map_smul, matrixEntry]

theorem directionalDeriv_sum_mul {u : Fin 4 → RealFourSpace → ℝ} (a : Fin 4 → ℝ) {x : RealFourSpace}
    (hu : ∀ j, DifferentiableAt ℝ (u j) x) (m : Fin 4) :
    e.directionalDeriv m (fun x => ∑ j, a j * u j x) x = ∑ j, a j * e.directionalDeriv m (u j) x := by
  have h : HasFDerivAt (fun x => ∑ j, a j * u j x) (∑ j, a j • fderiv ℝ (u j) x) x :=
    HasFDerivAt.fun_sum fun j _ => (hu j).hasFDerivAt.const_mul (a j)
  simp [Frame.directionalDeriv, h.fderiv]

theorem directionalDeriv_congr_of_eventuallyEq {f g : RealFourSpace → ℝ} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) (i : Fin 4) : e.directionalDeriv i f x = e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv, h.fderiv_eq]

variable {e} in
theorem directionalDeriv_contDiffOn {S : Set RealFourSpace} (he : e.IsSmoothOn S) {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (j : Fin 4) : ContDiffOn ℝ ∞ (e.directionalDeriv j f) S :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (he.contDiffOn.clm_apply contDiffOn_const)

theorem frameGradientSq_comp_affine (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) {f : RealFourSpace → ℝ} {y : RealFourSpace}
    (hf : DifferentiableAt ℝ f (z + lam • L y)) :
    frameGradientSq (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) (fun y => f (z + lam • L y)) y =
      lam ^ 2 * frameGradientSq e f (z + lam • L y) := by
  simp only [frameGradientSq, directionalDeriv_comp_affine e z lam L O hL hf]
  rw [show ∑ i, e.directionalDeriv i f (z + lam • L y) ^ 2 = ∑ j, e.directionalDeriv j f (z + lam • L y) * e.directionalDeriv j f (z + lam • L y)
    from Finset.sum_congr rfl fun _ _ => sq _]
  rw [← sum_mul_mul_eq_trace_of_orthonormal (fun j i => matrixEntry O j i) (sum_matrixEntry_mul_matrixEntry_of_norm_map_eq O hO)
    (fun m j => e.directionalDeriv m f (z + lam • L y) * e.directionalDeriv j f (z + lam • L y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, sq (∑ j, matrixEntry O j i * e.directionalDeriv j f (z + lam • L y)), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem frameSumSecondDeriv_comp_affine (hL : L.IsInvertible) (hO : ∀ v, ‖O v‖ = ‖v‖) {S : Set RealFourSpace} (he : e.IsSmoothOn S)
    {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f S) {y : RealFourSpace} (hy : z + lam • L y ∈ S) :
    frameSumSecondDeriv (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) (fun y => f (z + lam • L y)) y =
      lam ^ 2 * frameSumSecondDeriv e f (z + lam • L y) := by
  have hSo := he.isOpen
  have hψc : Continuous fun y : RealFourSpace => z + lam • L y := by fun_prop
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hx)
  have hdd : ∀ j, ∀ x ∈ S, DifferentiableAt ℝ (e.directionalDeriv j f) x := fun j x hx =>
    ((directionalDeriv_contDiffOn he hf j).differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hx)
  set h : Fin 4 → RealFourSpace → ℝ := fun i x => ∑ j, (lam * matrixEntry O j i) * e.directionalDeriv j f x with hh
  have hhd : ∀ i, DifferentiableAt ℝ (h i) (z + lam • L y) := fun i =>
    ((ContDiffOn.sum fun j _ => contDiffOn_const.mul (directionalDeriv_contDiffOn he hf j)).differentiableOn
      (by simp)).differentiableAt (hSo.mem_nhds hy)
  have hev : ∀ i, Frame.directionalDeriv (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i
      (fun y => f (z + lam • L y)) =ᶠ[𝓝 y] fun y' => h i (z + lam • L y') := by
    intro i
    filter_upwards [(hSo.preimage hψc).mem_nhds hy] with y' hy'
    rw [directionalDeriv_comp_affine e z lam L O hL (hdiff _ hy'), Finset.mul_sum]
    simp [hh, mul_assoc]
  simp only [frameSumSecondDeriv]
  calc _ = ∑ i, Frame.directionalDeriv (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) i
        (fun y' => h i (z + lam • L y')) y :=
        Finset.sum_congr rfl fun i _ => directionalDeriv_congr_of_eventuallyEq _ (hev i) i
    _ = ∑ i, lam * ∑ m, matrixEntry O m i * ∑ j, (lam * matrixEntry O j i) * e.directionalDeriv m (e.directionalDeriv j f) (z + lam • L y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [directionalDeriv_comp_affine e z lam L O hL (hhd i)]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hh, directionalDeriv_sum_mul e _ (fun j => hdd j _ hy)]
    _ = lam ^ 2 * ∑ i, ∑ m, ∑ j, matrixEntry O m i * matrixEntry O j i * e.directionalDeriv m (e.directionalDeriv j f) (z + lam • L y) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [sum_mul_mul_eq_trace_of_orthonormal (fun j i => matrixEntry O j i) (sum_matrixEntry_mul_matrixEntry_of_norm_map_eq O hO)
          (fun m j => e.directionalDeriv m (e.directionalDeriv j f) (z + lam • L y))]

theorem directionalDeriv_const_mul (e : Frame) {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin 4) :
    e.directionalDeriv i (fun x => c * f x) x = c * e.directionalDeriv i f x := by
  simp [Frame.directionalDeriv, fderiv_const_mul hf]

theorem frameGradientSq_const_mul (e : Frame) {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    frameGradientSq e (fun x => c * f x) x = c ^ 2 * frameGradientSq e f x := by
  simp only [frameGradientSq, directionalDeriv_const_mul e hf, Finset.mul_sum, mul_pow]

theorem frameSumSecondDeriv_const_mul {e : Frame} {S : Set RealFourSpace} (he : e.IsSmoothOn S) {f : RealFourSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) {x : RealFourSpace} (hx : x ∈ S) (c : ℝ) :
    frameSumSecondDeriv e (fun x => c * f x) x = c * frameSumSecondDeriv e f x := by
  have hSo := he.isOpen
  simp only [frameSumSecondDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : e.directionalDeriv i (fun x => c * f x) =ᶠ[𝓝 x] fun x => c * e.directionalDeriv i f x := by
    filter_upwards [hSo.mem_nhds hx] with y hy
    exact directionalDeriv_const_mul e ((hf.differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hy)) c i
  rw [directionalDeriv_congr_of_eventuallyEq e hev i, directionalDeriv_const_mul e (((directionalDeriv_contDiffOn he hf i).differentiableOn (by simp)).differentiableAt
    (hSo.mem_nhds hx)) c i]

theorem jetDensityInequalities_rescale {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {S : Set RealFourSpace} {κ : ℝ} {j : ℕ → RealFourSpace → ℝ}
    (z : RealFourSpace) (lam : ℝ) (L O : RealFourSpace →L[ℝ] RealFourSpace) (hlam : 0 < lam) (hL : L.IsInvertible)
    (hO : ∀ v, ‖O v‖ = ‖v‖) (hB : JetDensityInequalities C N e S κ j) :
    JetDensityInequalities C N (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) ((fun y => z + lam • L y) ⁻¹' S)
      (lam * κ) fun k y => lam ^ (2 * k + 4) * j k (z + lam • L y) := by
  have hSo := hB.frame_isSmoothOn.isOpen
  have hψc : ContDiff ℝ ∞ fun y : RealFourSpace => z + lam • L y := by fun_prop
  have hsm : ∀ k, ContDiffOn ℝ ∞ (fun x => lam ^ (2 * k + 4) * j k x) S := fun k =>
    contDiffOn_const.mul (hB.contDiffOn k)
  have hdf : ∀ k, ∀ x ∈ S, DifferentiableAt ℝ (j k) x := fun k x hx =>
    ((hB.contDiffOn k).differentiableOn (by simp)).differentiableAt (hSo.mem_nhds hx)
  refine ⟨⟨hSo.preimage hψc.continuous, ?_, ?_⟩, mul_nonneg hlam.le hB.scale_nonneg, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_const.clm_comp
      ((hB.frame_isSmoothOn.contDiffOn.comp hψc.contDiffOn (fun y hy => hy)).clm_comp contDiffOn_const)
  · intro y hy
    exact hL.inverse.comp ((hB.frame_isSmoothOn.isInvertible _ hy).comp (isInvertible_of_norm_map_eq O hO))
  · intro k
    exact (hsm k).comp hψc.contDiffOn (fun y hy => hy)
  · intro k y hy
    exact mul_nonneg (pow_nonneg hlam.le _) (hB.nonneg k _ hy)
  · intro k hk y hy
    have h1 := frameGradientSq_comp_affine e z lam L O hL hO (f := fun x => lam ^ (2 * k + 4) * j k x) (y := y)
      ((hdf k _ hy).const_mul _)
    show frameGradientSq _ (fun y => lam ^ (2 * k + 4) * j k (z + lam • L y)) y ≤
      4 * (lam ^ (2 * k + 4) * j k (z + lam • L y)) * (lam ^ (2 * (k + 1) + 4) * j (k + 1) (z + lam • L y))
    rw [h1, frameGradientSq_const_mul e (hdf k _ hy)]
    have h2 := hB.frameGradientSq_le k hk _ hy
    have hp : 0 ≤ lam ^ 2 * (lam ^ (2 * k + 4)) ^ 2 := by positivity
    have key := mul_le_mul_of_nonneg_left h2 hp
    calc _ = lam ^ 2 * (lam ^ (2 * k + 4)) ^ 2 * frameGradientSq e (j k) (z + lam • L y) := by ring
      _ ≤ _ := key
      _ = _ := by ring
  · intro k hk ε hε y hy t ht hjt
    obtain ⟨t0, rfl⟩ : ∃ t0, t = lam * t0 := ⟨t / lam, by field_simp⟩
    have ht0 : κ ≤ t0 := le_of_mul_le_mul_left ht hlam
    have hj0 : ∀ i ≤ k, j i (z + lam • L y) ≤ t0 ^ (2 * i + 4) := by
      intro i hi
      have h := hjt i hi
      simp only [mul_pow] at h
      exact le_of_mul_le_mul_left h (by positivity)
    have hb := hB.le_frameSumSecondDeriv k hk ε hε _ hy t0 ht0 hj0
    have hl := frameSumSecondDeriv_comp_affine e z lam L O hL hO hB.frame_isSmoothOn (hsm k) hy
    show (2 - ε) * (lam ^ (2 * (k + 1) + 4) * j (k + 1) (z + lam • L y)) - C k ε * (lam * t0) ^ (2 * k + 6) ≤
      frameSumSecondDeriv _ (fun y => lam ^ (2 * k + 4) * j k (z + lam • L y)) y
    rw [hl, frameSumSecondDeriv_const_mul hB.frame_isSmoothOn (hB.contDiffOn k) hy]
    have key := mul_le_mul_of_nonneg_left hb (pow_nonneg hlam.le (2 * k + 6))
    calc _ = lam ^ (2 * k + 6) * ((2 - ε) * j (k + 1) (z + lam • L y) - C k ε * t0 ^ (2 * k + 6)) := by
          ring
      _ ≤ _ := key
      _ = _ := by ring

end

end RescaledFrameLimit
end MonopoleEquations
