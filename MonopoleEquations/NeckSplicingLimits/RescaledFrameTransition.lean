import MonopoleEquations.NeckSplicingLimits.ScaledFrameOperators
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace ScaledFrameOperators
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem star_mul_self_and_mul_star_eq_one_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  constructor
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

theorem leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∀ v, ‖leftRightMulCLM (star p) (star q) v‖ = ‖v‖) ∧ (leftRightMulCLM (star p) (star q)).det = 1 ∧
    (∀ v, ‖leftRightMulCLM p q v‖ = ‖v‖) ∧ leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = 1 ∧
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = 1 := by
  obtain ⟨hmul, h11, hiso, -⟩ := (Fact.out : LeftRightMulIsDoubleCover)
  have hp' : ‖star p‖ = 1 := by rw [norm_star]; exact hp
  have hq' : ‖star q‖ = 1 := by rw [norm_star]; exact hq
  refine ⟨(hiso _ _ hp' hq').1, (hiso _ _ hp' hq').2.1, (hiso _ _ hp hq).1, ?_, ?_⟩
  · change leftRightMulCLM (star p) (star q) * leftRightMulCLM p q = 1
    rw [← hmul, (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hp).1, (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hq).1, h11]
  · change leftRightMulCLM p q * leftRightMulCLM (star p) (star q) = 1
    rw [← hmul, (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hp).2, (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hq).2, h11]

abbrev constantFrameChange (pq : ℍ × ℍ) : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star pq.1) (star pq.2)

theorem constantFrameChange_isInvertible [Fact LeftRightMulIsDoubleCover] {pq : ℍ × ℍ} (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) :
    (constantFrameChange pq).IsInvertible := by
  obtain ⟨-, -, -, h1, h2⟩ := leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq
  refine ⟨ContinuousLinearEquiv.equivOfInverse (constantFrameChange pq) (leftRightMulCLM pq.1 pq.2) (fun v => ?_) (fun v => ?_),
    rfl⟩
  · exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h2
  · exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h1

theorem frameLeftRightMulConj_isInvertible [Fact LeftRightMulIsDoubleCover] {e : Frame} {z : RealFourSpace} {pq : ℍ × ℍ} (hez : (e z).IsInvertible)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) : (frameLeftRightMulConj e z pq).IsInvertible :=
  hez.comp (constantFrameChange_isInvertible hp hq)

theorem det_ne_zero_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T.IsInvertible) : T.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := hT
  have h : (M : RealFourSpace →L[ℝ] RealFourSpace).det * (M.symm : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
    convert (LinearMap.det_id : LinearMap.det (LinearMap.id : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1)
    ext v; simp
  exact left_ne_zero_of_mul_eq_one h

theorem abs_det_frameLeftRightMulConj_mul_volumeDensity_eq_one [Fact LeftRightMulIsDoubleCover] {e : Frame} {z : RealFourSpace} {pq : ℍ × ℍ} (hez : (e z).IsInvertible)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) : |(frameLeftRightMulConj e z pq).det| * e.volumeDensity z = 1 := by
  have hd : (frameLeftRightMulConj e z pq).det = (e z).det := by
    show LinearMap.det ((e z : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (constantFrameChange pq : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
    rw [LinearMap.det_comp]
    have := (leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq).2.1
    rw [ContinuousLinearMap.det] at this
    rw [this, mul_one]
  rw [hd, Frame.volumeDensity]
  exact mul_inv_cancel₀ (abs_ne_zero.2 (det_ne_zero_of_isInvertible hez))

theorem mk_mem_unitary_spinGaugeMonoid {pq : ℍ × ℍ} (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ((pq.1, pq.2, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hp).1 (Prod.ext (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hq).1 hg.1),
    Prod.ext (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hp).2 (Prod.ext (star_mul_self_and_mul_star_eq_one_of_norm_eq_one hq).2 hg.2)⟩

theorem isInvertible_smul_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T.IsInvertible) :
    (lam • T).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := lam⁻¹ • T.inverse) ?_ ?_
  · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      mul_inv_cancel₀ hlam, one_smul, hT.self_comp_inverse]
  · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      inv_mul_cancel₀ hlam, one_smul, hT.inverse_comp_self]

theorem scaledFrame_isSmoothOn {lam : ℝ} (hlam : lam ≠ 0) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) :
    (scaledFrame lam e).IsSmoothOn U :=
  ⟨he.isOpen, he.contDiffOn.const_smul lam, fun x hx => isInvertible_smul_of_ne_zero hlam (he.isInvertible x hx)⟩

theorem rescalingMap_eq (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) :
    rescalingMap e z lam pq = fun y => z + lam • frameLeftRightMulConj e z pq y := rfl

theorem hasFDerivAt_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace) :
    HasFDerivAt (rescalingMap e z lam pq) (lam • frameLeftRightMulConj e z pq) y := by
  rw [rescalingMap_eq]
  exact ((frameLeftRightMulConj e z pq).hasFDerivAt.const_smul lam).const_add z

theorem contDiff_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : ContDiff ℝ ∞ (rescalingMap e z lam pq) := by
  rw [rescalingMap_eq]; fun_prop

theorem rescaledFrame_isSmoothOn [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] {e : Frame} {U O : Set RealFourSpace} {z : RealFourSpace} {lam : ℝ}
    {pq : ℍ × ℍ} (he : e.IsSmoothOn U) (hez : (e z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
    (hq : ‖pq.2‖ = 1) (hO : IsOpen O) (hm : MapsTo (rescalingMap e z lam pq) O U) :
    (rescaledFrame e z lam pq).IsSmoothOn O := by
  have h := ((Fact.out : CovariantJetBlowUpScaling) ℝ e U 0 0 z lam (frameLeftRightMulConj e z pq) (constantFrameChange pq) he contDiffOn_const
    contDiffOn_const hlam (frameLeftRightMulConj_isInvertible hez hp hq) (leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq).1).1
  have hs : O ⊆ (fun y => z + lam • frameLeftRightMulConj e z pq y) ⁻¹' U := fun y hy => hm hy
  exact ⟨hO, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem isTransition_rescaledFrame [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] {e : Frame} {U O : Set RealFourSpace} {z : RealFourSpace} {lam : ℝ}
    {pq : ℍ × ℍ} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U) (hez : (e z).IsInvertible) (hlam : 0 < lam)
    (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1) (hO : IsOpen O) (hm : MapsTo (rescalingMap e z lam pq) O U)
    (hg : IsSmoothUnitaryOn g O) :
    IsTransition (rescaledFrame e z lam pq) O (scaledFrame lam e) U (rescalingMap e z lam pq) (fun y => (pq.1, pq.2, g y)) := by
  have hL := frameLeftRightMulConj_isInvertible hez hp hq
  refine ⟨⟨rescaledFrame_isSmoothOn he hez hlam hp hq hO hm, scaledFrame_isSmoothOn hlam.ne' he,
    (contDiff_rescalingMap e z lam pq).contDiffOn, hm, fun x _ v => (leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq).1 v,
    fun x _ => ?_⟩, contDiffOn_const.prodMk (contDiffOn_const.prodMk hg.contDiffOn),
    fun x hx => mk_mem_unitary_spinGaugeMonoid hp hq (hg.mem_unitary x hx)⟩
  rw [(hasFDerivAt_rescalingMap e z lam pq x).fderiv]
  show (lam • frameLeftRightMulConj e z pq) ∘L ((frameLeftRightMulConj e z pq).inverse ∘L e (rescalingMap e z lam pq x) ∘L constantFrameChange pq) =
    (lam • e (rescalingMap e z lam pq x)) ∘L constantFrameChange pq
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.comp_assoc,
    hL.self_comp_inverse, ContinuousLinearMap.id_comp]

theorem gaugeTransform_rescaledPotential_eq_transitionPotential (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s) :
    gaugeTransform (rescaledFrame e z lam pq) g (rescaledPotential e A z lam pq) =
      transitionPotential (rescaledFrame e z lam pq) (rescalingMap e z lam pq) (fun y => (pq.1, pq.2, g y)) (lam • A) := by
  unfold transitionPotential
  congr 1
  funext y
  show lam • pullbackTensorMap (constantFrameChange pq) (ContinuousLinearMap.id ℝ _) (A (rescalingMap e z lam pq y)) =
    pullbackTensorMap (constantFrameChange pq) (ContinuousLinearMap.id ℝ _) ((lam • A) (rescalingMap e z lam pq y))
  rw [Pi.smul_apply, map_smul]

end ScaledFrameOperators
end MonopoleEquations
