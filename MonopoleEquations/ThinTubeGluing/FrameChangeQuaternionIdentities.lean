import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.RadialAndCylinderGauges.WarpedFrameAndMetricProperties
import MonopoleEquations.RadialAndCylinderGauges.FieldEquationsPullback
import MonopoleEquations.APrioriEstimates.TwistedCovariantDerivTransition
import MonopoleEquations.APrioriEstimates.PulledBackOperatorAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem isTransition_of_subset_target {r s : ℕ} {e e' : Frame} {U V V' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' V ψ k) (hV' : IsOpen V') (hsub : V' ⊆ V) (hm : MapsTo ψ U V') :
    IsTransition e U e' V' ψ k :=
  ⟨⟨h.isLocalIsometry.source_smoothOn, QuasiChartPullback.isSmoothOn_mono h.isLocalIsometry.target_smoothOn hV' hsub, h.isLocalIsometry.contDiffOn, hm, h.isLocalIsometry.norm_frameChange_apply, h.isLocalIsometry.fderiv_comp_frame_eq⟩,
    h.contDiffOn, h.mem_unitary⟩

theorem isTransition_of_frameChange_eq {e e' : Frame} {U V : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k k' : RealFourSpace → SpinGaugeMonoid 2 2}
    (h : IsTransition e U e' V ψ k) (h1 : ∀ y, (k' y).1 = (k y).1) (h2 : ∀ y, (k' y).2.1 = (k y).2.1)
    (hs : ContDiffOn ℝ ∞ k' U) (hu : ∀ y ∈ U, k' y ∈ unitary (SpinGaugeMonoid 2 2)) : IsTransition e U e' V ψ k' := by
  have hO : SpinGaugeMonoid.frameChange k' = SpinGaugeMonoid.frameChange k := by funext y; simp only [SpinGaugeMonoid.frameChange, h1, h2]
  exact ⟨hO ▸ h.isLocalIsometry, hs, hu⟩

theorem transitionPotential_congr {r s : ℕ} (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {ψ ψ' : RealFourSpace → RealFourSpace}
    {k k' : RealFourSpace → SpinGaugeMonoid r s} (hψ : ∀ y ∈ U, ψ y = ψ' y) (hk : ∀ y ∈ U, k y = k' y) (A : GaugePotential r s) {x : RealFourSpace}
    (hx : x ∈ U) : transitionPotential e ψ k A x = transitionPotential e ψ' k' A x := by
  have hev : SpinGaugeMonoid.gaugePart k =ᶠ[𝓝 x] SpinGaugeMonoid.gaugePart k' := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [SpinGaugeMonoid.gaugePart, hk y hy]
  have hd : ∀ i, e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x = e.directionalDeriv i (SpinGaugeMonoid.gaugePart k') x := fun i => by
    simp only [Frame.directionalDeriv, hev.fderiv_eq]
  have hO : SpinGaugeMonoid.frameChange k x = SpinGaugeMonoid.frameChange k' x := by simp only [SpinGaugeMonoid.frameChange, hk x hx]
  have hg : SpinGaugeMonoid.gaugePart k x = SpinGaugeMonoid.gaugePart k' x := by simp only [SpinGaugeMonoid.gaugePart, hk x hx]
  ext1 i
  simp only [transitionPotential, gaugeTransform, pullbackPotential, PiLp.toLp_apply, hd, hO, hg, hψ x hx]

open FieldPullbackCovariance in
theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  apply Quaternion.ext <;>
    simp only [quaternionExpJ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, quaternionMk_re,
      quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Real.cos_add, Real.sin_add] <;> ring

open FieldPullbackCovariance in
theorem star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  apply Quaternion.ext <;>
    simp only [quaternionExpJ, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, quaternionMk_re,
      quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Real.cos_neg, Real.sin_neg] <;> ring

theorem normalizesImagI_quaternionExpJ_mul {p : ℍ} (hp : NormalizesImagI p) {θ : ℝ} (hθ : Real.sin θ * Real.cos θ = 0) :
    NormalizesImagI (quaternionExpJ θ * p) := by
  have hθ' : Real.sin θ = 0 ∨ Real.cos θ = 0 := mul_eq_zero.1 hθ
  unfold NormalizesImagI at hp ⊢
  rcases hp with ⟨h2, h3⟩ | ⟨screwMotionLift, h1⟩ <;> rcases hθ' with hs | hc
  · left; constructor <;> simp [quaternionExpJ, Quaternion.imJ_mul, Quaternion.imK_mul, h2, h3, hs]
  · right; constructor <;> simp [quaternionExpJ, Quaternion.re_mul, Quaternion.imI_mul, h2, h3, hc]
  · right; constructor <;> simp [quaternionExpJ, Quaternion.re_mul, Quaternion.imI_mul, screwMotionLift, h1, hs]
  · left; constructor <;> simp [quaternionExpJ, Quaternion.imJ_mul, Quaternion.imK_mul, screwMotionLift, h1, hc]

theorem sin_mul_cos_int_mul_pi_div_two (m : ℤ) : Real.sin (m * (Real.pi / 2)) * Real.cos (m * (Real.pi / 2)) = 0 := by
  have h := Real.sin_int_mul_pi m
  have h2 : Real.sin (2 * (m * (Real.pi / 2))) = 0 := by rw [← h]; congr 1; ring
  rw [Real.sin_two_mul] at h2
  linarith

theorem star_diagonalGaugeElement (p q : ℍ) : star (diagonalGaugeElement p q) = diagonalGaugeElement (star p) (star q) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i; fin_cases i <;> rfl
  · funext i; simp [diagonalGaugeElement]

theorem torusExp_baseType (θ : ℝ) : torusExp (-(3 / 2 : ℝ) • baseType) θ = ((![quaternionExpJ (-θ / 4), quaternionExpJ (-θ / 4)] : Fin 2 → ℍ), 1) := by
  refine Prod.ext ?_ ?_
  · funext i; fin_cases i <;> simp [torusExp, baseType] <;> congr 1 <;> ring
  · funext i; fin_cases i <;> simp [torusExp, baseType]

end RotatedPowerFrameChange
end MonopoleEquations
