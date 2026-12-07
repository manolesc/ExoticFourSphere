import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration
variable {ι : Type}

def ConcentratesNear (l : Filter ι) (f : ι → RealFourSpace → ℝ) (y : ι → RealFourSpace) (μ : ι → ℝ) : Prop :=
  ∃ (p : ι → RealFourSpace) (a : RealFourSpace) (m B : ℝ), Tendsto (fun n => (μ n)⁻¹ • (p n - y n)) l (𝓝 a) ∧
    ∀ η > 0, ∀ R > 0, ∃ r : ι → ℝ, (∀ ε > 0, ∀ᶠ n in l, r n ≤ ε * μ n) ∧ ∀ᶠ n in l,
      IntegrableOn (f n) (closedBall (p n) (r n)) ∧ IntegrableOn (f n) (ball (y n) (R * μ n)) ∧
      |(∫ x in closedBall (p n) (r n), f n x) - m| ≤ η ∧
      (∫ x in closedBall (p n) (r n), |f n x|) ≤ B ∧
      (∫ x in ball (y n) (R * μ n) \ closedBall (p n) (r n), |f n x|) ≤ η

lemma isUnit_of_isInvertible {M₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : M₀.IsInvertible) : IsUnit M₀ := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace).symm e, rfl⟩

lemma det_ne_zero_of_isInvertible {M₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : M₀.IsInvertible) : M₀.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

lemma tendsto_ringInverse_of_isInvertible (l : Filter ι) (M : ι → RealFourSpace →L[ℝ] RealFourSpace) (M₀ : RealFourSpace →L[ℝ] RealFourSpace) (hM : Tendsto M l (𝓝 M₀))
    (h : M₀.IsInvertible) :
    Tendsto (fun n => Ring.inverse (M n)) l (𝓝 (Ring.inverse M₀)) ∧
    ∀ᶠ n in l, ∀ x, M n (Ring.inverse (M n) x) = x ∧ Ring.inverse (M n) (M n x) = x := by
  have hu := isUnit_of_isInvertible h
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu'⟩ := hu
    have := (NormedRing.inverse_continuousAt u).tendsto
    rw [hu'] at this
    exact this.comp hM
  · have hev : ∀ᶠ n in l, IsUnit (M n) := hM.eventually (Units.isOpen.mem_nhds hu)
    filter_upwards [hev] with n hn x
    refine ⟨?_, ?_⟩
    · have := Ring.mul_inverse_cancel _ hn
      exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T x) this
    · have := Ring.inverse_mul_cancel _ hn
      exact congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T x) this

lemma integral_eq_mul_integral_affineRescale (y : RealFourSpace) (μ : ℝ) (M Mi : RealFourSpace →L[ℝ] RealFourSpace) (hμ : 0 < μ) (h1 : ∀ x, M (Mi x) = x)
    (h2 : ∀ x, Mi (M x) = x) (g : RealFourSpace → ℝ) : ∫ x, g x = μ ^ 4 * |M.det| * ∫ x, g (affineRescale y μ M x) := by
  have hs : affineRescale y μ M '' univ = univ := by
    refine eq_univ_of_forall fun x => ⟨Mi (μ⁻¹ • (x - y)), trivial, ?_⟩
    simp only [affineRescale, h1, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    abel
  have hd : ∀ x ∈ (univ : Set RealFourSpace), HasFDerivWithinAt (affineRescale y μ M) (μ • M) univ x := by
    intro x _
    have : HasFDerivAt (fun x => y + μ • M x) (μ • M) x :=
      ((M.hasFDerivAt).const_smul μ).const_add y
    exact this.hasFDerivWithinAt
  have hi : InjOn (affineRescale y μ M) univ := by
    intro a _ b _ hab
    have h3 : M a = M b := by
      simp only [affineRescale, add_right_inj] at hab
      exact smul_right_injective RealFourSpace hμ.ne' hab
    rw [← h2 a, ← h2 b, h3]
  have := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hd hi g
  rw [hs, Measure.restrict_univ] at this
  rw [this]
  have hdet : (μ • M).det = μ ^ 4 * M.det := by
    show LinearMap.det ((μ • M : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  rw [hdet, abs_mul, abs_of_pos (pow_pos hμ 4)]
  simp only [smul_eq_mul]
  exact integral_const_mul _ _

end BubbleTreeConcentration
end MonopoleEquations
