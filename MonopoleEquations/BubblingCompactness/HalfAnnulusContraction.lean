import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace HalfAnnulusContraction

def basePoint (σ : ℝ) : RealFourSpace := σ • EuclideanSpace.single 0 1
def timeReparam (t : ℝ) : ℝ := Real.smoothTransition t
def unnormalizedDirection (σ : ℝ) (p : ℝ × RealFourSpace) : RealFourSpace := (1 - timeReparam p.1) • basePoint σ + timeReparam p.1 • (‖p.2‖⁻¹ • p.2)
def contraction (σ : ℝ) (p : ℝ × RealFourSpace) : RealFourSpace := ((1 - timeReparam p.1) + timeReparam p.1 * ‖p.2‖) • (‖unnormalizedDirection σ p‖⁻¹ • unnormalizedDirection σ p)
def smoothLocus (σ : ℝ) : Set (ℝ × RealFourSpace) := {p | p.2 ≠ 0 ∧ unnormalizedDirection σ p ≠ 0}
def closedHalfAnnulus (σ : ℝ) : Set RealFourSpace := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∧ -‖x‖ / 2 ≤ σ * x 0}

theorem timeReparam_nonneg (t : ℝ) : 0 ≤ timeReparam t := Real.smoothTransition.nonneg t
theorem timeReparam_le_one (t : ℝ) : timeReparam t ≤ 1 := Real.smoothTransition.le_one t
theorem contDiff_timeReparam : ContDiff ℝ ∞ timeReparam := Real.smoothTransition.contDiff

theorem norm_basePoint (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ‖basePoint σ‖ = 1 := by
  rcases hσ with rfl | rfl <;> simp [basePoint]

theorem contDiffAt_unnormalizedDirection (σ : ℝ) (p : ℝ × RealFourSpace) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (unnormalizedDirection σ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => timeReparam q.1) p := (contDiff_timeReparam.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => ‖q.2‖⁻¹) p := h2.inv (norm_ne_zero_iff.2 hp)
  exact ((contDiffAt_const.sub h1).smul contDiffAt_const).add (h1.smul (h3.smul contDiffAt_snd))

theorem contDiffAt_contraction (σ : ℝ) (p : ℝ × RealFourSpace) (hp : p ∈ smoothLocus σ) : ContDiffAt ℝ ∞ (contraction σ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => timeReparam q.1) p := (contDiff_timeReparam.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp.1
  have hw := contDiffAt_unnormalizedDirection σ p hp.1
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × RealFourSpace => ‖unnormalizedDirection σ q‖⁻¹) p :=
    (hw.norm ℝ hp.2).inv (norm_ne_zero_iff.2 hp.2)
  exact ((contDiffAt_const.sub h1).add (h1.mul h2)).smul (h4.smul hw)

theorem isOpen_smoothLocus (σ : ℝ) : IsOpen (smoothLocus σ) := by
  have hs : IsOpen {p : ℝ × RealFourSpace | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hc : ContinuousOn (unnormalizedDirection σ) {p : ℝ × RealFourSpace | p.2 ≠ 0} := fun p hp =>
    (contDiffAt_unnormalizedDirection σ p hp).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hs isOpen_compl_singleton

theorem contDiffOn_contraction (σ : ℝ) : ContDiffOn ℝ ∞ (contraction σ) (smoothLocus σ) := fun p hp =>
  (contDiffAt_contraction σ p hp).contDiffWithinAt

theorem one_div_four_le_norm_unnormalizedDirection_sq (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : ℝ × RealFourSpace) (hx : p.2 ≠ 0)
    (hc : -‖p.2‖ / 2 ≤ σ * p.2 0) : 1 / 4 ≤ ‖unnormalizedDirection σ p‖ ^ 2 := by
  have hxn : 0 < ‖p.2‖ := norm_pos_iff.2 hx
  have h0 := timeReparam_nonneg p.1
  have h1 := timeReparam_le_one p.1
  have hN := norm_basePoint σ hσ
  have hu : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hin : ⟪basePoint σ, ‖p.2‖⁻¹ • p.2⟫ = σ * ‖p.2‖⁻¹ * p.2 0 := by
    simp [basePoint, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
    ring
  have hc' : -1 / 2 ≤ σ * ‖p.2‖⁻¹ * p.2 0 := by
    have : σ * ‖p.2‖⁻¹ * p.2 0 = (σ * p.2 0) / ‖p.2‖ := by field_simp
    rw [this, le_div_iff₀ hxn]
    linarith
  rw [unnormalizedDirection, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    hN, hu, hin, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (by linarith : (0:ℝ) ≤ σ * ‖p.2‖⁻¹ * p.2 0 + 1 / 2),
    sq_nonneg (timeReparam p.1 - 1 / 2)]

theorem unnormalizedDirection_ne_zero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : ℝ × RealFourSpace) (hx : p.2 ≠ 0)
    (hc : -‖p.2‖ / 2 ≤ σ * p.2 0) : unnormalizedDirection σ p ≠ 0 := by
  intro h
  have := one_div_four_le_norm_unnormalizedDirection_sq σ hσ p hx hc
  rw [h, norm_zero] at this
  norm_num at this

theorem norm_contraction (σ : ℝ) (p : ℝ × RealFourSpace) (hw : unnormalizedDirection σ p ≠ 0) :
    ‖contraction σ p‖ = (1 - timeReparam p.1) + timeReparam p.1 * ‖p.2‖ := by
  have h0 := timeReparam_nonneg p.1
  have h1 := timeReparam_le_one p.1
  have hpos : 0 ≤ (1 - timeReparam p.1) + timeReparam p.1 * ‖p.2‖ := by
    have := norm_nonneg p.2; nlinarith
  rw [contraction, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw),
    mul_one, Real.norm_of_nonneg hpos]

theorem contraction_zero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x : RealFourSpace) : contraction σ (0, x) = basePoint σ := by
  simp [contraction, unnormalizedDirection, timeReparam, Real.smoothTransition.zero, norm_basePoint σ hσ]

theorem contraction_one (σ : ℝ) (x : RealFourSpace) (hx : x ≠ 0) : contraction σ (1, x) = x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  simp only [contraction, unnormalizedDirection, timeReparam, Real.smoothTransition.one, sub_self, zero_smul, one_smul, zero_add,
    one_mul, hu, inv_one]
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

end HalfAnnulusContraction
end MonopoleEquations
