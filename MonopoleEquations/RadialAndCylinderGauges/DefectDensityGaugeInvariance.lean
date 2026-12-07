import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DefectDensityGaugeInvariance
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem norm_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have h1 : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (bifundamentalDoubletFirstRep.groupAction g v); have := norm_nonneg v
  nlinarith [sq_nonneg (‖bifundamentalDoubletFirstRep.groupAction g v‖ - ‖v‖), sq_nonneg (‖bifundamentalDoubletFirstRep.groupAction g v‖ + ‖v‖)]

theorem star_quaternionExpJ_mul_self (α : ℝ) : star (quaternionExpJ α) * quaternionExpJ α = 1 := by
  ext <;> simp [quaternionExpJ] <;> nlinarith [Real.sin_sq_add_cos_sq α]

theorem norm_quaternionMul_quaternionExpJ (α : ℝ) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v‖ = ‖v‖ := by
  have h1 : ⟪bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v, bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v⟫ = ⟪v, v⟫ := by
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, star_quaternionExpJ_mul_self, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have := norm_nonneg (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v); have := norm_nonneg v
  nlinarith [sq_nonneg (‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v‖ - ‖v‖), sq_nonneg (‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) v‖ + ‖v‖)]

theorem groupAction_quaternionMul_comm (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul]; rfl

theorem torusExpIm_neg_mul [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (w : ℂ) : torusExpIm (-y) w * torusExpIm y w = 1 := by
  have hm := ((Fact.out : TypeClassificationProperties).2.2.2.2.1 (-y) y w.im).1
  have hs := ((Fact.out : TypeClassificationProperties).2.2.2.2.1 y y w.im).2.2 0
  have h1 := ((Fact.out : TypeClassificationProperties).2.2.2.2.2.1 y).2
  simp only [torusExpIm]
  rw [hm, show -y + y = (0 : ℝ) • y by simp, hs, zero_mul, h1]

theorem isSmoothUnitaryGauge_comp_log_extend {p : GaugeAmbientAlgebra 2 2} {S : ℝ} {Gu : ℂ → GaugeAmbientAlgebra 2 2} (hp : p ∈ unitary (GaugeAmbientAlgebra 2 2)) (hGu : IsSmoothUnitaryGauge Set.univ Gu)
    (hGuO : IsSmoothUnitaryGauge puncturedPlane fun u => Gu (3 / 2 * Complex.log u)) (hGup : ∀ w : ℂ, w.re ≤ S - 1 → Gu w = p) :
    IsSmoothUnitaryGauge Set.univ (fun u => if u = 0 then p else Gu (3 / 2 * Complex.log u)) := by
  refine ⟨contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun u => ?_), fun u _ => ?_⟩
  · by_cases hu : u = 0
    · subst hu
      have hev : (fun u => if u = 0 then p else Gu (3 / 2 * Complex.log u)) =ᶠ[𝓝 (0 : ℂ)] fun _ => p := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (2 / 3 * (S - 1)))] with v hv
        by_cases hv0 : v = 0
        · simp [hv0]
        rw [if_neg hv0]
        apply hGup
        have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hl : Real.log ‖v‖ < 2 / 3 * (S - 1) := (Real.log_lt_iff_lt_exp hn).2 hv
        have : (3 / 2 * Complex.log v).re = 3 / 2 * Real.log ‖v‖ := by
          simp [Complex.mul_re, Complex.log_re]
        rw [this]; linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hO : IsOpen puncturedPlane := isOpen_compl_singleton
      have hat : ContDiffAt ℝ ∞ (fun u => Gu (3 / 2 * Complex.log u)) u := hGuO.contDiffOn.contDiffAt (hO.mem_nhds hu)
      refine hat.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hu] with v hv
      have hv0 : v ≠ 0 := hv
      simp [hv0]
  · by_cases hu : u = 0
    · simp only [hu, if_true]; exact hp
    · simp only [hu, if_false]; exact hGu.mem_unitary _ trivial

theorem isSmoothUnitaryGauge_star {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) : IsSmoothUnitaryGauge U fun u => star (g u) :=
  ⟨(QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hg.contDiffOn,
    fun u hu => Unitary.star_mem (hg.mem_unitary u hu)⟩

theorem rotationLift_one_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) : rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α 1 (one_mem _)

theorem eq_zero_of_equationSymmetryAction_eq_zero [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {Y : EquationSpace} (h : equationSymmetryAction k Y = 0) :
    Y = 0 := by
  have := ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.1 Y
  rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

section
variable [Fact GaugeActionCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) {c : ℂ → FieldSpace}
  (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U)
include hm hg hc hz
theorem potentialRe_gaugeAction : potentialRe m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z)) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).1
theorem potentialIm_gaugeAction : potentialIm m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z)) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.1
theorem firstFiberPotential_gaugeAction : firstFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (firstFiberPotential c z) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.2.1
theorem secondFiberPotential_gaugeAction : secondFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (secondFiberPotential c z) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.2.2.1
theorem spinorField_gaugeAction : spinorField (planarGaugeAction m g c) z = bifundamentalDoubletFirstRep.groupAction (g z) (spinorField c z) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.2.2.2.1
theorem defectDensity_gaugeAction (t₀ t' : ℝ) : planarDefectDensity t₀ t' m (planarGaugeAction m g c) z = planarDefectDensity t₀ t' m c z :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.2.2.2.2.2.2.2.2.1 t₀ t'
theorem perturbedEquations_gaugeAction (e : ℂ → BoundedPolynomialMap) (t : GaugeFactor 2 2 → ℝ) (he : (e z).IsEquivariant) :
    perturbedEquations t m e (planarGaugeAction m g c) z = equationSymmetryAction (1, 1, g z) (perturbedEquations t m e c z) :=
  (((Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc).2.2.2 z hz).2.2.2.2.2.2.2.2.2.2.2.1 e t he
end

theorem norm_expTwoThirds (w : ℂ) : ‖expTwoThirds w‖ = Real.exp (2 / 3 * w.re) := by
  simp [expTwoThirds, Complex.norm_exp]

end DefectDensityGaugeInvariance
end MonopoleEquations
