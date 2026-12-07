import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem scaledDerivBigONearOrigin_zero_comp_contDiff {G : A → B} (hG : ContDiff ℝ ∞ G) {ρ : ℝ} {f : ℂ → A} (hf : ScaledDerivBigONearOrigin 0 ρ f) :
    ScaledDerivBigONearOrigin 0 ρ (fun z => G (f z)) := by
  refine ⟨hG.comp_contDiffOn hf.1, fun j => ?_⟩
  choose Cf hCf using hf.2
  have hfb : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ Cf 0 := by
    intro z hz hzr
    have := hCf 0 z hz hzr
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this
  have hK : ∀ i, ∃ K, ∀ x ∈ Metric.closedBall (0 : A) (Cf 0), ‖iteratedFDeriv ℝ i G x‖ ≤ K := by
    intro i
    have hc : Continuous (iteratedFDeriv ℝ i G) :=
      hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : A) (Cf 0)).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨K, fun x hx => by simpa using hK x hx⟩
  choose K hK using hK
  set KK := ∑ i ∈ Finset.range (j + 1), |K i| with hKK
  set M := 1 + ∑ i ∈ Finset.range (j + 1), |Cf i| with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (j + 1), |Cf i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hKi : ∀ i ≤ j, K i ≤ KK := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hCi : ∀ i ≤ j, Cf i ≤ M := fun i hi => by
    have := (le_abs_self (Cf i)).trans (Finset.single_le_sum (f := fun i => |Cf i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    linarith
  refine ⟨(j.factorial : ℝ) * KK * M ^ j, fun z hz hzr => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hρ : 0 < ρ := hz0.trans_le hzr
  have hs : IsOpen (puncturedDisc (2 * ρ)) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hzs : z ∈ puncturedDisc (2 * ρ) := ⟨by simp; linarith, hz⟩
  have key := norm_iteratedFDerivWithin_comp_le (g := G) (f := f) (n := j) (s := puncturedDisc (2 * ρ))
    (t := Set.univ) (x := z) (N := ∞) hG.contDiffOn hf.1 (by exact_mod_cast le_top) uniqueDiffOn_univ
    hs.uniqueDiffOn (Set.mapsTo_univ _ _) hzs (C := KK) (D := M / ‖z‖)
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact (hK i (f z) (by simpa using hfb z hz hzr)).trans (hKi i hi))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hs hzs]
      have h1 := hCf i z hz hzr
      rw [Real.rpow_zero, mul_one] at h1
      have h2 : Cf i ≤ M ^ i := (hCi i hi).trans (le_self_pow₀ hM1 (by omega))
      rw [div_pow, le_div_iff₀ (pow_pos hz0 i)]
      calc ‖iteratedFDeriv ℝ i f z‖ * ‖z‖ ^ i = ‖z‖ ^ i * iteratedFDerivNorm i f z := by rw [mul_comm]
        _ ≤ M ^ i := h1.trans h2)
  rw [iteratedFDerivWithin_of_isOpen j hs hzs] at key
  have e : (fun z => G (f z)) = G ∘ f := rfl
  simp only [iteratedFDerivNorm, e, Real.rpow_zero, mul_one]
  calc ‖z‖ ^ j * ‖iteratedFDeriv ℝ j (G ∘ f) z‖ ≤ ‖z‖ ^ j * ((j.factorial : ℝ) * KK * (M / ‖z‖) ^ j) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (j.factorial : ℝ) * KK * M ^ j := by
        rw [div_pow]; field_simp
end

end FieldGaugeAction

namespace FieldGaugeAction
open PlanarFieldEquations

theorem fieldSpace_ext {x y : FieldSpace} (h1 : ∀ i, x.fst i = y.fst i) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext ((WithLp.ext_iff 2).2 (funext h1)) h2)

theorem apply_eq_of_potentials_eq_of_spinorField_eq (m : WarpedMetric) (u w : ℂ → FieldSpace) (z : ℂ) (h0 : potentialRe m u z = potentialRe m w z) (h2 : potentialIm m u z = potentialIm m w z)
    (h1 : firstFiberPotential u z = firstFiberPotential w z) (h3 : secondFiberPotential u z = secondFiberPotential w z) (hp : spinorField u z = spinorField w z) : u z = w z := by
  have he : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  refine fieldSpace_ext (fun i => ?_) hp
  fin_cases i
  · exact smul_right_injective _ he h0
  · exact h1
  · exact smul_right_injective _ he h2
  · exact h3

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (a : GaugeAmbientAlgebra 2 2) : rotationLift 0 a = (1, 1, a) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem positiveAction_one_one_eq_groupAction (a : GaugeAmbientAlgebra 2 2) (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (1, 1, a) w = bifundamentalDoubletFirstRep.groupAction a w := by
  show bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction a w) = _
  rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl

theorem fieldSymmetryAction_one_one_fst [Fact FrameChangeActionProperties] (a : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction (1, 1, a) v).fst i = InfinitesimalGaugeAlgebra.adjointAction a (v.fst i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrot, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  have h := hrot 0 a v
  rw [rotationLift_zero] at h
  fin_cases i
  · simpa using h.1
  · exact h.2.2.1
  · simpa using h.2.1
  · exact h.2.2.2

end FieldGaugeAction
end MonopoleEquations
