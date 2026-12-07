import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace WindingClassRadialStability

theorem groupAction_mul (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul]; rfl
theorem groupAction_one (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]; rfl
theorem groupAction_quaternionMul (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this
theorem quaternionMul_mul (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (a * b) v = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_mul]; rfl
theorem quaternionMul_one (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl
theorem norm_quaternionMul {a : ℍ} (ha : ‖a‖ = 1) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.quaternionMul a v‖ = ‖v‖ := by
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_quaternionMul, ha, one_mul]
theorem norm_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ :=
  QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction hg v

theorem quaternionExpJ_eq_cos_add_sin (α : ℝ) : quaternionExpJ α = Real.cos α • (1 : ℍ) + Real.sin α • imaginaryUnits 1 := by
  ext <;> simp [quaternionExpJ, imaginaryUnits]
theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add]; ring_nf
theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ]
theorem star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  ext <;> simp [quaternionExpJ]
theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  apply QuaternionStarNorm.norm_eq_one_of_sum_sq_eq_one
  have := Real.cos_sq_add_sin_sq a
  simp [quaternionExpJ]
theorem continuous_quaternionExpJ : Continuous quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • (1 : ℍ) + Real.sin α • imaginaryUnits 1 := funext quaternionExpJ_eq_cos_add_sin
  rw [this]; fun_prop

theorem normalizesImagI_quaternionExpJ_int_mul (n : ℤ) : NormalizesImagI (quaternionExpJ (n * (Real.pi / 2))) := by
  have h : Real.sin (n * (Real.pi / 2)) * Real.cos (n * (Real.pi / 2)) = 0 := by
    have := Real.sin_int_mul_pi n
    rw [show (n : ℝ) * Real.pi = 2 * (n * (Real.pi / 2)) by ring, Real.sin_two_mul] at this
    linarith
  rcases mul_eq_zero.1 h with h | h
  · left; simp [quaternionExpJ, h]
  · right; simp [quaternionExpJ, h]

theorem normalizesImagI_star {p : ℍ} (h : NormalizesImagI p) : NormalizesImagI (star p) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [h1, h2]
  · right; simp [h1, h2]

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem toZetaFrame_complexEmbedding (u : ℂ) (v : MatterSpace) : toZetaFrame (complexEmbedding u) v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (Complex.arg u / 4)) v := by
  show bifundamentalDoubletFirstRep.quaternionMul (star (spinFrameChange (planeComplexCoord (complexEmbedding u)))).1 (bifundamentalDoubletFirstRep.groupAction (star (spinFrameChange (planeComplexCoord (complexEmbedding u)))).2.2 v) = _
  simp only [DeckPeriodicTubeSolutions.spinFrameChange, rotationLift, complexCoord_complexEmbedding, Prod.fst_star, Prod.snd_star, star_one, star_quaternionExpJ, groupAction_one]
  congr 2; ring

end WindingClassRadialStability

namespace WindingClassRadialStability

theorem diagonal_pair_mem_unitary (p : ℍ) (hp : ‖p‖ = 1) : ((![p, p], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [hp]
  · simp

theorem exists_quaternionMul_groupAction_basePointSpinor_eq [Fact ExistsOrbitTubularNeighborhood] {p : ℍ} (hp : ‖p‖ = 1) (hn : NormalizesImagI p) {g : GaugeAmbientAlgebra 2 2}
    (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∃ g' ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) = bifundamentalDoubletFirstRep.groupAction g' basePointSpinor := by
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  have hsp : ‖star p‖ = 1 := by rw [norm_star, hp]
  have hd : bifundamentalDoubletFirstRep.quaternionMul (star p) (bifundamentalDoubletFirstRep.groupAction ((![star p, star p], 1) : GaugeAmbientAlgebra 2 2) basePointSpinor) = basePointSpinor :=
    (hT.diagonal_fixes_seed_and_slice (star p) hsp (normalizesImagI_star hn)).1
  have hps : p * star p = 1 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm p).2 hp
  refine ⟨g * (![star p, star p], 1), Submonoid.mul_mem _ hg (diagonal_pair_mem_unitary _ hsp), ?_⟩
  rw [groupAction_mul, ← groupAction_quaternionMul]
  congr 1
  calc bifundamentalDoubletFirstRep.quaternionMul p basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.quaternionMul (star p) (bifundamentalDoubletFirstRep.groupAction ((![star p, star p], 1) : GaugeAmbientAlgebra 2 2) basePointSpinor)) := by
        rw [hd]
    _ = _ := by rw [← quaternionMul_mul, hps, quaternionMul_one]

theorem norm_ofReal_mul_exp_mul_I {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]

theorem seedOrbit_nonempty : seedOrbit.Nonempty :=
  ⟨bifundamentalDoubletFirstRep.groupAction 1 firstRepBasePointAtOne, 1, Submonoid.one_mem _, rfl⟩

theorem exists_norm_sub_lt_of_framedDistSeedOrbit_lt [Fact ExistsOrbitTubularNeighborhood] {R θ ε : ℝ} (hR : 0 < R) {v : MatterSpace}
    (h : framedDistSeedOrbit (complexEmbedding (R * Complex.exp (θ * Complex.I))) v < ε) :
    ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖v - bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)‖ < ε := by
  set a := Complex.arg ((R : ℂ) * Complex.exp (θ * Complex.I)) with ha
  have harg : a = θ - toIocDiv Real.two_pi_pos (-Real.pi) θ • (2 * Real.pi) := by
    rw [ha, Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I]
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ
    linarith
  set m := toIocDiv Real.two_pi_pos (-Real.pi) θ
  unfold framedDistSeedOrbit at h
  rw [toZetaFrame_complexEmbedding, ← ha] at h
  obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := (Metric.infDist_lt_iff seedOrbit_nonempty).1 h
  have hy' : ‖bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (a / 4)) v - bifundamentalDoubletFirstRep.groupAction g basePointSpinor‖ < ε := by rw [← dist_eq_norm]; exact hy
  have hsplit : quaternionExpJ (-a / 4) = quaternionExpJ (-θ / 4) * quaternionExpJ (m * (Real.pi / 2)) := by
    rw [← quaternionExpJ_add, harg]; congr 1; simp only [zsmul_eq_mul]; ring
  obtain ⟨g', hg', he⟩ := exists_quaternionMul_groupAction_basePointSpinor_eq (norm_quaternionExpJ (m * (Real.pi / 2))) (normalizesImagI_quaternionExpJ_int_mul m) hg
  refine ⟨g', hg', ?_⟩
  have hv : v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-a / 4)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (a / 4)) v) := by
    rw [← quaternionMul_mul, ← quaternionExpJ_add, show -a / 4 + a / 4 = 0 by ring, quaternionExpJ_zero, quaternionMul_one]
  have : v - bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction g' basePointSpinor) =
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-a / 4)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (a / 4)) v - bifundamentalDoubletFirstRep.groupAction g basePointSpinor) := by
    rw [map_sub, ← hv, hsplit, quaternionMul_mul, he]
  rw [this, norm_quaternionMul (norm_quaternionExpJ _)]
  exact hy'

end WindingClassRadialStability

namespace WindingClassRadialStability

theorem bifundamentalSumConj_quaternionMul (a : ℍ) (v : MatterSpace) : bifundamentalSumConj (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalSumConj v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (QuaternionicRepresentationFacts.repsHaveConjFactorLift.2.1.commute_quaternionMul a)
  simpa using this
theorem bifundamentalSumConj_groupAction (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalSumConj (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction (GaugeAmbientAlgebra.conjFactor 0 g) (bifundamentalSumConj v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (QuaternionicRepresentationFacts.repsHaveConjFactorLift.2.1.mul_groupAction_eq g)
  simpa using this
theorem bifundamentalSumConj_bifundamentalSumConj (v : MatterSpace) : bifundamentalSumConj (bifundamentalSumConj v) = v := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) QuaternionicRepresentationFacts.repsHaveConjFactorLift.2.1.mul_self_eq_one
  simpa using this
theorem norm_bifundamentalSumConj (v : MatterSpace) : ‖bifundamentalSumConj v‖ = ‖v‖ := by
  have h1 := QuaternionicRepresentationFacts.repsHaveConjFactorLift.2.1.inner_apply_comm (bifundamentalSumConj v) v
  rw [bifundamentalSumConj_bifundamentalSumConj] at h1
  have : ‖bifundamentalSumConj v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact h1.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

def seedSwap : GaugeAmbientAlgebra 2 2 := (![1, imaginaryUnits 0], 1)
theorem seedSwap_mem_unitary : seedSwap ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [seedSwap, MonopoleEquations.norm_imaginaryUnits]
  · simp [seedSwap]
theorem bifundamentalSumConj_basePointSpinor : bifundamentalSumConj basePointSpinor = bifundamentalDoubletFirstRep.groupAction seedSwap basePointSpinor := by
  rw [show basePointSpinor = firstRepBasePoint 1 from rfl, (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.2.1, ← QuaternionicRepresentationFacts.basePointSignFlip 1]; rfl
theorem bifundamentalSumConj_orbit_basePointSpinor (p : ℍ) (g : GaugeAmbientAlgebra 2 2) :
    bifundamentalSumConj (bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)) = bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction (GaugeAmbientAlgebra.conjFactor 0 g * seedSwap) basePointSpinor) := by
  rw [bifundamentalSumConj_quaternionMul, bifundamentalSumConj_groupAction, bifundamentalSumConj_basePointSpinor, groupAction_mul]
theorem conjFactor_mul_seedSwap_apply_one (g : GaugeAmbientAlgebra 2 2) : (GaugeAmbientAlgebra.conjFactor 0 g * seedSwap).1 1 = g.1 1 * imaginaryUnits 0 := by
  simp [GaugeAmbientAlgebra.conjFactor, seedSwap]
theorem mul_imaginaryUnits_sub_smul_eq_neg_mul (a b : ℍ) (w : ℝ) :
    a * imaginaryUnits 0 * imaginaryUnits 1 - (-w) • (b * imaginaryUnits 0) = -((a * imaginaryUnits 1 - w • b) * imaginaryUnits 0) := by
  ext <;> simp [imaginaryUnits] <;> ring
theorem norm_mul_imaginaryUnits_sub_smul_eq (a b : ℍ) (w : ℝ) :
    ‖a * imaginaryUnits 0 * imaginaryUnits 1 - (-w) • (b * imaginaryUnits 0)‖ = ‖a * imaginaryUnits 1 - w • b‖ := by
  rw [mul_imaginaryUnits_sub_smul_eq_neg_mul, norm_neg, norm_mul, MonopoleEquations.norm_imaginaryUnits, mul_one]
theorem norm_mul_imaginaryUnits_sub_smul_of_norm_eq_one {c : ℍ} (hc : ‖c‖ = 1) (a b : ℍ) (w : ℝ) :
    ‖c * a * imaginaryUnits 1 - w • (c * b)‖ = ‖a * imaginaryUnits 1 - w • b‖ := by
  rw [show c * a * imaginaryUnits 1 - w • (c * b) = c * (a * imaginaryUnits 1 - w • b) by
    rw [mul_sub, mul_smul_comm, mul_assoc], norm_mul, hc, one_mul]

theorem framedDistSeedOrbit_bifundamentalSumConj [Fact ExistsOrbitTubularNeighborhood] (u : ℂ) (v : MatterSpace) : framedDistSeedOrbit (complexEmbedding u) (bifundamentalSumConj v) = framedDistSeedOrbit (complexEmbedding u) v := by
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  unfold framedDistSeedOrbit
  rw [toZetaFrame_complexEmbedding, toZetaFrame_complexEmbedding, ← bifundamentalSumConj_quaternionMul]
  exact (hT.distSeedOrbit_invariant _).2.1

end WindingClassRadialStability
end MonopoleEquations
