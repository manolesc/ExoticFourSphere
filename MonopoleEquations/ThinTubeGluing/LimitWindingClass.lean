import MonopoleEquations.ThinTubeGluing.DefectDensityAnnulusBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LimitDefectDensityBounds

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_mul]; rfl

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this

theorem norm_groupAction_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have h1 : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.inner_groupAction_left, ← groupAction_mul_apply, Unitary.star_mul_self_of_mem hg,
      MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1

theorem norm_apply_one_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖g.1 1‖ = 1 := by
  have h := Unitary.star_mul_self_of_mem hg
  have h1 : star (g.1 1) * g.1 1 = 1 := by
    have := congrArg (fun a : GaugeAmbientAlgebra 2 2 => a.1 1) h
    simpa using this
  have h2 : ‖g.1 1‖ * ‖g.1 1‖ = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg (g.1 1)]

theorem exp_two_pi_mul_I_eq_exp_zero : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
  push_cast; rw [Complex.exp_two_pi_mul_I]; simp

theorem hasWindingClass_two_mul_of_gauge_close [Fact CoverCoordinateDeckProperties] (R δ : ℝ) (ρ : ℝ) (G : RealFourSpace → GaugeAmbientAlgebra 2 2) (hG : IsSmoothUnitaryOn G (tube ρ))
    (Φc Φ : ℂ → MatterSpace) (hcirc : ∀ θ : ℝ, complexEmbedding (R * Complex.exp (θ * Complex.I)) ∈ tube ρ)
    (hcls : HasWindingClass 1 R δ Φc)
    (hclose : ∀ θ : ℝ, ‖Φ (R * Complex.exp (θ * Complex.I)) -
      bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding (R * Complex.exp (θ * Complex.I)))) (Φc (R * Complex.exp (θ * Complex.I)))‖ < δ) :
    HasWindingClass 1 R (2 * δ) Φ := by
  obtain ⟨g, hgc, hgu, hgθ, hg2⟩ := hcls
  have hl := continuous_complexEmbedding
  have hpath : Continuous fun θ : ℝ => complexEmbedding (R * Complex.exp (θ * Complex.I)) := by fun_prop
  refine ⟨fun θ => G (complexEmbedding (R * Complex.exp (θ * Complex.I))) * g θ,
    (hG.contDiffOn.continuousOn.comp_continuous hpath hcirc).mul hgc,
    fun θ => mul_mem (hG.mem_unitary _ (hcirc θ)) (hgu θ), fun θ hθ => ?_, ?_⟩
  · set w : ℂ := R * Complex.exp (θ * Complex.I)
    have e1 : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w) * g θ) basePointSpinor) =
        bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)) := by
      rw [groupAction_mul_apply, groupAction_quaternionMul_apply]
    have e2 : ‖bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (Φc w) - bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor))‖
        < δ := by
      rw [← map_sub, norm_groupAction_of_mem_unitary _ (hG.mem_unitary _ (hcirc θ))]; exact hgθ θ hθ
    rw [e1]
    calc _ ≤ ‖Φ w - bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (Φc w)‖ + ‖bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (Φc w) -
          bifundamentalDoubletFirstRep.groupAction (G (complexEmbedding w)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ + δ := add_lt_add (hclose θ) e2
      _ = 2 * δ := by ring
  · simp only
    rw [exp_two_pi_mul_I_eq_exp_zero]
    set a := G (complexEmbedding (R * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)))
    have ha : ‖a.1 1‖ = 1 := norm_apply_one_of_mem_unitary a (hG.mem_unitary _ (hcirc 0))
    have : (a * g (2 * Real.pi)).1 1 * imaginaryUnits 1 - (1 : ℝ) • (a * g 0).1 1 =
        a.1 1 * ((g (2 * Real.pi)).1 1 * imaginaryUnits 1 - (1 : ℝ) • (g 0).1 1) := by
      simp only [Prod.fst_mul, Pi.mul_apply, one_smul, mul_sub, mul_assoc]
    rw [this, norm_mul, ha, one_mul]
    exact hg2

end LimitDefectDensityBounds
end MonopoleEquations
