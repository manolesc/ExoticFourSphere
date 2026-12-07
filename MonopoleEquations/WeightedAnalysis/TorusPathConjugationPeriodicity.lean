import MonopoleEquations.WeightedAnalysis.PolarAngleSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem adjointAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction (g * h) ξ = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction h ξ) := by rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
theorem gaugeNegationSymmetry_eq_adjointAction (ξ : GaugeAlgebra) : gaugeNegationSymmetry ξ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ := rfl
theorem ofGaugeAlgebra_mul_mul_star (g a : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * a * star g) = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.ofGaugeAlgebra a) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, star_mul, star_mul, star_star]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
theorem ofGaugeAlgebra_commutator (ζ : GaugeAlgebra) (a : GaugeAmbientAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * a - a * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ) = InfinitesimalGaugeAlgebra.bracket ζ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra a) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, star_sub, star_mul, star_mul, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra]
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, neg_mul, mul_neg, smul_sub]
  module

section
variable [Fact FieldComponentProperties] [Fact FrameChangeActionProperties]
variable (D : CouplingPath)

theorem mem_fibreAlgebraLimitSubspace_iff (w : ModelFibreAlgebra) : w ∈ D.fibreAlgebraLimitSubspace ↔
    fibreNegationSymmetry (torusPathConj D.path.exponentsStart Real.pi w) = w ∧ fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsEnd - D.path.exponentsStart))) w = 0 := by
  simp [CouplingPath.fibreAlgebraLimitSubspace, sub_eq_zero, torusPathConj, torusPathElement]
theorem mem_gaugeAlgebraLimitSubspace_iff (ξ : GaugeAlgebra) : ξ ∈ D.gaugeAlgebraLimitSubspace ↔
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) ξ = ξ ∧ InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsEnd - D.path.exponentsStart)) ξ = 0 := by
  simp [CouplingPath.gaugeAlgebraLimitSubspace, sub_eq_zero]
end

theorem gaugePart_zero : (0 : ModelFibreAlgebra).gaugePart = 0 := by rw [← gaugePartCLM_apply, map_zero]
theorem adjointPart_zero : (0 : ModelFibreAlgebra).adjointPart = 0 := by rw [← gaugeAdjointActionCLM_apply, map_zero]
theorem infinitesimalToFibreAlgebra_zero : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra 0 : ModelFibreAlgebra) = 0 := by rw [← ofInfinitesimalGaugeCLM_apply, map_zero]

section
variable [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] (D : CouplingPath)

theorem torusPathConj_pi_of_mem_fibreAlgebraLimitSubspace {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : torusPathConj D.path.exponentsStart Real.pi w = fibreNegationSymmetry w := by
  have h := congrArg fibreNegationSymmetry ((mem_fibreAlgebraLimitSubspace_iff D w).1 hw).1
  rwa [fibreNegationSymmetry_fibreNegationSymmetry] at h
theorem periodic_torusPathConj_of_mem {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : Function.Periodic (fun θ => torusPathConj D.path.exponentsStart θ w) (2 * Real.pi) := by
  intro θ
  simp only
  rw [torusPathConj_add, two_mul, torusPathConj_add, torusPathConj_pi_of_mem_fibreAlgebraLimitSubspace D hw, ← fibreNegationSymmetry_torusPathConj, torusPathConj_pi_of_mem_fibreAlgebraLimitSubspace D hw, fibreNegationSymmetry_fibreNegationSymmetry]
theorem adjointAction_torusExp_pi_of_mem {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) : InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ = gaugeNegationSymmetry ξ := by
  have h := ((mem_gaugeAlgebraLimitSubspace_iff D ξ).1 hξ).1
  rw [adjointAction_mul_apply, ← gaugeNegationSymmetry_eq_adjointAction] at h
  have := congrArg gaugeNegationSymmetry h
  rwa [gaugeNegationSymmetry_gaugeNegationSymmetry] at this
theorem periodic_adjointAction_torusExp_of_mem {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) :
    Function.Periodic (fun θ => InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ) (2 * Real.pi) := by
  have key : InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ) = ξ := by
    rw [adjointAction_torusExp_pi_of_mem D hξ, gaugeNegationSymmetry_eq_adjointAction, ← adjointAction_mul_apply, torusExp_mul_imaginaryUnitGauge, adjointAction_mul_apply, ← gaugeNegationSymmetry_eq_adjointAction, adjointAction_torusExp_pi_of_mem D hξ, gaugeNegationSymmetry_gaugeNegationSymmetry]
  intro θ
  simp only
  rw [torusExp_add, adjointAction_mul_apply, two_mul, torusExp_add, adjointAction_mul_apply, key]
theorem contDiff_torusPathConj_apply (w : ModelFibreAlgebra) : ContDiff ℝ ∞ (fun θ => torusPathConj D.path.exponentsStart θ w) :=
  contDiff_of_hasDerivAt_clm_apply (fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector D.path.exponentsStart))) fun θ => hasDerivAt_torusPathConj _ θ w
theorem contDiff_adjointAction_torusExp_apply (ξ : GaugeAlgebra) : ContDiff ℝ ∞ (fun θ => InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ) :=
  contDiff_of_hasDerivAt_clm_apply (InfinitesimalGaugeAlgebra.bracket (torusVector D.path.exponentsStart)) fun θ => hasDerivAt_adjointAction_torusExp _ θ ξ

theorem star_mem_fibreAlgebraLimitSubspace {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : w.star ∈ D.fibreAlgebraLimitSubspace := by
  obtain ⟨h1, h2⟩ := (mem_fibreAlgebraLimitSubspace_iff D w).1 hw
  refine (mem_fibreAlgebraLimitSubspace_iff D _).2 ⟨by rw [torusPathConj_star, fibreNegationSymmetry_star, h1], ?_⟩
  rw [fibreCommutator_apply] at h2 ⊢
  have a := congrArg FibreAlgebra.star (sub_eq_zero.1 h2)
  rw [fibreAlgebra_star_mul, fibreAlgebra_star_mul, star_infinitesimalToFibreAlgebra, fibreAlgebra_mul_neg, fibreAlgebra_neg_mul, neg_inj] at a
  exact sub_eq_zero.2 a.symm
theorem ofGaugeAlgebra_gaugePart_mem_gaugeAlgebraLimitSubspace {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart ∈ D.gaugeAlgebraLimitSubspace := by
  obtain ⟨h1, h2⟩ := (mem_fibreAlgebraLimitSubspace_iff D w).1 hw
  refine (mem_gaugeAlgebraLimitSubspace_iff D _).2 ⟨?_, ?_⟩
  · have e : (fibreNegationSymmetry (torusPathConj D.path.exponentsStart Real.pi w)).gaugePart = w.gaugePart := by rw [h1]
    rw [gaugePart_fibreNegationSymmetry, gaugePart_torusPathConj] at e
    rw [← ofGaugeAlgebra_mul_mul_star, star_mul]
    conv_rhs => rw [← e]
    simp only [mul_assoc]
  · rw [← ofGaugeAlgebra_commutator, ← gaugePart_infinitesimalToFibreAlgebra, ← gaugePart_mul, ← gaugePart_mul, ← gaugePart_sub, ← fibreCommutator_apply, h2, gaugePart_zero, map_zero]
theorem mul_mem_fibreAlgebraLimitSubspace {w w' : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (hw' : w' ∈ D.fibreAlgebraLimitSubspace) : w.mul w' ∈ D.fibreAlgebraLimitSubspace := by
  obtain ⟨h1, h2⟩ := (mem_fibreAlgebraLimitSubspace_iff D w).1 hw
  obtain ⟨h1', h2'⟩ := (mem_fibreAlgebraLimitSubspace_iff D w').1 hw'
  refine (mem_fibreAlgebraLimitSubspace_iff D _).2 ⟨by rw [torusPathConj_mul, fibreNegationSymmetry_mul, h1, h1'], ?_⟩
  rw [fibreCommutator_apply] at h2 h2' ⊢
  rw [← fibreAlgebra_mul_assoc, sub_eq_zero.1 h2, fibreAlgebra_mul_assoc w _ w', sub_eq_zero.1 h2', ← fibreAlgebra_mul_assoc w w', sub_self]
theorem adjointPart_apply_mem_gaugeAlgebraLimitSubspace {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) : w.adjointPart ξ ∈ D.gaugeAlgebraLimitSubspace := by
  obtain ⟨h1, h2⟩ := (mem_fibreAlgebraLimitSubspace_iff D w).1 hw
  obtain ⟨k1, k2⟩ := (mem_gaugeAlgebraLimitSubspace_iff D ξ).1 hξ
  refine (mem_gaugeAlgebraLimitSubspace_iff D _).2 ⟨?_, ?_⟩
  · have hη : gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ) = ξ := by rw [gaugeNegationSymmetry_eq_adjointAction, ← adjointAction_mul_apply, k1]
    have hu := Unitary.star_mul_self_of_mem (torusExp_mem_unitary D.path.exponentsStart Real.pi)
    symm
    calc w.adjointPart ξ = (fibreNegationSymmetry (torusPathConj D.path.exponentsStart Real.pi w)).adjointPart ξ := by rw [h1]
      _ = (fibreNegationSymmetry (torusPathConj D.path.exponentsStart Real.pi w)).adjointPart (gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ)) := by rw [hη]
      _ = gaugeNegationSymmetry ((torusPathConj D.path.exponentsStart Real.pi w).adjointPart (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ)) := adjointPart_fibreNegationSymmetry_apply _ _
      _ = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) (w.adjointPart (InfinitesimalGaugeAlgebra.adjointAction (star (torusExp D.path.exponentsStart Real.pi))
            (InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart Real.pi) ξ)))) := by rw [adjointPart_torusPathConj]; rfl
      _ = InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) (w.adjointPart ξ) := by
          rw [← adjointAction_mul_apply (star _), hu, InfinitesimalGaugeAlgebra.adjointAction_one, adjointAction_mul_apply, gaugeNegationSymmetry_eq_adjointAction]; rfl
  · have e := congrArg FibreAlgebra.adjointPart h2
    rw [fibreCommutator_apply, adjointPart_sub, adjointPart_mul, adjointPart_mul, adjointPart_infinitesimalToFibreAlgebra, adjointPart_zero] at e
    have := congrArg (fun T => T ξ) e
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.mul_apply,
      k2, map_zero, sub_zero] at this
    exact this
theorem infinitesimalToFibreAlgebra_mem_fibreAlgebraLimitSubspace {ξ : GaugeAlgebra} (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) : bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ ∈ D.fibreAlgebraLimitSubspace := by
  obtain ⟨k1, k2⟩ := (mem_gaugeAlgebraLimitSubspace_iff D ξ).1 hξ
  refine (mem_fibreAlgebraLimitSubspace_iff D _).2 ⟨?_, ?_⟩
  · rw [torusPathConj_infinitesimalToFibreAlgebra, fibreNegationSymmetry_infinitesimalToFibreAlgebra, gaugeNegationSymmetry_eq_adjointAction, ← adjointAction_mul_apply, k1]
  · rw [fibreCommutator_apply, infinitesimalToFibreAlgebra_bracket, k2, infinitesimalToFibreAlgebra_zero]
theorem fibreOne_mem_fibreAlgebraLimitSubspace : fibreOne ∈ D.fibreAlgebraLimitSubspace := by
  refine (mem_fibreAlgebraLimitSubspace_iff D _).2 ⟨by rw [torusPathConj_fibreOne, fibreNegationSymmetry_fibreOne], ?_⟩
  rw [fibreCommutator_apply, mul_fibreOne, fibreOne_mul, sub_self]
end
end TorusPathConjugation
end MonopoleEquations
