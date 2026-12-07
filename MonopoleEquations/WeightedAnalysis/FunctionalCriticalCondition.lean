import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace RapidEquivariantSection
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exists_mem_rapidEquivariantSubmodule_eqOn [Fact ScaledDerivBoundedCalculus] (σ : W →L[ℝ] W) (f : ℂ → W) (hf : IsRapidlyDecaying f)
    (he : ∀ z ∈ originComplement, f z = σ (f (-z))) : ∃ u : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement, u.1 z = f z := by
  classical
  have hfz : ∀ z ∈ originComplement, (if z = 0 then 0 else f z) = f z := fun z hz => if_neg hz
  refine ⟨⟨fun z => if z = 0 then 0 else f z, fun p =>
    ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.1 p f _ (hf p) (fun z hz => (hfz z hz).symm), if_pos rfl,
    fun z => ?_⟩, hfz⟩
  by_cases hz : z = 0
  · subst hz; simp
  · have hz' : -z ≠ 0 := neg_ne_zero.2 hz
    simp only [if_neg hz, if_neg hz']
    exact he z hz

theorem cutoff_neg [Fact ScaleFunctionsProperties] (z : ℂ) : diskCutoff (-z) = diskCutoff z :=
  (Fact.out : ScaleFunctionsProperties).2.2.1 z |>.2.2.2.1

theorem connectionWeight_ne_zero [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) : connectionWeight z ≠ 0 :=
  ((Fact.out : WeightProperties).2.2.1.pos z hz).ne'

theorem connectionWeight_neg [Fact WeightProperties] (z : ℂ) : connectionWeight (-z) = connectionWeight z :=
  ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.1

end RapidEquivariantSection
open RapidEquivariantSection WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem existsSectionOfRapidRemainder [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] : ExistsSectionOfRapidRemainder := by
  intro D _
  have hpar := (Fact.out : TipParallelSectionProperties) D ‹_›
  refine ⟨fun G c w hw hG hR => ?_, fun ξ ζ hζ hξ hR => ?_⟩
  · have hone : fibreNegationSymmetry fibreOne = fibreOne := by
      have h1 : (1 : ℂ) ∈ originComplement := one_ne_zero
      have h := ((hpar.2.1 fibreOne hpar.1).2.2.2.2.2 1 h1).1
      have ha := fun z => (hpar.2.2.2.1 fibreOne fibreOne 0 z).2.2.1
      rw [ha, ha] at h
      exact h.symm
    have hpw : ∀ z ∈ originComplement, D.fibreAlgebraAngularTransport w z = fibreNegationSymmetry (D.fibreAlgebraAngularTransport w (-z)) :=
      fun z hz => ((hpar.2.1 w hw).2.2.2.2.2 z hz).1
    obtain ⟨u, hu⟩ := exists_mem_rapidEquivariantSubmodule_eqOn fibreNegationSymmetry _ hR (fun z hz => by
      rw [map_smul, map_sub, map_sub, map_smul, map_smul, ← hG z hz, hone, ← hpw z hz,
        connectionWeight_neg, cutoff_neg])
    refine ⟨(WithLp.toLp 2 (c, ⟨w, hw⟩), u), rfl, rfl, fun z hz => ?_⟩
    show c • fibreOne + diskCutoff z • D.fibreAlgebraAngularTransport w z + connectionWeight z • u.1 z = G z
    rw [hu z hz, smul_smul, mul_inv_cancel₀ (connectionWeight_ne_zero hz), one_smul]
    abel
  · have hpw : ∀ z ∈ originComplement, D.gaugeAlgebraAngularTransport ζ z = gaugeNegationSymmetry (D.gaugeAlgebraAngularTransport ζ (-z)) :=
      fun z hz => ((hpar.2.2.1 ζ hζ).2.2 z hz).1
    obtain ⟨u, hu⟩ := exists_mem_rapidEquivariantSubmodule_eqOn gaugeNegationSymmetry _ hR (fun z hz => by
      rw [map_smul, map_sub, map_smul, ← hξ z hz, ← hpw z hz, connectionWeight_neg, cutoff_neg])
    refine ⟨(⟨ζ, hζ⟩, u), rfl, fun z hz => ?_⟩
    show diskCutoff z • D.gaugeAlgebraAngularTransport ζ z + connectionWeight z • u.1 z = ξ z
    rw [hu z hz, smul_smul, mul_inv_cancel₀ (connectionWeight_ne_zero hz), one_smul]
    abel

instance instFactFunctionalCriticalCondition
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] : Fact ExistsSectionOfRapidRemainder :=
  ⟨existsSectionOfRapidRemainder⟩
end MonopoleEquations
