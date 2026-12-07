import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ}

def restrictCLM (σ : Fin s' → Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s' :=
  (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ)).prod
    ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) (σ b)) ∘L
      ContinuousLinearMap.snd ℝ (Fin r → ℍ) (Fin s → ℂ))

theorem restrictCLM_apply (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) : restrictCLM σ g = GaugeAmbientAlgebra.restrict σ g := rfl

theorem restrict_mul (σ : Fin s' → Fin s) (g h : GaugeAmbientAlgebra r s) :
    GaugeAmbientAlgebra.restrict σ (g * h) = GaugeAmbientAlgebra.restrict σ g * GaugeAmbientAlgebra.restrict σ h := rfl

theorem restrict_star (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) :
    GaugeAmbientAlgebra.restrict σ (star g) = star (GaugeAmbientAlgebra.restrict σ g) := rfl

theorem restrict_one (σ : Fin s' → Fin s) : GaugeAmbientAlgebra.restrict σ (1 : GaugeAmbientAlgebra r s) = 1 := rfl

theorem restrict_mem_unitary (σ : Fin s' → Fin s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    GaugeAmbientAlgebra.restrict σ g ∈ unitary (GaugeAmbientAlgebra r s') := by
  rw [Unitary.mem_iff] at hg ⊢
  rw [← restrict_star, ← restrict_mul, ← restrict_mul, hg.1, hg.2]
  exact ⟨rfl, rfl⟩

theorem infinitesimalGaugeAlgebra_restrict_apply (σ : Fin s' → Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s') :
    InfinitesimalGaugeAlgebra.restrict σ ξ α = ξ (Sum.map id σ α) := rfl

theorem factor_sumMap_eq_inclusion (σ : Fin s' → Fin s) (α : GaugeAlgebraBasisIndex r s') :
    GaugeAlgebraBasisIndex.factor (Sum.map id σ α : GaugeAlgebraBasisIndex r s) = GaugeFactor.inclusion σ α.factor := by
  rcases α with ⟨a, k⟩ | b <;> rfl

theorem toGaugeAlgebra_restrict (σ : Fin s' → Fin s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ) = GaugeAmbientAlgebra.restrict σ (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem restrict_ofGaugeAlgebra (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (GaugeAmbientAlgebra.restrict σ g) := by
  ext (⟨a, k⟩ | b) <;> rfl

theorem restrict_bracket (σ : Fin s' → Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict σ ξ) (InfinitesimalGaugeAlgebra.restrict σ η) := by
  rw [GaugeAlgebraBracketFormulas.bracket_def, GaugeAlgebraBracketFormulas.bracket_def, restrict_ofGaugeAlgebra, toGaugeAlgebra_restrict, toGaugeAlgebra_restrict]; rfl

theorem restrict_adjointAction (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, restrict_ofGaugeAlgebra, toGaugeAlgebra_restrict]; rfl

theorem restrict_couplingScale (σ : Fin s' → Fin s) (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale t ξ) = InfinitesimalGaugeAlgebra.couplingScale (t ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  ext α; simp only [infinitesimalGaugeAlgebra_restrict_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, Function.comp_apply, factor_sumMap_eq_inclusion]

theorem sumMap_id_injective (σ : Fin s' → Fin s) (hσ : Function.Injective σ) :
    Function.Injective (Sum.map id σ : GaugeAlgebraBasisIndex r s' → GaugeAlgebraBasisIndex r s) :=
  Sum.map_injective.2 ⟨Function.injective_id, hσ⟩

theorem restrict_basisVector_sumMap (σ : Fin s' → Fin s) (hσ : Function.Injective σ) (α : GaugeAlgebraBasisIndex r s') :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (Sum.map id σ α)) = InfinitesimalGaugeAlgebra.basisVector α := by
  ext β
  simp only [infinitesimalGaugeAlgebra_restrict_apply, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, (sumMap_id_injective σ hσ).eq_iff]

theorem restrict_basisVector_eq_zero_of_not_mem_range (σ : Fin s' → Fin s) {b : Fin s} (hb : b ∉ Set.range σ) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (.inr b : GaugeAlgebraBasisIndex r s)) = 0 := by
  ext β
  rcases β with ⟨a, k⟩ | c
  · simp [infinitesimalGaugeAlgebra_restrict_apply, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
  · simp only [infinitesimalGaugeAlgebra_restrict_apply, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Sum.map_inr, Sum.inr.injEq]
    rw [if_neg (fun h => hb ⟨c, h⟩)]; rfl

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

end FactorRestriction
end MonopoleEquations
