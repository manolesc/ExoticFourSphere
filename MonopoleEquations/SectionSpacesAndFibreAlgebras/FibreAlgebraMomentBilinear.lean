import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraQuadraticTerms
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraLinearMaps
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (P : QuaternionicRepresentation r s V)

theorem infinitesimalActionDual_add_left (v v' w : V) : P.infinitesimalActionDual (v + v') w = P.infinitesimalActionDual v w + P.infinitesimalActionDual v' w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_left]
theorem infinitesimalActionDual_add_right (v w w' : V) : P.infinitesimalActionDual v (w + w') = P.infinitesimalActionDual v w + P.infinitesimalActionDual v w' := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_right]
theorem infinitesimalActionDual_smul_left (c : ℝ) (v w : V) : P.infinitesimalActionDual (c • v) w = c • P.infinitesimalActionDual v w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_smul_left]
theorem infinitesimalActionDual_smul_right (c : ℝ) (v w : V) : P.infinitesimalActionDual v (c • w) = c • P.infinitesimalActionDual v w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_smul_right]

def momentBilinearCLM : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  continuousBilinearMapOfBilinear (fun u v => P.gaugeFixingQuadraticPart u v)
    (fun x x' y => by simp [QuaternionicRepresentation.gaugeFixingQuadraticPart, infinitesimalActionDual_add_left, Finset.sum_add_distrib]; abel)
    (fun c x y => by simp [QuaternionicRepresentation.gaugeFixingQuadraticPart, infinitesimalActionDual_smul_left, Finset.smul_sum, smul_sub])
    (fun x y y' => by simp [QuaternionicRepresentation.gaugeFixingQuadraticPart, infinitesimalActionDual_add_right, Finset.sum_add_distrib]; abel)
    (fun c x y => by simp [QuaternionicRepresentation.gaugeFixingQuadraticPart, infinitesimalActionDual_smul_right, Finset.smul_sum, smul_sub])
theorem quadraticPartBilinear_apply (u v : ConfigurationFibre r s V) : momentBilinearCLM P u v = P.gaugeFixingQuadraticPart u v := rfl

def ofInfinitesimalGaugeAlgebraCLM : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V := ofComponentsCLM ∘L (InfinitesimalGaugeAlgebra.toGaugeAlgebra.prod (InfinitesimalGaugeAlgebra.bracket.prod (P.infinitesimalAction.prod P.infinitesimalAction)))
theorem ofInfinitesimalGaugeAlgebraCLM_apply (ξ : InfinitesimalGaugeAlgebra r s) : ofInfinitesimalGaugeAlgebraCLM P ξ = P.infinitesimalToFibreAlgebra ξ := rfl

def algebraStarCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := continuousLinearMapOfLinear (fun x => star x) (fun x y => star_add x y) gaugeAmbientAlgebra_star_smul

theorem contDiff_adjointAction : ContDiff ℝ ∞ (fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g) := by
  have h : (fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g) = fun g => InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L
      (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g (algebraStarCLM g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) := by
    funext g; rfl
  rw [h]
  exact contDiff_const.clm_comp
    ((((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).contDiff).clm_apply
      (algebraStarCLM (r := r) (s := s)).contDiff).clm_comp contDiff_const)

theorem contDiff_gaugeToFibreAlgebra (hP : P.IsQuaternionicUnitary) : ContDiff ℝ ∞ P.gaugeToFibreAlgebra := by
  have h : P.gaugeToFibreAlgebra = fun g => ofComponentsCLM (g, InfinitesimalGaugeAlgebra.adjointAction g, P.groupAction g, P.groupAction g) := rfl
  rw [h]
  exact ofComponentsCLM.contDiff.comp (contDiff_id.prodMk ((contDiff_adjointAction).prodMk
    (hP.contDiff_groupAction.prodMk hP.contDiff_groupAction)))

end FibreAlgebraLinearMaps
end MonopoleEquations
