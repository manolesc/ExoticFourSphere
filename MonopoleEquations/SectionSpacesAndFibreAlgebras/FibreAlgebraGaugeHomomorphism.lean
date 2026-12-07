import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreAlgebraExponential
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem mul_eq_mk (w w' : FibreAlgebra r s V) :
    w.mul w' = FibreAlgebra.mk (w.gaugePart * w'.gaugePart) (w.adjointPart * w'.adjointPart) (w.positivePart * w'.positivePart) (w.negativePart * w'.negativePart) := rfl
theorem gaugeToFibreAlgebra_eq_mk (g : GaugeAmbientAlgebra r s) : P.gaugeToFibreAlgebra g = FibreAlgebra.mk g (InfinitesimalGaugeAlgebra.adjointAction g) (P.groupAction g) (P.groupAction g) := rfl
theorem infinitesimalToFibreAlgebra_eq_mk (ξ : InfinitesimalGaugeAlgebra r s) : P.infinitesimalToFibreAlgebra ξ = FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.bracket ξ) (P.infinitesimalAction ξ) (P.infinitesimalAction ξ) := rfl

section
variable [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary)
include hP

theorem mk_projections_and_star_inner :
    (∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
      (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m) ∧
    (∀ w : FibreAlgebra r s V, FibreAlgebra.mk w.gaugePart w.adjointPart w.positivePart w.negativePart = w) ∧
    (∀ w : FibreAlgebra r s V, w.star.gaugePart = star w.gaugePart ∧ (∀ ξ ζ, ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫) ∧
      (∀ v v', ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫) ∧ ∀ v v', ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, h16, h17⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact ⟨h15, h16, h17⟩

theorem exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra :
    (∃ L : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s, ∀ w, L w = w.gaugePart) ∧
    (∃ L : GaugeAmbientAlgebra r s × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) × (V →L[ℝ] V) × (V →L[ℝ] V) →L[ℝ] FibreAlgebra r s V,
      ∀ z, L z = FibreAlgebra.mk z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    (∃ L : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V, ∀ ξ, L ξ = P.infinitesimalToFibreAlgebra ξ) ∧ ContDiff ℝ ∞ P.gaugeToFibreAlgebra := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -, h11, -, -, h14, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact ⟨h8, h9, h11, h14⟩

theorem gaugePart_mk (g a p m) : (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g := ((mk_projections_and_star_inner hP).1 g a p m).1
theorem adjointPart_mk (g a p m) : (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a := ((mk_projections_and_star_inner hP).1 g a p m).2.1
theorem positivePart_mk (g a p m) : (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p := ((mk_projections_and_star_inner hP).1 g a p m).2.2.1
theorem negativePart_mk (g a p m) : (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m := ((mk_projections_and_star_inner hP).1 g a p m).2.2.2

theorem eq_of_components_eq {w w' : FibreAlgebra r s V} (h1 : w.gaugePart = w'.gaugePart) (h2 : w.adjointPart = w'.adjointPart) (h3 : w.positivePart = w'.positivePart)
    (h4 : w.negativePart = w'.negativePart) : w = w' := by
  rw [← (mk_projections_and_star_inner hP).2.1 w, ← (mk_projections_and_star_inner hP).2.1 w', h1, h2, h3, h4]

theorem mk_eq_mk_iff (g a p m g' a' p' m') : (FibreAlgebra.mk g a p m : FibreAlgebra r s V) = FibreAlgebra.mk g' a' p' m' ↔
    g = g' ∧ a = a' ∧ p = p' ∧ m = m' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← gaugePart_mk hP g a p m, h, gaugePart_mk hP]
    · rw [← adjointPart_mk hP g a p m, h, adjointPart_mk hP]
    · rw [← positivePart_mk hP g a p m, h, positivePart_mk hP]
    · rw [← negativePart_mk hP g a p m, h, negativePart_mk hP]
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem mk_mul_mk (g a p m g' a' p' m') :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).mul (FibreAlgebra.mk g' a' p' m') = FibreAlgebra.mk (g * g') (a * a') (p * p') (m * m') := by
  rw [mul_eq_mk, gaugePart_mk hP, gaugePart_mk hP, adjointPart_mk hP, adjointPart_mk hP, positivePart_mk hP, positivePart_mk hP, negativePart_mk hP, negativePart_mk hP]

theorem gaugePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := by rw [mul_eq_mk, gaugePart_mk hP]

theorem gaugeToFibreAlgebra_one : P.gaugeToFibreAlgebra 1 = (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V) := by
  rw [gaugeToFibreAlgebra_eq_mk, InfinitesimalGaugeAlgebra.adjointAction_one, hP.groupAction_one]

theorem gaugeToFibreAlgebra_mul (g h : GaugeAmbientAlgebra r s) : P.gaugeToFibreAlgebra (g * h) = (P.gaugeToFibreAlgebra g).mul (P.gaugeToFibreAlgebra h) := by
  rw [gaugeToFibreAlgebra_eq_mk, gaugeToFibreAlgebra_eq_mk, gaugeToFibreAlgebra_eq_mk, mk_mul_mk hP, InfinitesimalGaugeAlgebra.adjointAction_mul, hP.groupAction_mul]

theorem gaugeToFibreAlgebra_star (g : GaugeAmbientAlgebra r s) : P.gaugeToFibreAlgebra (star g) = (P.gaugeToFibreAlgebra g).star := by
  obtain ⟨h1, h2, h3, h4⟩ := (mk_projections_and_star_inner hP).2.2 (P.gaugeToFibreAlgebra g)
  refine eq_of_components_eq hP ?_ ?_ ?_ ?_
  · rw [h1, gaugeToFibreAlgebra_eq_mk, gaugeToFibreAlgebra_eq_mk, gaugePart_mk hP, gaugePart_mk hP]
  · refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℝ fun ζ ↦ ?_
    rw [h2, gaugeToFibreAlgebra_eq_mk, adjointPart_mk hP, gaugeToFibreAlgebra_eq_mk, adjointPart_mk hP, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, star_star]
  · refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun v' ↦ ?_
    rw [h3, gaugeToFibreAlgebra_eq_mk, positivePart_mk hP, gaugeToFibreAlgebra_eq_mk, positivePart_mk hP, hP.inner_groupAction_left, star_star]
  · refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun v' ↦ ?_
    rw [h4, gaugeToFibreAlgebra_eq_mk, negativePart_mk hP, gaugeToFibreAlgebra_eq_mk, negativePart_mk hP, hP.inner_groupAction_left, star_star]

theorem gaugeToFibreAlgebra_mul_star_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    (P.gaugeToFibreAlgebra g).mul (P.gaugeToFibreAlgebra g).star = FibreAlgebra.mk 1 1 1 1 ∧ (P.gaugeToFibreAlgebra g).star.mul (P.gaugeToFibreAlgebra g) = FibreAlgebra.mk 1 1 1 1 := by
  rw [← gaugeToFibreAlgebra_star hP, ← gaugeToFibreAlgebra_mul hP, ← gaugeToFibreAlgebra_mul hP, Unitary.mul_star_self_of_mem hg,
    Unitary.star_mul_self_of_mem hg, gaugeToFibreAlgebra_one hP]
  exact ⟨rfl, rfl⟩

theorem isCompact_image_unitary_gaugeToFibreAlgebra : IsCompact (P.gaugeToFibreAlgebra '' (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))) :=
  isCompact_coe_unitary.image (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).2.2.2.continuous

theorem gaugeToFibreAlgebra_mul_infinitesimalToFibreAlgebra {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    (P.gaugeToFibreAlgebra g).mul (P.infinitesimalToFibreAlgebra ξ) = (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ)).mul (P.gaugeToFibreAlgebra g) := by
  rw [gaugeToFibreAlgebra_eq_mk, infinitesimalToFibreAlgebra_eq_mk, infinitesimalToFibreAlgebra_eq_mk, mk_mul_mk hP, mk_mul_mk hP, mk_eq_mk_iff hP, hP.groupAction_mul_infinitesimalAction hg, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction,
    mul_assoc, Unitary.star_mul_self_of_mem hg, mul_one]
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ContinuousLinearMap.ext fun η ↦ ?_
  exact InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hg ξ η

end
end MonopoleEquations.FibreAlgebraExponential
