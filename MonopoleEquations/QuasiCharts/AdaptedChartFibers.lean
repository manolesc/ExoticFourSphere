import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.QuasiCharts.ShearMapCharts

open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient FourManifoldQuotient.TorusAngleCoordinates

noncomputable section

namespace MonopoleEquations
namespace TorusFillingCharts
open TubeModelGeometry

theorem evenCoordsToComplex_negPlaneInvolution (x : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution x) = -evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex, negPlaneInvolution]

theorem adaptedChartMap_negPlaneInvolution_and_norm_snd (x : RealFourSpace) : adaptedChartMap (negPlaneInvolution x) = ((adaptedChartMap x).1, -(adaptedChartMap x).2) ∧ branchedCoverMap (negPlaneInvolution x) = branchedCoverMap x ∧
    ‖(adaptedChartMap x).2‖ = ‖evenCoordsToComplex x‖ / invTubeRadius := by
  have h1 : (negPlaneInvolution x) 1 = x 1 := by simp [negPlaneInvolution]
  have h3 : (negPlaneInvolution x) 3 = x 3 := by simp [negPlaneInvolution]
  have e : adaptedChartMap (negPlaneInvolution x) = ((adaptedChartMap x).1, -(adaptedChartMap x).2) := by
    simp only [adaptedChartMap, evenCoordsToComplex_negPlaneInvolution, h1, h3, neg_div]
  refine ⟨e, ?_, ?_⟩
  · simp only [branchedCoverMap, e, neg_sq]
  · simp [adaptedChartMap, norm_div, abs_of_pos invTubeRadius_pos]

theorem adaptedChartMap_eq_iff_exists_angleShift (x x' : RealFourSpace) : adaptedChartMap x = adaptedChartMap x' ↔ ∃ a b : ℤ, x' = angleShift (a * (2 * π)) (b * (2 * π)) x := by
  constructor
  · intro h
    simp only [adaptedChartMap, Prod.mk.injEq] at h
    obtain ⟨⟨h3, h1⟩, h2⟩ := h
    obtain ⟨m3, hm3⟩ := Circle.exp_eq_exp.1 h3
    obtain ⟨m1, hm1⟩ := Circle.exp_eq_exp.1 h1
    have hp : evenCoordsToComplex x = evenCoordsToComplex x' := by
      have := invTubeRadius_pos.ne'
      rwa [div_left_inj' (by exact_mod_cast this)] at h2
    refine ⟨-m1, -m3, ?_⟩
    apply ext_of_evenCoordsToComplex_eq
    · rw [← hp]; apply Complex.ext <;> simp [evenCoordsToComplex, angleShift]
    · simp [angleShift]; push_cast; linarith
    · simp [angleShift]; push_cast; linarith
  · rintro ⟨a, b, rfl⟩
    have hp : evenCoordsToComplex (angleShift (a * (2 * π)) (b * (2 * π)) x) = evenCoordsToComplex x := by
      apply Complex.ext <;> simp [evenCoordsToComplex, angleShift]
    simp only [adaptedChartMap, hp]
    simp [angleShift, Circle.exp_add, Circle.exp_int_mul_two_pi]

theorem branchedCoverMap_eq_iff (x x' : RealFourSpace) : branchedCoverMap x = branchedCoverMap x' ↔ adaptedChartMap x' = adaptedChartMap x ∨ adaptedChartMap x' = adaptedChartMap (negPlaneInvolution x) := by
  rw [(adaptedChartMap_negPlaneInvolution_and_norm_snd x).1]
  simp only [branchedCoverMap]
  generalize adaptedChartMap x = A
  generalize adaptedChartMap x' = A'
  obtain ⟨t, z⟩ := A
  obtain ⟨t', z'⟩ := A'
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨rfl, by rw [h, neg_neg]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, by rw [neg_sq]⟩

end TorusFillingCharts
end MonopoleEquations
