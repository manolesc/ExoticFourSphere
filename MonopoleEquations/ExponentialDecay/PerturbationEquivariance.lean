import MonopoleEquations.ExponentialDecay.NormalizedFrameBounds
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

def curvaturePerturbation (e : ℂ → BoundedPolynomialMap) (a : Fin 3) (p : RealFourSpace × MatterSpace) : GaugeAlgebra := ((e (planeComplexCoord p.1)).eval p.2).fst a
def matterPerturbation (e : ℂ → BoundedPolynomialMap) (p : RealFourSpace × MatterSpace) : MatterSpace := ((e (planeComplexCoord p.1)).eval p.2).snd

theorem one_one_mem_unitary_spinGaugeMonoid (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  constructor
  · show ((star (1 : ℍ) * 1, star (1 : ℍ) * 1, star g * g) : SpinGaugeMonoid 2 2) = 1
    rw [hg.1]; simp
  · show (((1 : ℍ) * star 1, (1 : ℍ) * star 1, g * star g) : SpinGaugeMonoid 2 2) = 1
    rw [hg.2]; simp

theorem eval_groupAction_of_isEquivariant [Fact FrameChangeActionProperties] (q : BoundedPolynomialMap) (hq : q.IsEquivariant) (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    (∀ a, (q.eval (bifundamentalDoubletFirstRep.groupAction g v)).fst a = InfinitesimalGaugeAlgebra.adjointAction g ((q.eval v).fst a)) ∧
    (q.eval (bifundamentalDoubletFirstRep.groupAction g v)).snd = bifundamentalDoubletFirstRep.groupAction g ((q.eval v).snd) := by
  have hk := one_one_mem_unitary_spinGaugeMonoid g hg
  have hF := ((Fact.out : FrameChangeActionProperties).1 (1, 1, g) 1 hk (one_mem _)).2.2.2.2.2.1 q v
  rw [hq g hg] at hF
  have hq1 : bifundamentalDoubletFirstRep.quaternionMul 1 = 1 := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one
  have hP : bifundamentalDoubletFirstRep.positiveAction ((1, 1, g) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.groupAction g := by simp [QuaternionicRepresentation.positiveAction, hq1]
  rw [hP] at hF
  rw [hF]
  constructor
  · intro a
    fin_cases a <;> simp [equationSymmetryAction, orthogonalSumProd, selfDualTensorMap, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three] <;> rfl
  · simp [equationSymmetryAction, orthogonalSumProd, QuaternionicRepresentation.negativeAction, hq1]; rfl

end PolynomialPerturbationJets
end MonopoleEquations
