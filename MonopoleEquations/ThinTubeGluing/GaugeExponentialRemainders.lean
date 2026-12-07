import MonopoleEquations.ThinTubeGluing.QuadraticRemainderJetNormEstimate
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeExponentialExpansion

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

def inj (i : Fin 4) : GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra := piLpCLM fun j => if j = i then ContinuousLinearMap.id ℝ GaugeAlgebra else 0
def mapComponentwise : (GaugeAlgebra →L[ℝ] GaugeAlgebra) →L[ℝ] (CotangentTensor GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra) :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ (CotangentTensor GaugeAlgebra) GaugeAlgebra (CotangentTensor GaugeAlgebra) (inj i)).comp
    ((ContinuousLinearMap.compL ℝ (CotangentTensor GaugeAlgebra) GaugeAlgebra GaugeAlgebra).flip (piLpProj GaugeAlgebra i))
theorem mapComponentwise_apply (κ : GaugeAlgebra →L[ℝ] GaugeAlgebra) (a : CotangentTensor GaugeAlgebra) (j : Fin 4) : mapComponentwise κ a j = κ (a j) := by
  simp [mapComponentwise, inj]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp
def frameComponentMap : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ((RealFourSpace →L[ℝ] GaugeAlgebra) →L[ℝ] CotangentTensor GaugeAlgebra) :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] GaugeAlgebra) GaugeAlgebra (CotangentTensor GaugeAlgebra) (inj i)).comp
    ((ContinuousLinearMap.apply ℝ GaugeAlgebra).comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)))
theorem frameComponents_apply (E : RealFourSpace →L[ℝ] RealFourSpace) (D : RealFourSpace →L[ℝ] GaugeAlgebra) (j : Fin 4) :
    frameComponentMap E D j = D (E (EuclideanSpace.single j 1)) := by
  simp [frameComponentMap, inj]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

def frameDerivative (e : Frame) (η : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) : CotangentTensor GaugeAlgebra := frameComponentMap (e x) (fderiv ℝ η x)

def adjointSecondOrderRemainder (w : GaugeAlgebra) : GaugeAlgebra →L[ℝ] GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction (normalizedOneAdd w) - 1 - InfinitesimalGaugeAlgebra.bracket w
def adjointFirstOrderRemainder (w : GaugeAlgebra) : GaugeAlgebra →L[ℝ] GaugeAlgebra := InfinitesimalGaugeAlgebra.adjointAction (normalizedOneAdd w) - 1
def oneSubRightLogDeriv (w : GaugeAlgebra) : GaugeAlgebra →L[ℝ] GaugeAlgebra :=
  1 - InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip (star (normalizedOneAdd w)) ∘L fderiv ℝ normalizedOneAdd w)
def actionSecondOrderRemainder (w : GaugeAlgebra) : MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd w) - 1 - bifundamentalDoubletFirstRep.infinitesimalAction w
def actionFirstOrderRemainder (w : GaugeAlgebra) : MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd w) - 1

variable (h : NormalizedOneAddIsGaugeChart)
include h

theorem contDiff_adjointFirstOrderRemainder : ContDiff ℝ ∞ adjointFirstOrderRemainder := (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp h.1).sub contDiff_const
theorem contDiff_adjointSecondOrderRemainder : ContDiff ℝ ∞ adjointSecondOrderRemainder := (contDiff_adjointFirstOrderRemainder h).sub InfinitesimalGaugeAlgebra.bracket.contDiff
theorem contDiff_oneSubRightLogDeriv : ContDiff ℝ ∞ oneSubRightLogDeriv := by
  have hM : ContDiff ℝ ∞ fun w => (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip (star (normalizedOneAdd w)) :=
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip.contDiff.comp (GaugeAlgebraBracketFormulas.starCLM.contDiff.comp h.1)
  have hD : ContDiff ℝ ∞ (fderiv ℝ normalizedOneAdd) := (contDiff_infty_iff_fderiv.1 h.1).2
  exact contDiff_const.sub (contDiff_const.clm_comp (hM.clm_comp hD))
theorem contDiff_actionFirstOrderRemainder : ContDiff ℝ ∞ actionFirstOrderRemainder := (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp h.1).sub contDiff_const
theorem contDiff_actionSecondOrderRemainder : ContDiff ℝ ∞ actionSecondOrderRemainder := (contDiff_actionFirstOrderRemainder h).sub bifundamentalDoubletFirstRep.infinitesimalAction.contDiff

theorem adjointFirstOrderRemainder_zero : adjointFirstOrderRemainder 0 = 0 := by simp [adjointFirstOrderRemainder, h.2.1, InfinitesimalGaugeAlgebra.adjointAction_one]
theorem adjointSecondOrderRemainder_zero : adjointSecondOrderRemainder 0 = 0 := by simp [adjointSecondOrderRemainder, h.2.1, InfinitesimalGaugeAlgebra.adjointAction_one]
theorem actionFirstOrderRemainder_zero : actionFirstOrderRemainder 0 = 0 := by simp [actionFirstOrderRemainder, h.2.1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
theorem actionSecondOrderRemainder_zero : actionSecondOrderRemainder 0 = 0 := by simp [actionSecondOrderRemainder, h.2.1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
theorem oneSubRightLogDeriv_zero : oneSubRightLogDeriv 0 = 0 := by
  ext ξ
  simp [oneSubRightLogDeriv, h.2.1, h.2.2.1.fderiv, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]

theorem fderiv_adjointSecondOrderRemainder_zero : fderiv ℝ adjointSecondOrderRemainder 0 = 0 := by
  have h1 : HasFDerivAt InfinitesimalGaugeAlgebra.adjointAction (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (normalizedOneAdd 0)) (normalizedOneAdd 0) :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (normalizedOneAdd 0)).hasFDerivAt
  have h2 := h1.comp (0 : GaugeAlgebra) h.2.2.1
  rw [h.2.1] at h2
  have h3 : HasFDerivAt adjointSecondOrderRemainder ((fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra - InfinitesimalGaugeAlgebra.bracket) 0 :=
    (h2.sub_const 1).sub InfinitesimalGaugeAlgebra.bracket.hasFDerivAt
  rw [h3.fderiv]
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun ζ => ?_
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply]
  rw [GaugeAlgebraBracketFormulas.fderiv_adjointAction_apply, GaugeAlgebraBracketFormulas.bracket_def, star_one, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra, ← map_sub]
  convert (map_zero (InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)) using 2
  noncomm_ring

theorem fderiv_actionSecondOrderRemainder_zero : fderiv ℝ actionSecondOrderRemainder 0 = 0 := by
  have h1 : HasFDerivAt bifundamentalDoubletFirstRep.groupAction (fderiv ℝ bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd 0)) (normalizedOneAdd 0) := QuaternionicActionDerivative.hasFDerivAt_groupAction bifundamentalDoubletFirstRep_isQuaternionicUnitary _
  have h2 := h1.comp (0 : GaugeAlgebra) h.2.2.1
  rw [h.2.1] at h2
  have h3 : HasFDerivAt actionSecondOrderRemainder ((fderiv ℝ bifundamentalDoubletFirstRep.groupAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra - bifundamentalDoubletFirstRep.infinitesimalAction) 0 :=
    (h2.sub_const 1).sub bifundamentalDoubletFirstRep.infinitesimalAction.hasFDerivAt
  rw [h3.fderiv, show bifundamentalDoubletFirstRep.infinitesimalAction = (fderiv ℝ bifundamentalDoubletFirstRep.groupAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra from rfl, sub_self]

end GaugeExponentialExpansion
end MonopoleEquations
