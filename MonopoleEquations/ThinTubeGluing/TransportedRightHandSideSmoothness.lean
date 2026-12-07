import MonopoleEquations.ThinTubeGluing.TransportedRightHandSideDeckInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

variable [Fact FrameChangeActionProperties]

theorem contDiff_positiveAction : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.positiveAction k) := by
  have e : (fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.positiveAction k) = fun k => (bifundamentalDoubletFirstRep.quaternionMul k.1).comp (bifundamentalDoubletFirstRep.groupAction k.2.2) := by
    funext k; rfl
  rw [e]
  exact (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp contDiff_fst).clm_comp (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))

theorem contDiff_star_spinGaugeMonoid : ContDiff ℝ ∞ (star : SpinGaugeMonoid 2 2 → SpinGaugeMonoid 2 2) := by
  have e : (star : SpinGaugeMonoid 2 2 → SpinGaugeMonoid 2 2) = fun k => (star k.1, star k.2.1, star k.2.2) := by funext k; rfl
  rw [e]
  exact (contDiff_star_quaternion.comp contDiff_fst).prodMk ((contDiff_star_quaternion.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_star_gaugeAmbientAlgebra.comp (contDiff_snd.comp contDiff_snd)))

theorem contDiff_equationSymmetryAction : ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  have h := (Fact.out : FrameChangeActionProperties)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem contDiffOn_rhsTransportedByLift_comp {Q : RealFourSpace → MatterSpace → EquationSpace} (hQ : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => Q p.1 p.2) {S : Set (ℝ × RealFourSpace × MatterSpace)}
    {k : RealFourSpace → SpinGaugeMonoid 2 2} {σ : RealFourSpace → RealFourSpace} (hk : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => k (σ z.2.1)) S)
    (hσ : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => σ z.2.1) S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => rhsTransportedByLift Q (k (σ z.2.1)) (σ z.2.1) z.2.2) S := by
  have hw : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => bifundamentalDoubletFirstRep.positiveAction (k (σ z.2.1)) z.2.2) S :=
    (contDiff_positiveAction.comp_contDiffOn hk).clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
  have hq : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × MatterSpace => Q (σ z.2.1) (bifundamentalDoubletFirstRep.positiveAction (k (σ z.2.1)) z.2.2)) S :=
    hQ.comp_contDiffOn (hσ.prodMk hw)
  exact ((contDiff_equationSymmetryAction.comp contDiff_star_spinGaugeMonoid).comp_contDiffOn hk).clm_apply hq

theorem gaugeToFibreAlgebra_actOnEquation_eq (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y = equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y := by
  simp only [FibreAlgebra.actOnEquation, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.adjointPart_mk, FibreAlgebraLinearMaps.negativePart_mk, equationSymmetryAction, QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, one_mul]
  rfl

theorem unitary_mul_gaugeFactor_eq_conj_mul {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (g : GaugeAmbientAlgebra 2 2) :
    k * ((1 : ℍ), (1 : ℍ), g) = ((1 : ℍ), (1 : ℍ), k.2.2 * g * star k.2.2) * k ∧
      star k * ((1 : ℍ), (1 : ℍ), k.2.2 * g * star k.2.2) = ((1 : ℍ), (1 : ℍ), g) * star k := by
  have hu := star_gauge_mul_self_and_mul_star_of_mem_unitary hk
  refine ⟨Prod.ext (by simp) (Prod.ext (by simp) ?_), Prod.ext (by simp) (Prod.ext (by simp) ?_)⟩
  · show k.2.2 * g = k.2.2 * g * star k.2.2 * k.2.2
    rw [mul_assoc, hu.1, mul_one]
  · show star k.2.2 * (k.2.2 * g * star k.2.2) = g * star k.2.2
    rw [← mul_assoc, ← mul_assoc, hu.1, one_mul]

theorem gaugeFactor_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [← rotationLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.2.2.2.1 0 g hg

theorem rhsTransportedByLift_apply_groupAction {L : DeckLattice} {ρ : ℝ} {Q : RealFourSpace → MatterSpace → EquationSpace} (hQ : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame Q) {k : SpinGaugeMonoid 2 2}
    (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {x : RealFourSpace} (hx : x ∈ tube ρ) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    (v : MatterSpace) : rhsTransportedByLift Q k x (bifundamentalDoubletFirstRep.groupAction g v) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation (rhsTransportedByLift Q k x v) := by
  obtain ⟨s1, s2⟩ := unitary_mul_gaugeFactor_eq_conj_mul hk g
  have hg' : k.2.2 * g * star k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    mul_mem (mul_mem (gauge_mem_unitary hk) hg) (Unitary.star_mem (gauge_mem_unitary hk))
  simp only [rhsTransportedByLift]
  rw [gaugeToFibreAlgebra_actOnEquation_eq, ← positiveAction_gauge_eq_groupAction g v, ← positiveAction_mul_apply, s1, positiveAction_mul_apply, positiveAction_gauge_eq_groupAction, hQ.map_groupAction x hx _ hg',
    ← equationSymmetryAction_mul_apply (star_mem_unitary_spinGaugeMonoid hk) (gaugeFactor_mem_unitary hg'), s2, equationSymmetryAction_mul_apply (gaugeFactor_mem_unitary hg) (star_mem_unitary_spinGaugeMonoid hk)]

theorem rhsTransportedByLift_positiveAction_eq_mul {Q : RealFourSpace → MatterSpace → EquationSpace} {k b : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (hb : b ∈ unitary (SpinGaugeMonoid 2 2)) (x : RealFourSpace) (v : MatterSpace) :
    rhsTransportedByLift Q k x (bifundamentalDoubletFirstRep.positiveAction b v) = equationSymmetryAction b (rhsTransportedByLift Q (k * b) x v) := by
  simp only [rhsTransportedByLift]
  rw [star_mul, positiveAction_mul_apply, equationSymmetryAction_mul_apply (star_mem_unitary_spinGaugeMonoid hb) (star_mem_unitary_spinGaugeMonoid hk), ← equationSymmetryAction_mul_apply hb (star_mem_unitary_spinGaugeMonoid hb),
    mul_star_self_of_mem_unitary hb, equationSymmetryAction_one_apply]

end MonopoleEquations.CoveringPushforward
