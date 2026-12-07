import MonopoleEquations.RoundFourSphere.ZeroSetConnectionOfSection
open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualZeroSet

variable {r s : ℕ}

theorem adjointConnection_smul (f : RealFourSpace → ℝ) (A : GaugePotential r s) :
    adjointConnection (fun x => f x • A x) = fun x => f x • adjointConnection A x := by
  funext x i; simp [adjointConnection]

theorem codiffSelfDualOperator_snd_stereographicSphere [Fact GaugeConformalChange] [Fact CodiffSelfDualIdentities] (A b : GaugePotential r s) (y : RealFourSpace) (hb : DifferentiableAt ℝ b y) :
    (codiffSelfDualOperator Frame.stereographicSphere (adjointConnection (fun x => roundConformalFactor x • A x)) (fun x => roundConformalFactor x • b x) y).snd =
      roundConformalFactor y ^ 2 • (codiffSelfDualOperator Frame.flat (adjointConnection A) b y).snd := by
  rw [((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize _ _ _ y).2.1, ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize _ _ _ y).2.1, adjointConnection_smul,
    stereographicSphere_eq_conf_flat, (((Fact.out : GaugeConformalChange).antisymmetrize_divergence_conformalRescale flat_smoothOn_univ contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) y
      trivial).1 b hb).1, map_smul]

theorem covariantDeriv_stereographicSphere [Fact MetricConformalChange] (A : GaugePotential r s) (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) (y : RealFourSpace) :
    covariantDeriv Frame.stereographicSphere (adjointConnection (fun x => roundConformalFactor x • A x)) ξ y = roundConformalFactor y • covariantDeriv Frame.flat (adjointConnection A) ξ y := by
  rw [adjointConnection_smul, stereographicSphere_eq_conf_flat]
  ext i
  simp [covariantDeriv, covariantDerivAlong, (Fact.out : MetricConformalChange).directionalDeriv_conformalRescale, smul_add]

theorem zeroRepresentation_deformationOperator_fst_snd (t : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → ZeroDimensionalInnerProductSpace) (w : RealFourSpace → ConfigurationFibre r s ZeroDimensionalInnerProductSpace) (x : RealFourSpace) :
    ((zeroRepresentation r s).deformationOperator t e A Φ w x).fst.snd = (codiffSelfDualOperator e (adjointConnection A) (fun y => (w y).fst) x).snd := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, zeroRepresentation_scaledMomentMap]

end AntiSelfDualZeroSet
end MonopoleEquations
