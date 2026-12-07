import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem toLp_fst_snd {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (w : OrthogonalSum W W') :
    WithLp.toLp 2 (w.fst, w.snd) = w := rfl

theorem cotangentTensor_adjointConnection_add (e : Frame) (A : GaugePotential r s) (a : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) (i : Fin 4)
    (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : (adjointConnection (fun y => A y + a y)).cotangentTensor e x i w =
      (adjointConnection A).cotangentTensor e x i w + WithLp.toLp 2 (fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (w j)) := by
  ext j
  simp [Connection.cotangentTensor_apply, adjointConnection]
  abel

theorem covariantDeriv_adjointConnection_add (e : Frame) (A : GaugePotential r s) (a v : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) :
    covariantDeriv e ((adjointConnection (fun y => A y + a y)).cotangentTensor e) v x = covariantDeriv e ((adjointConnection A).cotangentTensor e) v x +
      WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (v x j))) := by
  ext i j
  simp only [covariantDeriv_apply, covariantDerivAlong, cotangentTensor_adjointConnection_add, PiLp.add_apply]
  simp
  abel

theorem divergence_adjointConnection_add (e : Frame) (A : GaugePotential r s) (a v : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) :
    divergence e (adjointConnection (fun y => A y + a y)) v x = divergence e (adjointConnection A) v x + ∑ i, InfinitesimalGaugeAlgebra.bracket (a x i) (v x i) := by
  simp only [divergence, covariantDeriv_adjointConnection_add, PiLp.add_apply, Finset.sum_add_distrib]

theorem firstOrderOperator_add_potential (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (a : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperator e (fun y => A y + a y) ψ x = P.chiralOperator e A ψ x + ∑ i, P.symbol i (P.infinitesimalAction (a x i) (ψ x)) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, PiLp.add_apply, map_add,
    ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  abel

theorem add_adjointAction_sub_ofGaugeAlgebra_eq (g G : GaugeAmbientAlgebra r s) (hg : g * star g = 1) (A a : InfinitesimalGaugeAlgebra r s) :
    A + InfinitesimalGaugeAlgebra.adjointAction g a - InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((G + InfinitesimalGaugeAlgebra.toGaugeAlgebra A * g - g * InfinitesimalGaugeAlgebra.toGaugeAlgebra A) * star g) =
      InfinitesimalGaugeAlgebra.adjointAction g (A + a) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (G * star g) := by
  rw [sub_mul, add_mul, map_sub, map_add, mul_assoc (InfinitesimalGaugeAlgebra.toGaugeAlgebra A), hg, mul_one, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, map_add]
  have : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra A * star g) = InfinitesimalGaugeAlgebra.adjointAction g A := rfl
  rw [this]
  abel

theorem momentMap_zero_left (P : QuaternionicRepresentation r s V) (w : V) : P.infinitesimalActionDual 0 w = 0 := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual]

theorem scaledMomentMap_zero_left (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (w : V) : P.scaledMomentMap c 0 w = 0 := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_comm (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (c : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap c v w = P.scaledMomentMap c w v := by
  ext a : 1; simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, hP.polarizedMomentMap_comm]

theorem antisymmetrize_bracket_swap (p q : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    antisymmetrize _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (q i) (p j)) =
      antisymmetrize _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (p i) (q j)) := by
  ext i j
  simp only [antisymmetrize_apply]
  simp [InfinitesimalGaugeAlgebra.bracket_anticomm (q i) (p j), InfinitesimalGaugeAlgebra.bracket_anticomm (q j) (p i)]
  abel

theorem antisymmetrize_bracket_self (p : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    antisymmetrize _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (p i) (p j)) =
      (2 : ℝ) • (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (p i) (p j)) := by
  ext i j
  simp only [antisymmetrize_apply]
  simp [InfinitesimalGaugeAlgebra.bracket_anticomm (p j) (p i), two_smul]

end ConfigurationCorrespondence
end MonopoleEquations
