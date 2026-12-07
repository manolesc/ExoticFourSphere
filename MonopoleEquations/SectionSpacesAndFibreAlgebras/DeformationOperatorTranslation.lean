import MonopoleEquations.SectionSpacesAndFibreAlgebras.AdjointConnectionMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem deformationOperator_fst_fst (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V)
    (v : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) : (P.deformationOperator c e A Φ v x).fst.fst =
      (codiffSelfDualOperator e (adjointConnection A) (fun y => (v y).fst) x).fst + -P.infinitesimalActionDual (Φ x) (v x).snd := rfl
theorem deformationOperator_fst_snd (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V)
    (v : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) : (P.deformationOperator c e A Φ v x).fst.snd =
      (codiffSelfDualOperator e (adjointConnection A) (fun y => (v y).fst) x).snd + -(2 : ℝ) • P.scaledMomentMap c (Φ x) (v x).snd := rfl
theorem deformationOperator_snd (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V)
    (v : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) : (P.deformationOperator c e A Φ v x).snd =
      P.chiralOperator e A (fun y => (v y).snd) x + ∑ i, P.symbol i (P.infinitesimalAction ((v x).fst i) (Φ x)) := rfl

theorem add_add_neg_two_smul_eq_half_smul {M : Type} [AddCommGroup M] [Module ℝ M] (X N T : M) :
    X + N + -(2 : ℝ) • T = X + -(2 : ℝ) • (0 : M) + ((1 / 2 : ℝ) • N - T + ((1 / 2 : ℝ) • N - T)) := by
  module

theorem deformationOperator_translate (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (hDD : CodiffSelfDualIdentities) (c : GaugeFactor r s → ℝ) (e : Frame)
    (A : GaugePotential r s) (u v : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) :
    P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x =
      WithLp.toLp 2 (WithLp.toLp 2 ((P.deformationOperator c e A 0 v x).fst.fst + P.gaugeFixingQuadraticPart (u x) (v x),
        (P.deformationOperator c e A 0 v x).fst.snd + ((P.equationQuadraticPart c (u x) (v x)).fst + (P.equationQuadraticPart c (v x) (u x)).fst)),
        (P.deformationOperator c e A 0 v x).snd + ((P.equationQuadraticPart c (u x) (v x)).snd + (P.equationQuadraticPart c (v x) (u x)).snd)) := by
  have h1 := hDD.firstOrderOperator_eq_divergence_antisymmetrize e (adjointConnection (fun y => A y + (u y).fst)) (fun y => (v y).fst) x
  have h2 := hDD.firstOrderOperator_eq_divergence_antisymmetrize e (adjointConnection A) (fun y => (v y).fst) x
  have e1 : (P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).fst.fst =
      (P.deformationOperator c e A 0 v x).fst.fst + P.gaugeFixingQuadraticPart (u x) (v x) := by
    rw [deformationOperator_fst_fst, deformationOperator_fst_fst, h1.1, h2.1, divergence_adjointConnection_add, Pi.zero_apply, momentMap_zero_left]
    simp only [QuaternionicRepresentation.gaugeFixingQuadraticPart]
    abel
  have e2 : (P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).fst.snd =
      (P.deformationOperator c e A 0 v x).fst.snd + ((P.equationQuadraticPart c (u x) (v x)).fst + (P.equationQuadraticPart c (v x) (u x)).fst) := by
    rw [deformationOperator_fst_snd, deformationOperator_fst_snd, h1.2.1, h2.2.1, covariantDeriv_adjointConnection_add, map_add (antisymmetrize _), map_add (selfDualComponents _), Pi.zero_apply,
      scaledMomentMap_zero_left]
    simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.toLp_fst]
    rw [antisymmetrize_bracket_swap, scaledMomentMap_comm P hP c ((v x).snd) ((u x).snd)]
    exact add_add_neg_two_smul_eq_half_smul _ _ _
  have e3 : (P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).snd =
      (P.deformationOperator c e A 0 v x).snd + ((P.equationQuadraticPart c (u x) (v x)).snd + (P.equationQuadraticPart c (v x) (u x)).snd) := by
    rw [deformationOperator_snd, deformationOperator_snd, firstOrderOperator_add_potential, Pi.zero_apply]
    simp only [QuaternionicRepresentation.equationQuadraticPart, WithLp.toLp_snd, map_zero, Finset.sum_const_zero]
    abel
  calc _ = WithLp.toLp 2 (WithLp.toLp 2
        ((P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).fst.fst,
         (P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).fst.snd),
        (P.deformationOperator c e (fun y => A y + (u y).fst) (fun y => (u y).snd) v x).snd) := rfl
    _ = _ := by rw [e1, e2, e3]

theorem chiralOperator_zero (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : P.chiralOperator e A 0 x = 0 := by
  have : ∀ i, covariantDerivAlong e (P.positiveSpinorConnection e A) i (0 : RealFourSpace → V) x = 0 := fun i => by
    simp [covariantDerivAlong, Frame.directionalDeriv]
  simp [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, this]

theorem curvatureResidual_chiralOperator_translate (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (hE : DeformationExpansion) (c : GaugeFactor r s → ℝ) (e : Frame)
    (A : GaugePotential r s) (u : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x) :
    P.curvatureResidual c e (fun y => A y + (u y).fst) (fun y => (u y).snd) x =
      selfDualFieldStrength e A x + (P.deformationOperator c e A 0 u x).fst.snd + (P.equationQuadraticPart c (u x) (u x)).fst ∧
    P.chiralOperator e (fun y => A y + (u y).fst) (fun y => (u y).snd) x =
      (P.deformationOperator c e A 0 u x).snd + (P.equationQuadraticPart c (u x) (u x)).snd := by
  have ha : DifferentiableAt ℝ (fun y => (u y).fst) x := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x hu
  have hφ : DifferentiableAt ℝ (fun y => (u y).snd) x := (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x hu
  obtain ⟨q1, q2⟩ := hE.equations_add_eq_linear_add_quadratic c (e := e) (A := A) (a := fun y => (u y).fst) (Φ := 0)
    (φ := fun y => (u y).snd) (x := x) hP hA ha (differentiableAt_const (0 : V)) hφ
  rw [zero_add] at q1 q2
  have hu' : (fun y => WithLp.toLp 2 ((u y).fst, (u y).snd)) = u := rfl
  rw [hu'] at q1 q2
  have hAa : (fun y => A y + (u y).fst) = A + fun y => (u y).fst := rfl
  refine ⟨?_, ?_⟩
  · rw [hAa, q1]
    simp only [QuaternionicRepresentation.curvatureResidual, Pi.zero_apply, scaledMomentMap_zero_left, sub_zero, QuaternionicRepresentation.equationQuadraticPart, WithLp.toLp_fst, antisymmetrize_bracket_self,
      map_smul, smul_smul]
    norm_num
  · rw [hAa, q2, chiralOperator_zero, zero_add]
    simp [QuaternionicRepresentation.equationQuadraticPart]

theorem infinitesimalGaugeAction_translate (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → ConfigurationFibre r s V)
    (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) (x : RealFourSpace) :
    P.infinitesimalGaugeAction e (fun y => A y + (u y).fst) (fun y => (u y).snd) ξ x =
      WithLp.toLp 2 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.bracket (ξ x)) (u x).fst -
        WithLp.toLp 2 (fun i => e.directionalDeriv i ξ x + InfinitesimalGaugeAlgebra.bracket (A x i) (ξ x)), P.infinitesimalAction (ξ x) (u x).snd) := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction]
  congr 1
  refine Prod.ext ?_ rfl
  ext i
  simp [covariantDeriv_apply, covariantDerivAlong, adjointConnection, InfinitesimalGaugeAlgebra.bracket_anticomm (ξ x)]
  abel

end ConfigurationCorrespondence
end MonopoleEquations
