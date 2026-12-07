import MonopoleEquations.ConnectionsAndCurvature.DeformationOperatorDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.DeformationComplexExpansion
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scaledMomentMap_add_add (P : QuaternionicRepresentation r s V) (h : P.IsQuaternionicUnitary) (t : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap t (v + w) (v + w) = P.scaledMomentMap t v v + (2 : ℝ) • P.scaledMomentMap t v w + P.scaledMomentMap t w w := by
  refine PiLp.ext fun a => ?_
  simp only [QuaternionicRepresentation.scaledMomentMap, map_add, ContinuousLinearMap.add_apply, PiLp.add_apply, PiLp.smul_apply,
    h.polarizedMomentMap_comm a w v]
  rw [two_smul]; abel

theorem curvatureResidual_add (P : QuaternionicRepresentation r s V) (h : P.IsQuaternionicUnitary) (hB : FieldStrengthIdentities) (hD : CodiffSelfDualIdentities) (t : GaugeFactor r s → ℝ)
    {e : Frame} {A a : GaugePotential r s} {Φ φ : RealFourSpace → V} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) (ha : DifferentiableAt ℝ a x) :
    P.curvatureResidual t e (A + a) (Φ + φ) x = P.curvatureResidual t e A Φ x +
      (P.deformationOperator t e A Φ (fun y => WithLp.toLp 2 (a y, φ y)) x).fst.snd +
      (selfDualComponents _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)) -
        P.scaledMomentMap t (φ x) (φ x)) := by
  have hF : fieldStrength e (A + a) x = fieldStrength e A x + antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x) +
      WithLp.toLp 2 (fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)) := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    rw [hB.fieldStrength_add hA ha i j]; rfl
  have hd : (P.deformationOperator t e A Φ (fun y => WithLp.toLp 2 (a y, φ y)) x).fst.snd =
      selfDualComponents _ (antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) a x)) - (2 : ℝ) • P.scaledMomentMap t (Φ x) (φ x) := by
    have := (hD.firstOrderOperator_eq_divergence_antisymmetrize e (adjointConnection A) a x).2.1
    simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [show (fun y => a y) = a from rfl, this, sub_eq_add_neg, neg_smul]
  unfold QuaternionicRepresentation.curvatureResidual selfDualFieldStrength
  rw [hF, hd, Pi.add_apply, scaledMomentMap_add_add P h]
  simp only [map_add]
  abel

theorem chiralOperator_add (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ)
    {e : Frame} {A a : GaugePotential r s} {Φ φ : RealFourSpace → V} {x : RealFourSpace}
    (hΦ : DifferentiableAt ℝ Φ x) (hφ : DifferentiableAt ℝ φ x) :
    P.chiralOperator e (A + a) (Φ + φ) x = P.chiralOperator e A Φ x +
      (P.deformationOperator t e A Φ (fun y => WithLp.toLp 2 (a y, φ y)) x).snd + ∑ i, P.symbol i (P.infinitesimalAction (a x i) (φ x)) := by
  have hd : ∀ i, e.directionalDeriv i (Φ + φ) x = e.directionalDeriv i Φ x + e.directionalDeriv i φ x := fun i => Frame.directionalDeriv_add hΦ hφ i
  have e1 : (WithLp.toLp 2 (a x, φ x) : OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).fst = a x := rfl
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, e1, WithLp.add_snd, WithLp.toLp_snd, QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong,
    QuaternionicRepresentation.positiveSpinorConnection, hd, Pi.add_apply, PiLp.add_apply, map_add, ContinuousLinearMap.add_apply,
    Finset.sum_add_distrib]
  rw [show (fun y => φ y) = φ from rfl]
  abel

end MonopoleEquations.DeformationComplexExpansion
