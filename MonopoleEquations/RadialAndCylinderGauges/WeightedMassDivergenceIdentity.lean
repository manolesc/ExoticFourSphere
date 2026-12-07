import MonopoleEquations.RadialAndCylinderGauges.LinearizedSymbolIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

theorem weightedInner_massPart_sub_divergence_eq {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A a : GaugePotential 2 2} {Φ φ : RealFourSpace → MatterSpace}
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (ha : DifferentiableAt ℝ a x)
    (hΦ : DifferentiableAt ℝ Φ x) (hφ : DifferentiableAt ℝ φ x) (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, t f ≠ 0)
    (w : FieldSpace) (hwa : w.fst = a x) (hwφ : w.snd = φ x) :
    2 * deformationWeightedInner t (WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) a x, bifundamentalDoubletFirstRep.chiralOperator e A φ x)) (deformationMassPart t (Φ x) w) -
      4 * divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i =>
        ⟪bifundamentalDoubletFirstRep.symbol i (φ y), ∑ k, bifundamentalDoubletFirstRep.symbol k (infinitesimalRepresentation (a y k) (Φ y))⟫) x =
    -4 * ⟪w.snd, ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (w.fst i) (covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x j)))⟫ := by
  have hGC : GaugeConnectionIdentities := Fact.out
  obtain ⟨β, hβ, hβp⟩ := (hGC.isParallelBilinear_maps e U A bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2
  have hM := hGC.connections_isMetricOn bifundamentalDoubletFirstRep_isQuaternionicUnitary he hA
  have hXd : DifferentiableAt ℝ (fun y => β (a y) (Φ y)) x :=
    (β.differentiableAt.comp x ha).clm_apply hΦ
  have hG := (Fact.out : FirstOrderOperatorIdentities).divergence_inner_eq hM.2.1 hM.2.2 (hGC.hasParallelAnticommutingSymbol e U A bifundamentalDoubletFirstRep_isQuaternionicUnitary) x hx hφ hXd
  have hL := fun j => (Fact.out : BilinearProductRule).covariantDerivAlong_bilinear (e := e) hβp x hx ha hΦ j
  set B : CotangentTensor (CotangentTensor GaugeAlgebra) := WithLp.toLp 2 fun j => covariantDerivAlong e ((adjointConnection A).cotangentTensor e) j a x with hBdef
  set n : CotangentTensor MatterSpace := covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x with hn
  have hdir : covariantFirstOrderOperator e (bifundamentalDoubletFirstRep.negativeSpinorConnection e A) bifundamentalDoubletFirstRep.adjointSymbol (fun y => β (a y) (Φ y)) x =
      ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (B j i) (Φ x))) +
        ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a x i) (n j))) := by
    simp only [covariantFirstOrderOperator]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL j, map_add, hβ, hβ]; rfl
  have hdd : codiffSelfDualOperator e (adjointConnection A) a x = ∑ j, codiffSelfDualSymbol GaugeAlgebra j (B j) := rfl
  have hk := inner_sum_adjointSymbol_symbol_gaugeAction B (Φ x) (φ x)
  have hI := deformationWeightedInner_deformationMassPart t ht (WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) a x, bifundamentalDoubletFirstRep.chiralOperator e A φ x)) (Φ x) w
  have hf1 : (WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) a x, bifundamentalDoubletFirstRep.chiralOperator e A φ x) : DeformationTarget).fst = codiffSelfDualOperator e (adjointConnection A) a x := rfl
  have hf2 : (WithLp.toLp 2 (codiffSelfDualOperator e (adjointConnection A) a x, bifundamentalDoubletFirstRep.chiralOperator e A φ x) : DeformationTarget).snd =
    covariantFirstOrderOperator e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) bifundamentalDoubletFirstRep.symbol φ x := rfl
  have hfun : (fun y => WithLp.toLp 2 fun i => ⟪bifundamentalDoubletFirstRep.symbol i (φ y), ∑ k, bifundamentalDoubletFirstRep.symbol k (infinitesimalRepresentation (a y k) (Φ y))⟫ : RealFourSpace → RealFourSpace) =
      fun y => WithLp.toLp 2 fun i => ⟪bifundamentalDoubletFirstRep.symbol i (φ y), β (a y) (Φ y)⟫ := by
    funext y; simp only [hβ]
  have h2 : ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a x i) (Φ x)) = β (a x) (Φ x) := (hβ _ _).symm
  rw [hI, hf1, hf2, hfun, hG, hdir, hwa, hwφ, h2, inner_add_right]
  rw [← hdd] at hk
  linarith

end LinearizedOperatorCoercivity
end MonopoleEquations
