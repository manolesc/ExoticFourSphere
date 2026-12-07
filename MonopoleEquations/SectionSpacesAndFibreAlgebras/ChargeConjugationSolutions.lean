import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationGaugeEquivalence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChargeConjugationSymmetry

variable {r s : ℕ}

theorem differentiableAt_of_contDiffOn_of_isOpen {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} {U : Set RealFourSpace} {x : RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

theorem fieldStrength_conjFactorDifferential (hC : ConjFactorIsAutomorphism) (b : Fin s) (e : Frame) {A : GaugePotential r s} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) (i j : Fin 4) :
    fieldStrength e (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) x i j = InfinitesimalGaugeAlgebra.conjFactorDifferential b (fieldStrength e A x i j) := by
  have hAj : ∀ j, DifferentiableAt ℝ (fun y => A y j) x := fun j => by
    have := (piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp x hA
    exact this
  simp only [fieldStrength, PiLp.toLp_apply, cotangentTensorMap_one_apply]
  rw [directionalDeriv_clm_comp e i (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (hAj j), directionalDeriv_clm_comp e j (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (hAj i), ← ((hC r s b).2.2.2.2.1 _ _).1]
  simp [map_sub, map_add, map_sum, map_smul]

theorem selfDualPart_eq_selfDualTensorMap_of_forall (L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (h : ∀ i j, F' i j = L (F i j)) : selfDualComponents _ F' = selfDualTensorMap 1 L (selfDualComponents _ F) := by
  ext a
  rw [selfDualTensorMap_one_apply]
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, h]

theorem selfDualCurvature_conjFactorDifferential (hC : ConjFactorIsAutomorphism) (b : Fin s) (e : Frame) {A : GaugePotential r s} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) :
    selfDualFieldStrength e (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (selfDualFieldStrength e A x) :=
  selfDualPart_eq_selfDualTensorMap_of_forall _ _ _ (fieldStrength_conjFactorDifferential hC b e hA)

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {b : Fin s}
  {cc : V →L[ℝ] V}

theorem quadraticMoment_chargeConj (hc : P.IsConjFactorLift b cc) (t : GaugeFactor r s → ℝ) (v : V) :
    P.scaledMomentMap t (cc v) (cc v) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (P.scaledMomentMap t v v) := by
  ext a
  rw [selfDualTensorMap_one_apply]
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
  rw [hc.polarizedMomentMap_map_map]
  simp only [InfinitesimalGaugeAlgebra.conjFactorDifferential]
  rw [couplingScale_comm]

theorem curvatureEquation_chargeConj (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) (t : GaugeFactor r s → ℝ) (e : Frame) {A : GaugePotential r s}
    {Φ : RealFourSpace → V} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) :
    P.curvatureResidual t e (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) (fun y => cc (Φ y)) x =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (P.curvatureResidual t e A Φ x) := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualCurvature_conjFactorDifferential hC b e hA, quadraticMoment_chargeConj hc, map_sub]

theorem covariantOperator_chargeConj (hc : P.IsConjFactorLift b cc) (e : Frame) {A : GaugePotential r s} {Φ : RealFourSpace → V} {x : RealFourSpace}
    (hΦ : DifferentiableAt ℝ Φ x) :
    P.chiralOperator e (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) (fun y => cc (Φ y)) x = cc (P.chiralOperator e A Φ x) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.symbol, ContinuousLinearMap.add_apply, cotangentTensorMap_one_apply,
    directionalDeriv_clm_comp e i cc hΦ, map_add, lift_quaternionMul_apply hc, lift_infinitesimalAction_apply hc]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B}

theorem isPerturbedSolution_chargeConj (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {c : GaugeFactor r s → ℝ} {N : 𝒜.LocalFamily (V → EquationFibre r s V)}
    (hN : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, N a x (cc v) = EquationFibre.chargeConj b cc (N a x v))
    {z : Configuration 𝒜 r s V} (h : M.IsPerturbedSolution c 0 N z) : M.IsPerturbedSolution c 0 N (z.chargeConj b cc) := by
  refine ⟨isSmoothConfiguration_chargeConj hC hc htr h.1, fun a x hx => ?_⟩
  have hA : DifferentiableAt ℝ (z.potential a) x := differentiableAt_of_contDiffOn_of_isOpen (h.1.isConnection.smooth a) (isOpen_chartTarget 𝒜 a) hx
  have hΦ : DifferentiableAt ℝ (z.matterField a) x := differentiableAt_of_contDiffOn_of_isOpen (h.1.isSmoothSection.1 a) (isOpen_chartTarget 𝒜 a) hx
  have e1 := h.2 a x hx
  show (WithLp.toLp 2 (P.curvatureResidual c (M.frame a) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (z.potential a y)) (fun y => cc (z.matterField a y)) x -
      (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x,
    P.chiralOperator (M.frame a) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (z.potential a y)) (fun y => cc (z.matterField a y)) x) : EquationFibre r s V) =
      N a x (cc (z.matterField a x))
  rw [hN a x hx, ← e1, curvatureEquation_chargeConj hC hc c (M.frame a) hA, covariantOperator_chargeConj hc (M.frame a) hΦ]
  simp [EquationFibre.chargeConj]
end
end ChargeConjugationSymmetry
end MonopoleEquations
