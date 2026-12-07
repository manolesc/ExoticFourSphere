import MonopoleEquations.APrioriEstimates.SeedPotentialSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace SeedPotentialFieldStrength

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem antisymmetrize_covariantDeriv_cotangentTensor_zero {u : RealFourSpace → RealFourSpace} (hu : DifferentiableAt ℝ u x) (i j : Fin 4) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) u x) i j = e.directionalDeriv i (fun y => u y j) x - e.directionalDeriv j (fun y => u y i) x -
      ∑ k, e.structureCoeff i j k x * u x k := by
  have hs : ∑ k, e.structureCoeff i j k x * u x k =
      ∑ k, e.connectionCoeff i j k x * u x k - ∑ k, e.connectionCoeff j i k x * u x k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Frame.connectionCoeff_sub_swap]; ring
  rw [hs, ← Frame.directionalDeriv_piLp_apply hu, ← Frame.directionalDeriv_piLp_apply hu]
  simp [antisymmetrize, cotangentTensorEntry, covariantDeriv, covariantDerivAlong, Connection.cotangentTensor]
  ring

theorem fieldStrength_seedPotential (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (i j : Fin 4) :
    fieldStrength e (seedPotential e f) x i j =
      antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + quarterComplexGradient e f y) x) i j • diagonalImagUnit := by
  have hl := contDiffOn_connectionFormICoeff_add_quarterComplexGradient he hf
  have hdl : DifferentiableAt ℝ (fun y => e.connectionFormICoeff y + quarterComplexGradient e f y) x := he.differentiableAt hl hx
  have hd : ∀ k, DifferentiableAt ℝ (fun y => e.connectionFormICoeff y k + quarterComplexGradient e f y k) x := fun k =>
    he.differentiableAt ((contDiffOn_apply_of_contDiffOn_piLp (contDiffOn_connectionFormICoeff he) k).add (contDiffOn_apply_of_contDiffOn_piLp (contDiffOn_quarterComplexGradient he hf) k)) hx
  have hdA : ∀ a b, e.directionalDeriv a (fun y => seedPotential e f y b) x =
      e.directionalDeriv a (fun y => e.connectionFormICoeff y b + quarterComplexGradient e f y b) x • diagonalImagUnit := by
    intro a b
    show e.directionalDeriv a (fun y => (e.connectionFormICoeff y b + quarterComplexGradient e f y b) • diagonalImagUnit) x = _
    rw [Frame.directionalDeriv_smul (hd b) (differentiableAt_const _)]
    simp
  rw [antisymmetrize_covariantDeriv_cotangentTensor_zero hdl]
  simp only [fieldStrength, PiLp.toLp_apply, hdA]
  simp only [seedPotential, PiLp.toLp_apply, map_smul, ContinuousLinearMap.smul_apply, InfinitesimalGaugeAlgebra.bracket_self,
    smul_zero, add_zero, sub_smul, Finset.sum_smul, smul_smul, PiLp.add_apply]

theorem selfDualParts_eq_smul_of_eq_smul (F : CotangentTensor (CotangentTensor ℝ)) (G : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra)) (ξ : RankTwoGaugeAlgebra) (h : ∀ i j, G i j = F i j • ξ)
    (b : Fin 3) : selfDualComponents RankTwoGaugeAlgebra G b = selfDualComponents ℝ F b • ξ ∧ antiSelfDualComponents RankTwoGaugeAlgebra G b = antiSelfDualComponents ℝ F b • ξ := by
  fin_cases b <;> simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, h, add_smul, sub_smul]

theorem selfDualFieldStrength_antiSelfDualFieldStrength_seedPotential (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (b : Fin 3) :
    selfDualFieldStrength e (seedPotential e f) x b = quarterTwistSelfDualCurvature e f x b • diagonalImagUnit ∧
      antiSelfDualFieldStrength e (seedPotential e f) x b = e.twistAntiSelfDualCurvature (quarterComplexGradient e f) x b • diagonalImagUnit :=
  selfDualParts_eq_smul_of_eq_smul _ _ diagonalImagUnit (fieldStrength_seedPotential he hf hx) b

theorem seedCovariantDeriv_const_eq_zero {η : RepresentationSpace →L[ℝ] (Fin 4 → InfinitesimalGaugeAlgebra 2 2)} {A : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2} {m : ℝ}
    (hS : SeedCoordinates η A m) (x : RealFourSpace) : seedCovariantDeriv e f (fun _ => firstRepBasePointAtOne) x = 0 := by
  have hk := hS.reducedConnection_seed_eq_zero
  refine PiLp.ext fun i => ?_
  simp only [seedCovariantDeriv, covariantDeriv, covariantDerivAlong, QuaternionicRepresentation.twistedConnection, seedPotential, PiLp.toLp_apply, Frame.directionalDeriv_const,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_smul, zero_add]
  rw [← smul_add, hk, smul_zero]
  rfl

theorem scaledMomentMap_basePoint_eq (hS : FirstRepBasePointMomentProperties) (b : Fin 3) : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b = unitSelfDualI b • diagonalImagUnit := by
  have h := (hS 1 (Or.inl rfl)).2.1 1 3 b
  show InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap (firstRepBasePoint 1) b) = _
  rw [firstRepCouplings, h]
  fin_cases b <;> simp [unitSelfDualI, diagonalImagUnit]

theorem norm_quarterComplexGradient (x : RealFourSpace) : ‖quarterComplexGradient e f x‖ = ‖covariantDeriv e (0 : Connection ℝ) f x‖ / 4 := by
  simp [quarterComplexGradient, Frame.scaledComplexGradient, norm_smul, norm_complexStructure]
  ring

theorem add_mem_normalSlice {u v : RepresentationSpace} (hu : u ∈ normalSlice) (hv : v ∈ normalSlice) : u + v ∈ normalSlice := fun ξ => by
  rw [inner_add_right, hu ξ, hv ξ, add_zero]

theorem smul_mem_normalSlice (c : ℝ) {u : RepresentationSpace} (hu : u ∈ normalSlice) : c • u ∈ normalSlice := fun ξ => by
  rw [inner_smul_right, hu ξ, mul_zero]

theorem directionalDeriv_mem_normalSlice {φ : RealFourSpace → RepresentationSpace} (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hs : ∀ y ∈ U, φ y ∈ normalSlice) (hx : x ∈ U) (i : Fin 4) : e.directionalDeriv i φ x ∈ normalSlice := by
  intro ξ
  have h1 : e.directionalDeriv i (fun y => ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, φ y⟫) x = ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, e.directionalDeriv i φ x⟫ := by
    rw [Frame.directionalDeriv_inner (differentiableAt_const _) (he.differentiableAt hφ hx)]
    simp
  have h2 : e.directionalDeriv i (fun y => ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, φ y⟫) x = e.directionalDeriv i (fun _ => (0 : ℝ)) x :=
    Frame.directionalDeriv_congr (Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => hs y hy ξ) i
  rw [← h1, h2, Frame.directionalDeriv_const]

end SeedPotentialFieldStrength
end MonopoleEquations
