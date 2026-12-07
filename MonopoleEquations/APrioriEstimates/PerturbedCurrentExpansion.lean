import MonopoleEquations.APrioriEstimates.SelfDualCurrentBilinear
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedCurrentDivergence

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace}

theorem divergence_add {w w' : RealFourSpace → RealFourSpace} (hw : DifferentiableAt ℝ w x) (hw' : DifferentiableAt ℝ w' x) :
    divergence e (0 : Connection ℝ) (fun y => w y + w' y) x = divergence e 0 w x + divergence e 0 w' x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, Frame.directionalDeriv_add hw hw', map_add, PiLp.add_apply]
  abel

theorem divergence_sub {w w' : RealFourSpace → RealFourSpace} (hw : DifferentiableAt ℝ w x) (hw' : DifferentiableAt ℝ w' x) :
    divergence e (0 : Connection ℝ) (fun y => w y - w' y) x = divergence e 0 w x - divergence e 0 w' x := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, Frame.directionalDeriv_sub hw hw', map_sub, WithLp.ofLp_sub,
    WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply]
  abel

theorem divergence_smul (c : ℝ) (w : RealFourSpace → RealFourSpace) :
    divergence e (0 : Connection ℝ) (fun y => c • w y) x = c * divergence e 0 w x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, Frame.directionalDeriv_const_smul, map_smul, ← smul_add, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]

theorem divergence_mixedSignCombination {J : ℝ → ℝ → RealFourSpace → RealFourSpace} (hJ : ∀ s t, DifferentiableAt ℝ (J s t) x) :
    divergence e (0 : Connection ℝ) (fun y => mixedSignCombination fun s t => J s t y) x = mixedSignCombination fun s t => divergence e 0 (J s t) x := by
  simp only [mixedSignCombination]
  have h1 := divergence_add (e := e) (w := fun y => J 1 1 y - J 1 (-1) y - J (-1) 1 y) (w' := J (-1) (-1))
    (((hJ 1 1).sub (hJ 1 (-1))).sub (hJ (-1) 1)) (hJ (-1) (-1))
  have h2 := divergence_sub (e := e) (w := fun y => J 1 1 y - J 1 (-1) y) (w' := J (-1) 1)
    ((hJ 1 1).sub (hJ 1 (-1))) (hJ (-1) 1)
  have h3 := divergence_sub (e := e) (w := J 1 1) (w' := J 1 (-1)) (hJ 1 1) (hJ 1 (-1))
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3]

def perturbedPotential (e : Frame) (f : RealFourSpace → ℝ) (a : GaugePotential 2 2) (s : ℝ) : GaugePotential 2 2 := fun y => seedPotential e f y + s • a y

def perturbedField (φ : RealFourSpace → RepresentationSpace) (t : ℝ) : RealFourSpace → RepresentationSpace := fun y => firstRepBasePointAtOne + t • φ y

def perturbedCurrentSum (e : Frame) (f : RealFourSpace → ℝ) (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace) (s t : ℝ) : RealFourSpace → RealFourSpace := fun y =>
  selfDualCurrentSum (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y) (perturbedField φ t y)

theorem contDiffOn_selfDualCurrent {B : RealFourSpace → CotangentTensor RepresentationSpace} {v : RealFourSpace → RepresentationSpace} (hB : ContDiffOn ℝ ∞ B U)
    (hv : ContDiffOn ℝ ∞ v U) (b : Fin 3) : ContDiffOn ℝ ∞ (fun y => bifundamentalDoubletFirstRep.selfDualCurrent b (B y) (v y)) U :=
  contDiffOn_toLp fun _ => ContDiffOn.sum fun j _ => contDiffOn_const.mul
    (((bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b)).contDiff.comp_contDiffOn (contDiffOn_piLp_iff.mp hB j)).inner ℝ hv)

theorem contDiffOn_selfDualCurrentSum {B : RealFourSpace → CotangentTensor RepresentationSpace} {v : RealFourSpace → RepresentationSpace} (hB : ContDiffOn ℝ ∞ B U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun y => selfDualCurrentSum (B y) (v y)) U :=
  (contDiffOn_selfDualCurrent hB hv 0).add ((contDiffOn_selfDualCurrent hB hv 1).add (contDiffOn_selfDualCurrent hB hv 2))

theorem seedCovariantDeriv_smul (φ : RealFourSpace → RepresentationSpace) (t : ℝ) (y : RealFourSpace) :
    seedCovariantDeriv e f (fun z => t • φ z) y = t • seedCovariantDeriv e f φ y := by
  ext1 i
  simp only [seedCovariantDeriv, covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, PiLp.smul_apply, Frame.directionalDeriv_const_smul, map_smul, smul_add]

theorem covariantDeriv_perturbedField_eq (hSB : SeedAndUnitaryGaugeReduction) {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (hug : IsUnitaryGauge e U f a φ) {y : RealFourSpace}
    (hy : y ∈ U) (s t : ℝ) : covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y =
      t • seedCovariantDeriv e f φ y + s • infinitesimalActionTensor (a y) firstRepBasePointAtOne + (s * t) • infinitesimalActionTensor (a y) (φ y) := by
  have hug' : IsUnitaryGauge e U f (fun z => s • a z) (fun z => t • φ z) :=
    ⟨hug.frame_isSmoothOn, hug.contDiffOn_f, hug.contDiffOn_potential.const_smul s, hug.contDiffOn_spinor.const_smul t, fun z hz ξ => by
      rw [inner_smul_right, hug.mem_normalSlice z hz ξ, mul_zero]⟩
  obtain ⟨-, -, -, -, -, hcov, -⟩ := hSB e U f hug.frame_isSmoothOn hug.contDiffOn_f
  ext1 i
  have h1 := (hcov _ _ hug' y hy).2 i
  have h2 : covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (perturbedPotential e f a s) (quarterComplexGradient e f)) (perturbedField φ t) y i =
      twistedCovariantDeriv e f (fun y' => seedPotential e f y' + (fun z => s • a z) y') (fun y' => firstRepBasePointAtOne + (fun z => t • φ z) y') y i :=
    rfl
  rw [h2, h1, seedCovariantDeriv_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, infinitesimalActionTensor_apply, map_smul, map_add,
    ContinuousLinearMap.smul_apply]
  module

def fieldStrengthLinearPart (e : Frame) (A0 a : GaugePotential 2 2) (x : RealFourSpace) : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    e.directionalDeriv i (fun y => a y j) x - e.directionalDeriv j (fun y => a y i) x + InfinitesimalGaugeAlgebra.bracket (A0 x i) (a x j) +
      InfinitesimalGaugeAlgebra.bracket (a x i) (A0 x j) - ∑ k, e.structureCoeff i j k x • a x k

def fieldStrengthQuadraticPart (a : CotangentTensor RankTwoGaugeAlgebra) : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra) := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j)

theorem fieldStrength_add_smul {A0 a : GaugePotential 2 2} (hA0 : ∀ j, DifferentiableAt ℝ (fun y => A0 y j) x)
    (ha : ∀ j, DifferentiableAt ℝ (fun y => a y j) x) (s : ℝ) :
    fieldStrength e (fun y => A0 y + s • a y) x = fieldStrength e A0 x + s • fieldStrengthLinearPart e A0 a x + s ^ 2 • fieldStrengthQuadraticPart (a x) := by
  have hd : ∀ p q, e.directionalDeriv p (fun y => A0 y q + s • a y q) x =
      e.directionalDeriv p (fun y => A0 y q) x + s • e.directionalDeriv p (fun y => a y q) x := by
    intro p q
    have hq : DifferentiableAt ℝ (fun y => s • a y q) x := (ha q).const_smul s
    rw [Frame.directionalDeriv_add (hA0 q) hq, Frame.directionalDeriv_const_smul]
  have hc : ∀ i j, ∑ k, e.structureCoeff i j k x • (A0 x k + s • a x k) =
      ∑ k, e.structureCoeff i j k x • A0 x k + s • ∑ k, e.structureCoeff i j k x • a x k := by
    intro i j
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_add, smul_comm]
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [fieldStrength, fieldStrengthLinearPart, fieldStrengthQuadraticPart, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, hd, hc, map_add,
    map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  module

theorem selfDualFieldStrength_add_smul {A0 a : GaugePotential 2 2} (hA0 : ∀ j, DifferentiableAt ℝ (fun y => A0 y j) x)
    (ha : ∀ j, DifferentiableAt ℝ (fun y => a y j) x) (s : ℝ) :
    selfDualFieldStrength e (fun y => A0 y + s • a y) x =
      selfDualFieldStrength e A0 x + s • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthLinearPart e A0 a x) + s ^ 2 • selfDualComponents RankTwoGaugeAlgebra (fieldStrengthQuadraticPart (a x)) := by
  rw [selfDualFieldStrength, fieldStrength_add_smul hA0 ha, map_add, map_add, map_smul, map_smul, selfDualFieldStrength]

def selfDualCurrentBilinearSumOneTwo : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] RealFourSpace := selfDualCurrentBilinear 1 + selfDualCurrentBilinear 2

def selfDualCurrentBilinearSum : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] RealFourSpace := selfDualCurrentBilinear 0 + selfDualCurrentBilinearSumOneTwo

def currentDivergenceErrorBilinearSum (κ : CotangentTensor ℍ) : CotangentTensor RepresentationSpace →ₗ[ℝ] RepresentationSpace →ₗ[ℝ] ℝ := currentDivergenceErrorBilinear 0 κ + (currentDivergenceErrorBilinear 1 κ + currentDivergenceErrorBilinear 2 κ)

theorem selfDualCurrentSum_eq_selfDualCurrentBilinearSum (B : CotangentTensor RepresentationSpace) (v : RepresentationSpace) : selfDualCurrentSum B v = selfDualCurrentBilinearSum B v := rfl

theorem selfDualCurrentSum_infinitesimalActionTensor_swap (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (a : CotangentTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    selfDualCurrentSum (infinitesimalActionTensor a v) firstRepBasePointAtOne = selfDualCurrentSum (infinitesimalActionTensor a firstRepBasePointAtOne) v := by
  have h : ∀ b : Fin 3, bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a v) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.selfDualCurrent b (infinitesimalActionTensor a firstRepBasePointAtOne) v := by
    intro b
    refine PiLp.ext fun i => ?_
    simp only [QuaternionicRepresentation.selfDualCurrent, PiLp.toLp_apply, infinitesimalActionTensor_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← QuaternionicRepresentation.inner_polarizedMomentMap, ← QuaternionicRepresentation.inner_polarizedMomentMap, hV.polarizedMomentMap_comm]
  simp only [selfDualCurrentSum, h]

theorem selfDualCurrentSum_basePoint_eq_neg_symbolPairingCurrent (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (a : CotangentTensor RankTwoGaugeAlgebra) {v : RepresentationSpace} (hv : v ∈ normalSlice) :
    selfDualCurrentSum (infinitesimalActionTensor a firstRepBasePointAtOne) v = -symbolPairingCurrent a v := by
  refine PiLp.ext fun i => ?_
  have h := (hW.algebraic_identities (infinitesimalActionTensor a firstRepBasePointAtOne) v hV).2.2.2.1 i
  rw [Fin.sum_univ_three] at h
  have h0 : ⟪infinitesimalActionTensor a firstRepBasePointAtOne i, v⟫ = 0 := hv (a i)
  have hs : principalSymbol bifundamentalDoubletFirstRep.symbol (infinitesimalActionTensor a firstRepBasePointAtOne) = ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (a j) firstRepBasePointAtOne) := by simp [principalSymbol]
  simp only [selfDualCurrentSum, PiLp.add_apply, PiLp.neg_apply, symbolPairingCurrent, PiLp.toLp_apply]
  rw [h0, hs, real_inner_comm] at h
  simp only [PiLp.add_apply] at h
  linarith

end PerturbedCurrentDivergence
end MonopoleEquations
