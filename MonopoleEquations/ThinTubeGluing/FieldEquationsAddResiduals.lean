import MonopoleEquations.ThinTubeGluing.GaugeTransformLinearizedEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem differentiableAt_potentialPart {c : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : DifferentiableAt ℝ c x) : DifferentiableAt ℝ (potentialPart c) x :=
  (orthogonalSumFst (CotangentTensor RankTwoGaugeAlgebra) MatterSpace).differentiableAt.comp x h

theorem differentiableAt_spinorPart {c : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : DifferentiableAt ℝ c x) : DifferentiableAt ℝ (spinorPart c) x :=
  (orthogonalSumSnd (CotangentTensor RankTwoGaugeAlgebra) MatterSpace).differentiableAt.comp x h

theorem potentialPart_add (w u : RealFourSpace → FieldSpace) : potentialPart (w + u) = potentialPart w + potentialPart u := funext fun y => by simp [potentialPart]
theorem spinorPart_add (w u : RealFourSpace → FieldSpace) : spinorPart (w + u) = spinorPart w + spinorPart u := funext fun y => by simp [spinorPart]

theorem toLp_smul_add (s : ℝ) (X Y : SelfDualTensor RankTwoGaugeAlgebra) : (WithLp.toLp 2 fun a => s • (X a + Y a) : SelfDualTensor RankTwoGaugeAlgebra) = s • (X + Y) :=
  piLp_ext fun a => by simp

theorem toLp_smul (s : ℝ) (X : SelfDualTensor RankTwoGaugeAlgebra) : (WithLp.toLp 2 fun a => s • X a : SelfDualTensor RankTwoGaugeAlgebra) = s • X :=
  piLp_ext fun a => by simp

theorem fieldEquations_add (hEx : DeformationExpansion) (e : Frame) (w u : RealFourSpace → FieldSpace) (x : RealFourSpace) (hdw : DifferentiableAt ℝ w x)
    (hdu : DifferentiableAt ℝ u x) :
    (periodicFieldEquations e (w + u) x).fst = (periodicFieldEquations e w x).fst + ((codiffSelfDualOperator e (adjointConnection (potentialPart w)) (potentialPart u) x).snd -
      (2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (w x).snd (u x).snd) + (curvatureQuadraticTerm (u x).fst - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (u x).snd (u x).snd) ∧
    (periodicFieldEquations e (w + u) x).snd = (periodicFieldEquations e w x).snd + (bifundamentalDoubletFirstRep.chiralOperator e (potentialPart w) (spinorPart u) x + gammaMulPotential (u x).fst (w x).snd) +
      gammaMulPotential (u x).fst (u x).snd := by
  obtain ⟨hF, hD⟩ := hEx.equations_add_eq_linear_add_quadratic firstRepCouplings (e := e) (A := potentialPart w) (a := potentialPart u) (Φ := spinorPart w) (φ := spinorPart u) (x := x) bifundamentalDoubletFirstRep_isQuaternionicUnitary
    (differentiableAt_potentialPart hdw) (differentiableAt_potentialPart hdu) (differentiableAt_spinorPart hdw) (differentiableAt_spinorPart hdu)
  have hu : (fun y => (WithLp.toLp 2 (potentialPart u y, spinorPart u y) : FieldSpace)) = u := rfl
  rw [hu, deformationOperator_fst_snd] at hF
  rw [hu, deformationOperator_snd] at hD
  constructor
  · show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (potentialPart (w + u)) (spinorPart (w + u)) x = _
    rw [potentialPart_add, spinorPart_add, hF]; rfl
  · show bifundamentalDoubletFirstRep.chiralOperator e (potentialPart (w + u)) (spinorPart (w + u)) x = _
    rw [potentialPart_add, spinorPart_add, hD]; rfl

theorem residuals_le_of_fieldEquations_add (hSB : SeedAndUnitaryGaugeReduction) (hEx : DeformationExpansion) {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθδ : θ < δ₀)
    (ht : ∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖) (hq : ∀ a : CotangentTensor RankTwoGaugeAlgebra, ‖curvatureQuadraticTerm a‖ ≤ C * ‖a‖ * ‖a‖)
    (hg : ∀ a φ, ‖gammaMulPotential a φ‖ ≤ C * ‖a‖ * ‖φ‖) (hd : ∀ a' a, ‖connectionShiftError a' a‖ ≤ C * ‖a'‖ * ‖a‖)
    {e : Frame} {B : Set RealFourSpace} (heB : e.IsSmoothOn B) {f lam : RealFourSpace → ℝ} (hfB : ContDiffOn ℝ ∞ f B)
    {N' : RealFourSpace → MatterSpace → EquationSpace} {w u : RealFourSpace → FieldSpace} {x : RealFourSpace} (hdw : DifferentiableAt ℝ w x)
    (hdu : DifferentiableAt ℝ u x) (hl : 1 ≤ lam x) (hN'd : Differentiable ℝ (N' x))
    (hNb : ∀ y, ‖fderiv ℝ (N' x) y‖ ≤ θ) (has : ‖(w x).fst - seedPotential e f x‖ ≤ θ)
    (hφs : ‖(w x).snd - firstRepBasePointAtOne‖ ≤ θ) (hss : (w x).snd - firstRepBasePointAtOne ∈ normalSlice) (hsu : (u x).snd ∈ normalSlice)
    (hEw : periodicFieldEquations e w x = (equationRhs n e f (fun _ => 1) lam + N') x (w x).snd)
    (hEwu : periodicFieldEquations e (w + u) x = (equationRhs n e f (fun _ => 1) lam + N') x ((w x).snd + (u x).snd))
    (hsm : ‖(w x).snd + (u x).snd - firstRepBasePointAtOne‖ ≤ θ) :
    ‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f (spinorPart u) x) + gammaMulPotential (u x).fst firstRepBasePointAtOne‖ * ‖(u x).fst‖ ≤
      θ * (7 * C + 1) * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2) ∧
    ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) (potentialPart u) x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd‖ *
      ‖(u x).snd‖ ≤ θ * (7 * C + 1) * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2) := by
  obtain ⟨eF, eD⟩ := fieldEquations_add hEx e w u x hdw hdu
  rw [hEw, hEwu] at eF eD
  have hF := eq_sub_of_add_eq' (eq_sub_of_add_eq eF.symm)
  have hD := eq_sub_of_add_eq' (eq_sub_of_add_eq eD.symm)
  obtain ⟨r2e, r1e⟩ := seed_residuals_eq_of_nearby_expansion hSB e B f lam heB hfB w u x _ _ hF hD
  rw [r2e, r1e]
  have hΦ : (w x).snd = firstRepBasePointAtOne + ((w x).snd - firstRepBasePointAtOne) := (add_sub_cancel _ _).symm
  set φs := (w x).snd - firstRepBasePointAtOne with hφsdef
  set Φ := (w x).snd
  set φ := (u x).snd
  set a := (u x).fst
  have hl1 : ‖φs + (1 : ℝ) • φ‖ < δ₀ := by
    have : φs + (1 : ℝ) • φ = Φ + φ - firstRepBasePointAtOne := by rw [one_smul, hφsdef]; abel
    rw [this]; exact hsm.trans_lt hθδ
  have hline := equationRhs_basePoint_add_smul hT e f lam x hss hsu 1 (hφs.trans_lt hθδ) hl1
  rw [← hΦ, one_smul, one_smul, one_pow, one_smul] at hline
  have hφ2 : ‖φ‖ ≤ 2 * θ := by
    have : φ = (Φ + φ - firstRepBasePointAtOne) - φs := by rw [hφsdef]; abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have hΔ : ‖N' x (Φ + φ) - N' x Φ‖ ≤ θ * ‖φ‖ := by
    have := norm_sub_le_of_norm_fderiv_le hN'd hNb Φ (Φ + φ); rwa [add_sub_cancel_left] at this
  simp only [Pi.add_apply, WithLp.add_fst, WithLp.add_snd, hline]
  obtain ⟨b1, b2⟩ := residual_bounds_of_difference hC hθ hl ht hq hg hd ((w x).fst - seedPotential e f x) a φs φ
    (N' x (Φ + φ) - N' x Φ).fst (N' x (Φ + φ) - N' x Φ).snd has hφs hφ2
    ((norm_withLp_fst_le _).trans hΔ) ((norm_withLp_snd_le _).trans hΔ)
  constructor
  · refine (le_of_eq ?_).trans b1
    congr 2
    simp only [withLp_toLp_prod_snd, WithLp.sub_snd]
    abel
  · refine (le_of_eq ?_).trans b2
    congr 2
    simp only [withLp_toLp_prod_fst, WithLp.sub_fst, toLp_smul_add, toLp_smul]
    rw [hΦ, scaledMomentMap_comm φ (firstRepBasePointAtOne + φs), scaledMomentMap_add_left]
    module

end CurrentPairingInequality
end MonopoleEquations
