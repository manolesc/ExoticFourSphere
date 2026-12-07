import MonopoleEquations.ThinTubeGluing.FieldEquationsAddResiduals
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem residuals_le_of_linearizedEquations (hSB : SeedAndUnitaryGaugeReduction) {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hθδ : θ < δ₀)
    (ht : ∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖) (hq : ∀ a : CotangentTensor RankTwoGaugeAlgebra, ‖curvatureQuadraticTerm a‖ ≤ C * ‖a‖ * ‖a‖)
    (hg : ∀ a φ, ‖gammaMulPotential a φ‖ ≤ C * ‖a‖ * ‖φ‖) (hd : ∀ a' a, ‖connectionShiftError a' a‖ ≤ C * ‖a'‖ * ‖a‖)
    {e : Frame} {B : Set RealFourSpace} (heB : e.IsSmoothOn B) {f lam : RealFourSpace → ℝ} (hfB : ContDiffOn ℝ ∞ f B)
    {N' : RealFourSpace → MatterSpace → EquationSpace} {w u : RealFourSpace → FieldSpace} {x : RealFourSpace} (hl : 1 ≤ lam x) (hN'd : Differentiable ℝ (N' x))
    (hNb : ∀ y, ‖fderiv ℝ (N' x) y‖ ≤ θ) (has : ‖(w x).fst - seedPotential e f x‖ ≤ θ)
    (hφs : ‖(w x).snd - firstRepBasePointAtOne‖ ≤ θ) (hss : (w x).snd - firstRepBasePointAtOne ∈ normalSlice) (hsu : (u x).snd ∈ normalSlice)
    (hlin : periodicLinearizedEquations e 0 w u x = fderiv ℝ ((equationRhs n e f (fun _ => 1) lam + N') x) (w x).snd (u x).snd) :
    ‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f (spinorPart u) x) + gammaMulPotential (u x).fst firstRepBasePointAtOne‖ * ‖(u x).fst‖ ≤
      θ * (7 * C + 1) * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2) ∧
    ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) (potentialPart u) x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd‖ *
      ‖(u x).snd‖ ≤ θ * (7 * C + 1) * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2) := by
  have hΦ : (w x).snd = firstRepBasePointAtOne + ((w x).snd - firstRepBasePointAtOne) := (add_sub_cancel _ _).symm
  have hder := fderiv_equationRhs_apply_of_mem_normalSlice hT e f lam x hss (hφs.trans_lt hθδ) hsu
  rw [← hΦ] at hder
  have hsplit : fderiv ℝ ((equationRhs n e f (fun _ => 1) lam + N') x) (w x).snd (u x).snd =
      fderiv ℝ (equationRhs n e f (fun _ => 1) lam x) (w x).snd (u x).snd + fderiv ℝ (N' x) (w x).snd (u x).snd :=
    fderiv_add_apply ((contDiff_equationRhs hT e f (fun _ => 1) lam x).differentiable (by simp) _) (hN'd _) _
  rw [hsplit, hder, linearizedEquations_zero] at hlin
  have hF := congrArg WithLp.fst hlin
  have hD := congrArg WithLp.snd hlin
  simp only [withLp_toLp_prod_fst, withLp_toLp_prod_snd, WithLp.add_fst, WithLp.add_snd] at hF hD
  rw [deformationOperator_fst_snd] at hF
  rw [deformationOperator_snd] at hD
  obtain ⟨r2e, r1e⟩ := seed_residuals_eq_of_nearby_expansion hSB e B f lam heB hfB w u x _ _ hF hD
  rw [r2e, r1e]
  set φs := (w x).snd - firstRepBasePointAtOne with hφsdef
  set Φ := (w x).snd
  set φ := (u x).snd
  set a := (u x).fst
  have hΔ : ‖fderiv ℝ (N' x) Φ φ‖ ≤ θ * ‖φ‖ := norm_apply_le_of_opNorm_le _ (hNb Φ) φ
  obtain ⟨b1, b2⟩ := residual_bounds_of_linearization hC hθ hl ht hq hg hd ((w x).fst - seedPotential e f x) a φs φ
    (fderiv ℝ (N' x) Φ φ).fst (fderiv ℝ (N' x) Φ φ).snd has hφs ((norm_withLp_fst_le _).trans hΔ) ((norm_withLp_snd_le _).trans hΔ)
  constructor
  · refine (le_of_eq ?_).trans b1
    congr 2
    abel
  · refine (le_of_eq ?_).trans b2
    congr 2
    simp only [toLp_smul_add]
    rw [hΦ, scaledMomentMap_comm φ (firstRepBasePointAtOne + φs), scaledMomentMap_add_left]
    module

end CurrentPairingInequality
end MonopoleEquations
