import MonopoleEquations.ThinTubeGluing.EquationRhsNormalSlice
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem scaledMomentMap_add_left (v v' w : MatterSpace) : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (v + v') w = bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w + bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v' w :=
  piLp_ext fun a => by simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_comm (v w : MatterSpace) : bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w = bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings w v :=
  piLp_ext fun a => by simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_comm]

theorem contDiff_apply_of_contDiffOn_prod {N : RealFourSpace → MatterSpace → EquationSpace} {U : Set RealFourSpace} (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ univ))
    {x : RealFourSpace} (hx : x ∈ U) : ContDiff ℝ ∞ (N x) := by
  have h : ContDiffOn ℝ ∞ (fun w : MatterSpace => N x w) univ :=
    hN.comp ((contDiffOn_const (c := x)).prodMk contDiffOn_id) (fun w _ => by simp [hx])
  exact contDiffOn_univ.1 h

theorem norm_sub_le_of_norm_fderiv_le {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : V → Y} (hd : Differentiable ℝ F) {θ : ℝ} (hb : ∀ w, ‖fderiv ℝ F w‖ ≤ θ) (v w : V) :
    ‖F w - F v‖ ≤ θ * ‖w - v‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := F) (fun y _ => hd y)
    (fun y _ => hb y) convex_univ (mem_univ v) (mem_univ w)

theorem fderiv_apply_map_of_equivariant {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {N : V → Y} (hN : Differentiable ℝ N) (L1 : V →L[ℝ] V) (L2 : Y →L[ℝ] Y)
    (heq : ∀ v, N (L1 v) = L2 (N v)) (Ψ φ : V) :
    fderiv ℝ N (L1 Ψ) (L1 φ) = L2 (fderiv ℝ N Ψ φ) := by
  have e1 : fderiv ℝ (fun v => N (L1 v)) Ψ = (fderiv ℝ N (L1 Ψ)).comp L1 :=
    ((hN (L1 Ψ)).hasFDerivAt.comp Ψ L1.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (fun v => N (L1 v)) Ψ = L2.comp (fderiv ℝ N Ψ) :=
    ((L2.hasFDerivAt.comp Ψ (hN Ψ).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => heq v)).fderiv
  rw [e1] at e2
  exact congrArg (fun L : V →L[ℝ] Y => L φ) e2

theorem half_mul_sum_sq_le_neg_of_residual_bounds {m K D θ lam na nφ r1 r2 er dv : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hl : 1 ≤ lam)
    (hna : 0 ≤ na) (hnφ : 0 ≤ nφ) (her : er ≤ θ * lam)
    (hpair : m * (na ^ 2 + lam ^ 2 * nφ ^ 2) ≤ -dv + K * (r1 * na + r2 * nφ + er * na * nφ))
    (h1 : r1 * na ≤ θ * D * (na ^ 2 + lam ^ 2 * nφ ^ 2)) (h2 : r2 * nφ ≤ θ * D * (na ^ 2 + lam ^ 2 * nφ ^ 2))
    (hs : K * (2 * D + 1) * θ ≤ m / 2) :
    m / 2 * (na ^ 2 + nφ ^ 2) ≤ -dv := by
  set X := na ^ 2 + lam ^ 2 * nφ ^ 2
  have hX : 0 ≤ X := by positivity
  have h3 : er * na * nφ ≤ θ * X := by
    have : er * na * nφ ≤ θ * lam * na * nφ := by
      have := mul_le_mul_of_nonneg_right her (mul_nonneg hna hnφ); nlinarith
    have h4 : 2 * (lam * na * nφ) ≤ X := by nlinarith [sq_nonneg (na - lam * nφ)]
    nlinarith
  have h5 : K * (r1 * na + r2 * nφ + er * na * nφ) ≤ m / 2 * X := by
    have : r1 * na + r2 * nφ + er * na * nφ ≤ (2 * D + 1) * θ * X := by nlinarith
    calc K * (r1 * na + r2 * nφ + er * na * nφ) ≤ K * ((2 * D + 1) * θ * X) := by gcongr
      _ = K * (2 * D + 1) * θ * X := by ring
      _ ≤ m / 2 * X := by gcongr
  have h6 : na ^ 2 + nφ ^ 2 ≤ X := by
    have : nφ ^ 2 ≤ lam ^ 2 * nφ ^ 2 := by
      have : 1 ≤ lam ^ 2 := by nlinarith
      nlinarith [sq_nonneg nφ]
    linarith
  nlinarith

end CurrentPairingInequality
end MonopoleEquations
