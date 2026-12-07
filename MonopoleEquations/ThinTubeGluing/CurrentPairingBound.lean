import MonopoleEquations.ThinTubeGluing.ResidualBoundsOfLinearization
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

def CurrentPairingBound (m K : ℝ) : Prop := ∀ e U f (lam : RealFourSpace → ℝ) a φ, IsUnitaryGauge e U f a φ →
  ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (a y) (φ y)) U ∧ ∀ x ∈ U, ‖symbolPairingCurrent (a x) (φ x)‖ ≤ K * ‖a x‖ * ‖φ x‖ ∧
  m * (‖a x‖ ^ 2 + lam x ^ 2 * ‖φ x‖ ^ 2) ≤ -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x +
    K * (‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x) + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne)‖ * ‖a x‖ +
      ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x)‖ * ‖φ x‖ +
      (‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖) * ‖a x‖ * ‖φ x‖)

theorem exists_pos_currentPairingBound (h : ResidualPairingEstimate) : ∃ m > 0, ∃ K > 0, CurrentPairingBound m K := h

theorem pointwise_current_pairing_of_residual_bounds {m K D θ : ℝ} (hm : 0 < m) (hK : 0 < K) (hθ : 0 ≤ θ) (hs : K * (2 * D + 1) * θ ≤ m / 2)
    (hPR : CurrentPairingBound m K) (e : Frame) (U : Set RealFourSpace) (f lam : RealFourSpace → ℝ) (u : RealFourSpace → FieldSpace)
    (hUG : IsUnitaryGauge e U f (potentialPart u) (spinorPart u)) (x : RealFourSpace) (hx : x ∈ U) (hl : 1 ≤ lam x)
    (her : ‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖ ≤ θ * lam x)
    (h1 : ‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f (spinorPart u) x) + gammaMulPotential (u x).fst firstRepBasePointAtOne‖ * ‖(u x).fst‖ ≤
      θ * D * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2))
    (h2 : ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) (potentialPart u) x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (u x).snd‖ *
      ‖(u x).snd‖ ≤ θ * D * (‖(u x).fst‖ ^ 2 + lam x ^ 2 * ‖(u x).snd‖ ^ 2)) :
    ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (u y).fst (u y).snd) U ∧
    ‖symbolPairingCurrent (u x).fst (u x).snd‖ ≤ K * ‖(u x).fst‖ * ‖(u x).snd‖ ∧
    m / 2 * (‖(u x).fst‖ ^ 2 + ‖(u x).snd‖ ^ 2) ≤ -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (u y).fst (u y).snd) x := by
  obtain ⟨hcd, hpt⟩ := hPR e U f lam (potentialPart u) (spinorPart u) hUG
  obtain ⟨hb, hpair⟩ := hpt x hx
  exact ⟨hcd, hb, half_mul_sum_sq_le_neg_of_residual_bounds hm hK.le hθ hl (norm_nonneg _) (norm_nonneg _) her hpair h1 h2 hs⟩

theorem divergence_congr_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    {w w' : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (h : w =ᶠ[𝓝 x] w') : divergence e Γ w x = divergence e Γ w' x := by
  simp only [divergence, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

end CurrentPairingInequality
end MonopoleEquations
