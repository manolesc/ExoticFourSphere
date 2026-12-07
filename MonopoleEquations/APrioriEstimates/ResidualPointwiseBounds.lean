import MonopoleEquations.APrioriEstimates.IntegralEstimateCutoffs
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalIntegralEstimate

theorem norm_selfDualTensor_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : SelfDualTensor ℝ) (w : W) :
    ‖(WithLp.toLp 2 fun a => c a • w : SelfDualTensor W)‖ = ‖c‖ * ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp [PiLp.norm_sq_eq_of_L2, norm_smul, mul_pow, Finset.sum_mul]

theorem principalSymbol_twistedCovariantDeriv_eq [Fact SeedAndUnitaryGaugeReduction] (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) :
    principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A Ψ x) = bifundamentalDoubletFirstRep.chiralOperator e A Ψ x - chiralEquationRhs e f (fun _ => 1) (x, Ψ x) := by
  have he : e.IsSmoothOn ∅ := ⟨isOpen_empty, contDiffOn_empty, fun x hx => hx.elim⟩
  obtain ⟨-, -, -, -, -, -, h, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e ∅ f he contDiffOn_empty
  exact h A Ψ x

theorem residual_sq_le_of_isSolution [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {e : Frame} {f ρ lam : RealFourSpace → ℝ}
    {A : GaugePotential 2 2} {Ψ : RealFourSpace → RepresentationSpace} {x : RealFourSpace} {w : EquationFibre 2 2 RepresentationSpace} {ε : ℝ}
    (hsol : (WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e A Ψ x - 0, bifundamentalDoubletFirstRep.chiralOperator e A Ψ x) : EquationFibre 2 2 RepresentationSpace) =
      equationRhs n e f ρ lam x (Ψ x) + w)
    (hρ : ρ x = 1) (hl : lam x = 1) (hKV : ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ ≤ ε) :
    ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A Ψ x)‖ ^ 2 + ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e A Ψ x‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 8 * ε ^ 2 := by
  have h1 := congrArg WithLp.fst hsol
  have h2 := congrArg WithLp.snd hsol
  simp only [sub_zero, equationRhs, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd] at h1 h2
  have hsymb : principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f A Ψ x) = w.snd := by
    rw [principalSymbol_twistedCovariantDeriv_eq, h2]
    have : chiralEquationRhs e f ρ (x, Ψ x) = chiralEquationRhs e f (fun _ => 1) (x, Ψ x) := by simp [chiralEquationRhs, hρ]
    rw [this]; abel
  have hP : (WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, Ψ x) : SelfDualTensor RankTwoGaugeAlgebra) =
      WithLp.toLp 2 fun a => (quarterTwistSelfDualCurvature e f x - unitSelfDualI) a • n (Ψ x) := by
    ext a : 1
    simp [curvatureEquationRhs, hρ, hl]
  have hPn : ‖(WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, Ψ x) : SelfDualTensor RankTwoGaugeAlgebra)‖ ≤ 2 * ε := by
    rw [hP, norm_selfDualTensor_smul]
    have := hT.norm_le_two (Ψ x)
    have h0 : 0 ≤ ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ := norm_nonneg _
    nlinarith [norm_nonneg (n (Ψ x))]
  rw [hsymb, h1]
  have hw := WithLp.prod_norm_sq_eq_of_L2 w
  have ha := norm_add_le (WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, Ψ x) : SelfDualTensor RankTwoGaugeAlgebra) w.fst
  have hε : 0 ≤ ε := (norm_nonneg _).trans hKV
  have hn1 := norm_nonneg (WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, Ψ x) : SelfDualTensor RankTwoGaugeAlgebra)
  have hn2 := norm_nonneg w.fst
  set P := (WithLp.toLp 2 fun a => curvatureEquationRhs n e f ρ lam a (x, Ψ x) : SelfDualTensor RankTwoGaugeAlgebra)
  have hn3 := norm_nonneg (P + w.fst)
  have hsq : ‖P + w.fst‖ ^ 2 ≤ 2 * ‖P‖ ^ 2 + 2 * ‖w.fst‖ ^ 2 := by
    nlinarith [sq_nonneg (‖P‖ - ‖w.fst‖)]
  have hPsq : ‖P‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ hn1 hPn 2
  nlinarith

theorem residual_sq_le_of_seedPotential [Fact SeedAndUnitaryGaugeReduction] {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {x : RealFourSpace} {ε : ℝ}
    (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (hKV : ‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ ≤ ε) :
    ‖principalSymbol bifundamentalDoubletFirstRep.symbol (twistedCovariantDeriv e f (seedPotential e f) (fun _ => firstRepBasePointAtOne) x)‖ ^ 2 +
      ‖bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (seedPotential e f) (fun _ => firstRepBasePointAtOne) x‖ ^ 2 ≤ ε ^ 2 * ‖diagonalImagUnit‖ ^ 2 := by
  obtain ⟨-, -, -, -, H, -⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f he hf
  obtain ⟨hfP, hc0, htmu, -⟩ := H x hx
  have h1 : twistedCovariantDeriv e f (seedPotential e f) (fun _ => firstRepBasePointAtOne) x = 0 := hc0
  have h2 : bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (seedPotential e f) (fun _ => firstRepBasePointAtOne) x =
      WithLp.toLp 2 fun b => (quarterTwistSelfDualCurvature e f x - unitSelfDualI) b • diagonalImagUnit := by
    ext b : 1
    simp [QuaternionicRepresentation.curvatureResidual, (hfP b).1, htmu b, sub_smul]
  rw [h1, h2, map_zero, norm_zero, norm_selfDualTensor_smul]
  have h3 : (‖quarterTwistSelfDualCurvature e f x - unitSelfDualI‖ * ‖diagonalImagUnit‖) ^ 2 ≤ (ε * ‖diagonalImagUnit‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKV (norm_nonneg _)) 2
  simpa [mul_pow] using h3

theorem sq_add_sq_le_of_product_bounds {s w c α φ p KP cs KZ ε : ℝ} (hs0 : 0 ≤ s) (hw0 : 0 ≤ w) (_hc0 : 0 ≤ c)
    (hα0 : 0 ≤ α) (hφ0 : 0 ≤ φ) (hp0 : 0 ≤ p) (hKP : 0 ≤ KP) (hcs : 0 ≤ cs) (hKZ : 0 ≤ KZ)
    (hs : s ≤ KP * (c + α) * φ) (hw : w ≤ KP * (p + c * α + α ^ 2 + φ ^ 2))
    (hc : c ≤ cs) (hα : α ≤ KZ) (hφ : φ ≤ 1) (hp : p ≤ ε) :
    s ^ 2 + w ^ 2 ≤ 3 * KP ^ 2 * (cs + KZ + 1) ^ 2 * (ε ^ 2 + α ^ 2 + φ ^ 2) := by
  set L := cs + KZ with hL
  have hL0 : 0 ≤ L := by positivity
  have hs' : s ≤ KP * L * φ := hs.trans (by
    have : c + α ≤ L := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hKP) hφ0)
  have hw' : w ≤ KP * (ε + L * α + φ) := hw.trans (by
    apply mul_le_mul_of_nonneg_left _ hKP
    have e1 : c * α ≤ cs * α := mul_le_mul_of_nonneg_right hc hα0
    have e2 : α ^ 2 ≤ KZ * α := by rw [sq]; exact mul_le_mul_of_nonneg_right hα hα0
    have e3 : φ ^ 2 ≤ φ := by rw [sq]; exact mul_le_of_le_one_left hφ0 hφ
    have e4 : L * α = cs * α + KZ * α := by rw [hL]; ring
    linarith)
  have hε0 : 0 ≤ ε := hp0.trans hp
  have q1 : s ^ 2 ≤ (KP * L * φ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have q2 : w ^ 2 ≤ (KP * (ε + L * α + φ)) ^ 2 := pow_le_pow_left₀ hw0 hw' 2
  have q3 : (ε + L * α + φ) ^ 2 ≤ 3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2) := by
    nlinarith [sq_nonneg (ε - L * α), sq_nonneg (ε - φ), sq_nonneg (L * α - φ)]
  have q4 : (1 : ℝ) ≤ (L + 1) ^ 2 := by nlinarith
  have q5 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have hK2 : 0 ≤ KP ^ 2 := sq_nonneg _
  calc s ^ 2 + w ^ 2 ≤ KP ^ 2 * (L ^ 2 * φ ^ 2) + KP ^ 2 * (3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2)) := by
        have : (KP * (ε + L * α + φ)) ^ 2 ≤ KP ^ 2 * (3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left q3 hK2
        nlinarith
    _ ≤ 3 * KP ^ 2 * (L + 1) ^ 2 * (ε ^ 2 + α ^ 2 + φ ^ 2) := by
        have a1 : L ^ 2 * φ ^ 2 ≤ (L + 1) ^ 2 * φ ^ 2 := mul_le_mul_of_nonneg_right q5 (sq_nonneg _)
        have a2 : (L * α) ^ 2 ≤ (L + 1) ^ 2 * α ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right q5 (sq_nonneg _)
        have a3 : ε ^ 2 ≤ (L + 1) ^ 2 * ε ^ 2 := le_mul_of_one_le_left (sq_nonneg _) q4
        have a4 : φ ^ 2 ≤ (L + 1) ^ 2 * φ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) q4
        have : L ^ 2 * φ ^ 2 + 3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2) ≤
            3 * ((L + 1) ^ 2 * (ε ^ 2 + α ^ 2 + φ ^ 2)) := by nlinarith
        calc KP ^ 2 * (L ^ 2 * φ ^ 2) + KP ^ 2 * (3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2))
            = KP ^ 2 * (L ^ 2 * φ ^ 2 + 3 * (ε ^ 2 + (L * α) ^ 2 + φ ^ 2)) := by ring
          _ ≤ KP ^ 2 * (3 * ((L + 1) ^ 2 * (ε ^ 2 + α ^ 2 + φ ^ 2))) :=
            mul_le_mul_of_nonneg_left this hK2
          _ = _ := by ring

end LocalIntegralEstimate
end MonopoleEquations
