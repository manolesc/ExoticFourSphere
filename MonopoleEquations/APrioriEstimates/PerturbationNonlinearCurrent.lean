import MonopoleEquations.APrioriEstimates.NonlinearCurrentLinearity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PerturbationNonlinearCurrent

def weightedSelfDualCurrentOneTwo (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) : RealFourSpace → RealFourSpace := fun y =>
  Real.exp (-2 * (1 / 4 : ℝ) * f y) •
    (bifundamentalDoubletFirstRep.selfDualCurrent 1 (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e A (e.scaledComplexGradient (1 / 4) f)) Ψ y) (Ψ y) +
      bifundamentalDoubletFirstRep.selfDualCurrent 2 (covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e A (e.scaledComplexGradient (1 / 4) f)) Ψ y) (Ψ y))

def perturbationNonlinearCurrent (e : Frame) (f : RealFourSpace → ℝ) (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace) : RealFourSpace → RealFourSpace := fun y =>
  selfDualCurrentNonlinearPart (Real.exp (-(f y) / 2)) (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) y)
    (seedCovariantDeriv e f φ y) (φ y)

theorem exp_neg_two_mul_one_quarter_mul (t : ℝ) : Real.exp (-2 * (1 / 4 : ℝ) * t) = Real.exp (-t / 2) := by
  congr 1; ring

variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}

theorem contDiffOn_weightedSelfDualCurrentOneTwo (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U)
    (hθ : ContDiffOn ℝ ∞ (e.scaledComplexGradient (1 / 4) f) U) {A : GaugePotential 2 2} {Ψ : RealFourSpace → RepresentationSpace} (hA : ContDiffOn ℝ ∞ A U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) : ContDiffOn ℝ ∞ (weightedSelfDualCurrentOneTwo e f A Ψ) U := by
  have hΓ := ((hW.twistedConnection_isMetricOn_and_curvature hV he hA hθ).1).contDiffOn
  have hc := contDiffOn_covariantDeriv he hΓ hΨ
  have hexp : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * (1 / 4 : ℝ) * f y)) U :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf)
  exact hexp.smul ((contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 1 hc hΨ).add (contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 2 hc hΨ))

theorem divergence_sub_half_smul_sub {w₁ w₂ w₃ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (h₁ : DifferentiableAt ℝ w₁ x)
    (h₂ : DifferentiableAt ℝ w₂ x) (h₃ : DifferentiableAt ℝ w₃ x) :
    divergence e (0 : Connection ℝ) (fun y => w₁ y - (1 / 2 : ℝ) • (w₂ y - w₃ y)) x =
      divergence e (0 : Connection ℝ) w₁ x - 1 / 2 * (divergence e (0 : Connection ℝ) w₂ x - divergence e (0 : Connection ℝ) w₃ x) := by
  have h23 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) • (w₂ y - w₃ y)) x := (h₂.fun_sub h₃).fun_const_smul _
  unfold divergence covariantDeriv
  have : ∀ i, covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (fun y => w₁ y - (1 / 2 : ℝ) • (w₂ y - w₃ y)) x =
      covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i w₁ x - (1 / 2 : ℝ) •
        (covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i w₂ x - covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i w₃ x) := fun i => by
    rw [covariantDerivAlong_sub h₁ h23, covariantDerivAlong_const_smul (u := fun y => w₂ y - w₃ y), covariantDerivAlong_sub h₂ h₃]
  simp only [this, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]

section
variable {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}

theorem differentiableAt_of_contDiffOn_of_mem {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : RealFourSpace → W} {x : RealFourSpace}
    (he : e.IsSmoothOn U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) : DifferentiableAt ℝ u x :=
  (hu.differentiableOn (by simp)).differentiableAt (he.isOpen.mem_nhds hx)

theorem covariantDeriv_basePoint_add_and_sub (hSB : SeedAndUnitaryGaugeReduction) {φ : RealFourSpace → RepresentationSpace} (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U)
    (hφ : ContDiffOn ℝ ∞ φ U) {y : RealFourSpace} (hy : y ∈ U) :
    covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (e.scaledComplexGradient (1 / 4) f)) (fun z => firstRepBasePointAtOne + φ z) y = seedCovariantDeriv e f φ y ∧
    covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (e.scaledComplexGradient (1 / 4) f)) (fun z => firstRepBasePointAtOne - φ z) y = -seedCovariantDeriv e f φ y := by
  have h0 : seedCovariantDeriv e f (fun _ => firstRepBasePointAtOne) y = 0 := ((hSB e U f he hf).2.2.2.2.1 y hy).2.1
  have hd : DifferentiableAt ℝ φ y := differentiableAt_of_contDiffOn_of_mem he hφ hy
  have hc : DifferentiableAt ℝ (fun _ : RealFourSpace => firstRepBasePointAtOne) y := differentiableAt_const _
  change seedCovariantDeriv e f _ y = _ ∧ seedCovariantDeriv e f _ y = _
  constructor
  · refine PiLp.ext fun i => ?_
    have := congrArg (fun w : CotangentTensor RepresentationSpace => w i) h0
    simp only [seedCovariantDeriv, covariantDeriv, PiLp.toLp_apply, PiLp.zero_apply] at this ⊢
    rw [covariantDerivAlong_add hc hd, this, zero_add]
  · refine PiLp.ext fun i => ?_
    have := congrArg (fun w : CotangentTensor RepresentationSpace => w i) h0
    simp only [seedCovariantDeriv, covariantDeriv, PiLp.toLp_apply, PiLp.zero_apply, PiLp.neg_apply] at this ⊢
    rw [covariantDerivAlong_sub hc hd, this, zero_sub]

theorem divergence_perturbationNonlinearCurrent_eq (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) {lam : RealFourSpace → ℝ} {a : GaugePotential 2 2}
    {φ : RealFourSpace → RepresentationSpace} (h : IsUnitaryGaugeSolution e U f lam a φ) {x : RealFourSpace} (hx : x ∈ U) :
    divergence e (0 : Connection ℝ) (perturbationNonlinearCurrent e f a φ) x =
      Real.exp (-(f x) / 2) * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x) +
        bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x) +
        ⟪selfDualFieldStrength e (fun z => seedPotential e f z + a z) x 1, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ x) 1⟫ +
        ⟪selfDualFieldStrength e (fun z => seedPotential e f z + a z) x 2, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ x) 2⟫ +
        bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x) (firstRepBasePointAtOne + φ x) +
        bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) x) (firstRepBasePointAtOne + φ x)) -
      1 / 2 * (Real.exp (-(f x) / 2) * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (seedCovariantDeriv e f φ x) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (seedCovariantDeriv e f φ x) +
        ⟪selfDualFieldStrength e (seedPotential e f) x 1, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ x) 1⟫ + ⟪selfDualFieldStrength e (seedPotential e f) x 2, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne + φ x) 2⟫ +
        bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) (seedCovariantDeriv e f φ x) (firstRepBasePointAtOne + φ x) + bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) (seedCovariantDeriv e f φ x) (firstRepBasePointAtOne + φ x)) -
      Real.exp (-(f x) / 2) * (bifundamentalDoubletFirstRep.selfDualQuadraticForm 1 (-seedCovariantDeriv e f φ x) + bifundamentalDoubletFirstRep.selfDualQuadraticForm 2 (-seedCovariantDeriv e f φ x) +
        ⟪selfDualFieldStrength e (seedPotential e f) x 1, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ x) 1⟫ + ⟪selfDualFieldStrength e (seedPotential e f) x 2, bifundamentalDoubletFirstRep.momentMap (firstRepBasePointAtOne - φ x) 2⟫ +
        bifundamentalDoubletFirstRep.currentDivergenceError 1 (e.connectionFormJKPart x) (-seedCovariantDeriv e f φ x) (firstRepBasePointAtOne - φ x) +
        bifundamentalDoubletFirstRep.currentDivergenceError 2 (e.connectionFormJKPart x) (-seedCovariantDeriv e f φ x) (firstRepBasePointAtOne - φ x))) := by
  have he := h.isUnitaryGauge.frame_isSmoothOn
  have hf := h.isUnitaryGauge.contDiffOn_f
  have hφ := h.isUnitaryGauge.contDiffOn_spinor
  obtain ⟨hθ, -, -, hA0, -⟩ := hSB e U f he hf
  have hθ' : ContDiffOn ℝ ∞ (e.scaledComplexGradient (1 / 4) f) U := hθ
  have hA' : ContDiffOn ℝ ∞ (fun z => seedPotential e f z + a z) U := hA0.add h.isUnitaryGauge.contDiffOn_potential
  have hΨp : ContDiffOn ℝ ∞ (fun z => firstRepBasePointAtOne + φ z) U := contDiffOn_const.add hφ
  have hΨm : ContDiffOn ℝ ∞ (fun z => firstRepBasePointAtOne - φ z) U := contDiffOn_const.sub hφ
  have hev : perturbationNonlinearCurrent e f a φ =ᶠ[𝓝 x] fun y => weightedSelfDualCurrentOneTwo e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) y -
      (1 / 2 : ℝ) • (weightedSelfDualCurrentOneTwo e f (seedPotential e f) (fun z => firstRepBasePointAtOne + φ z) y - weightedSelfDualCurrentOneTwo e f (seedPotential e f) (fun z => firstRepBasePointAtOne - φ z) y) := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy
    obtain ⟨hp, hm⟩ := covariantDeriv_basePoint_add_and_sub hSB he hf hφ hy
    simp only [perturbationNonlinearCurrent, weightedSelfDualCurrentOneTwo, selfDualCurrentNonlinearPart, hp, hm, exp_neg_two_mul_one_quarter_mul]
    change _ = Real.exp (-f y / 2) • (bifundamentalDoubletFirstRep.selfDualCurrent 1 (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) y) (firstRepBasePointAtOne + φ y) +
      bifundamentalDoubletFirstRep.selfDualCurrent 2 (twistedCovariantDeriv e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z) y) (firstRepBasePointAtOne + φ y)) - _
    simp only [selfDualCurrent_add_right, selfDualCurrent_sub_right, selfDualCurrent_neg_left]
    module
  have k1 := hW.divergence_exp_mul_selfDualCurrent_eq (1 / 4) hV he hA' hf hΨp x hx
  have k2 := hW.divergence_exp_mul_selfDualCurrent_eq (1 / 4) hV he hA0 hf hΨp x hx
  have k3 := hW.divergence_exp_mul_selfDualCurrent_eq (1 / 4) hV he hA0 hf hΨm x hx
  obtain ⟨hp, hm⟩ := covariantDeriv_basePoint_add_and_sub hSB he hf hφ hx
  rw [hp] at k2
  rw [hm] at k3
  change divergence e (0 : Connection ℝ) (weightedSelfDualCurrentOneTwo e f (fun z => seedPotential e f z + a z) (fun z => firstRepBasePointAtOne + φ z)) x = _ at k1
  change divergence e (0 : Connection ℝ) (weightedSelfDualCurrentOneTwo e f (seedPotential e f) (fun z => firstRepBasePointAtOne + φ z)) x = _ at k2
  change divergence e (0 : Connection ℝ) (weightedSelfDualCurrentOneTwo e f (seedPotential e f) (fun z => firstRepBasePointAtOne - φ z)) x = _ at k3
  rw [(divergence_congr hev).eq_of_nhds, divergence_sub_half_smul_sub (differentiableAt_of_contDiffOn_of_mem he (contDiffOn_weightedSelfDualCurrentOneTwo hW hV he hf hθ' hA' hΨp) hx)
    (differentiableAt_of_contDiffOn_of_mem he (contDiffOn_weightedSelfDualCurrentOneTwo hW hV he hf hθ' hA0 hΨp) hx) (differentiableAt_of_contDiffOn_of_mem he (contDiffOn_weightedSelfDualCurrentOneTwo hW hV he hf hθ' hA0 hΨm) hx)]
  rw [k1, k2, k3, exp_neg_two_mul_one_quarter_mul]
  rfl

theorem contDiffOn_perturbationNonlinearCurrent (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hSB : SeedAndUnitaryGaugeReduction) {lam : RealFourSpace → ℝ} {a : GaugePotential 2 2}
    {φ : RealFourSpace → RepresentationSpace} (h : IsUnitaryGaugeSolution e U f lam a φ) : ContDiffOn ℝ ∞ (perturbationNonlinearCurrent e f a φ) U := by
  have he := h.isUnitaryGauge.frame_isSmoothOn
  have hf := h.isUnitaryGauge.contDiffOn_f
  have hφ := h.isUnitaryGauge.contDiffOn_spinor
  obtain ⟨hθ, -, -, hA0, -⟩ := hSB e U f he hf
  have hθ' : ContDiffOn ℝ ∞ (e.scaledComplexGradient (1 / 4) f) U := hθ
  have hA' : ContDiffOn ℝ ∞ (fun z => seedPotential e f z + a z) U := hA0.add h.isUnitaryGauge.contDiffOn_potential
  have hΨp : ContDiffOn ℝ ∞ (fun z => firstRepBasePointAtOne + φ z) U := contDiffOn_const.add hφ
  have hc' := contDiffOn_covariantDeriv he ((hW.twistedConnection_isMetricOn_and_curvature hV he hA' hθ').1).contDiffOn hΨp
  have hc0 := contDiffOn_covariantDeriv he ((hW.twistedConnection_isMetricOn_and_curvature hV he hA0 hθ').1).contDiffOn hφ
  have hexp : ContDiffOn ℝ ∞ (fun y => Real.exp (-(f y) / 2)) U :=
    Real.contDiff_exp.comp_contDiffOn (hf.neg.div_const _)
  have hs : ContDiffOn ℝ ∞ (fun _ : RealFourSpace => firstRepBasePointAtOne) U := contDiffOn_const
  exact hexp.smul (((contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 1 hc' hΨp).add (contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 2 hc' hΨp)).sub
    ((contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 1 hc0 hs).add (contDiffOn_selfDualCurrent bifundamentalDoubletFirstRep 2 hc0 hs)))
end

end PerturbationNonlinearCurrent
end MonopoleEquations
