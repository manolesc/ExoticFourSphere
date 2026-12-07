import MonopoleEquations.APrioriEstimates.MomentMapCurvatureInnerBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedConnectionInequality

theorem diagonalActionBoundConstant_pos : 0 < diagonalActionBoundConstant := by simp only [diagonalActionBoundConstant]; positivity
theorem momentMapBoundConstant_nonneg : 0 ≤ momentMapBoundConstant := by
  simp only [momentMapBoundConstant, polarizedMomentMapNormSum, couplingScaleNorm]; exact mul_nonneg (mul_nonneg (norm_nonneg _)
    (sq_nonneg _)) (by positivity)

theorem min_mul_sq_add_le_of_bounds {b n α Bp th ka ph lam2 L X Y m Ku Kw : ℝ}
    (hb : 0 ≤ b) (hn : 0 ≤ n) (hα0 : 0 ≤ α) (hBp0 : 0 ≤ Bp) (hth : 0 ≤ th) (hka : 0 ≤ ka)
    (hph : 0 ≤ ph) (hl : 0 ≤ lam2) (hm : 0 < m) (hKu : 0 < Ku) (hKw : 0 < Kw)
    (hL : L = 2 * X + 2 * Y)
    (hX : b ^ 2 - infinitesimalActionNorm * n * α * b - infinitesimalActionNorm * n * α * Bp ≤ X)
    (hα : α ≤ Ku * b) (hBp : Bp ≤ Ku * (α + b))
    (hY : lam2 * (2 * m * n ^ 2 - 3 * momentMapBoundConstant * n ^ 3) - 3 * diagonalActionBoundConstant * ph * n ^ 2 - n * (Kw * (th + ka) * Bp) ≤ Y)
    (hs1 : infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) * n ≤ 1 / 4) (hs2 : 3 * momentMapBoundConstant * n ≤ m) :
    min (1 / 2) m * b ^ 2 + (min (1 / 2) m * lam2 -
      (6 * diagonalActionBoundConstant + 8 * (Kw * Ku * (Ku + 1)) ^ 2) * (th ^ 2 + ka ^ 2 + ph)) * n ^ 2 ≤ L := by
  have hR0 : 0 ≤ infinitesimalActionNorm := norm_nonneg _
  have hC4 := diagonalActionBoundConstant_pos
  have hBp' : Bp ≤ Ku * (Ku + 1) * b := by
    have h1 : Ku * (α + b) ≤ Ku * (Ku * b + b) :=
      mul_le_mul_of_nonneg_left (by linarith : α + b ≤ Ku * b + b) hKu.le
    have h2 : Ku * (Ku * b + b) = Ku * (Ku + 1) * b := by ring
    linarith
  have hcn : 0 ≤ infinitesimalActionNorm * n := mul_nonneg hR0 hn
  have e1 : infinitesimalActionNorm * n * α * b ≤ infinitesimalActionNorm * n * (Ku * b) * b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hcn) hb
  have e2 : infinitesimalActionNorm * n * α * Bp ≤ infinitesimalActionNorm * n * (Ku * b) * (Ku * (Ku + 1) * b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hα hcn) hBp' hBp0 (by positivity)
  have e3 : infinitesimalActionNorm * n * (Ku * b) * b + infinitesimalActionNorm * n * (Ku * b) * (Ku * (Ku + 1) * b) =
      infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) * n * b ^ 2 := by ring
  have e4 : infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) * n * b ^ 2 ≤ 1 / 4 * b ^ 2 :=
    mul_le_mul_of_nonneg_right hs1 (sq_nonneg b)
  have hX' : 3 / 4 * b ^ 2 ≤ X := by linarith
  have f1 : 3 * momentMapBoundConstant * n * n ^ 2 ≤ m * n ^ 2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg n)
  have f0 : 3 * momentMapBoundConstant * n ^ 3 = 3 * momentMapBoundConstant * n * n ^ 2 := by ring
  have f2 : m * n ^ 2 ≤ 2 * m * n ^ 2 - 3 * momentMapBoundConstant * n ^ 3 := by
    have : 0 ≤ m * n ^ 2 := by positivity
    linarith
  have f3 : lam2 * (m * n ^ 2) ≤ lam2 * (2 * m * n ^ 2 - 3 * momentMapBoundConstant * n ^ 3) :=
    mul_le_mul_of_nonneg_left f2 hl
  have g1 : n * (Kw * (th + ka) * Bp) ≤ (Kw * Ku * (Ku + 1)) * (th + ka) * b * n := by
    have h1 : Kw * (th + ka) * Bp ≤ Kw * (th + ka) * (Ku * (Ku + 1) * b) :=
      mul_le_mul_of_nonneg_left hBp' (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hn
    have h3 : n * (Kw * (th + ka) * (Ku * (Ku + 1) * b)) = (Kw * Ku * (Ku + 1)) * (th + ka) * b * n := by
      ring
    linarith
  have g2 : 2 * ((Kw * Ku * (Ku + 1)) * (th + ka) * b * n) ≤
      b ^ 2 / 4 + 4 * (Kw * Ku * (Ku + 1)) ^ 2 * (th + ka) ^ 2 * n ^ 2 := by
    have h := sq_nonneg (b / 2 - 2 * (Kw * Ku * (Ku + 1)) * (th + ka) * n)
    have h2 : (b / 2 - 2 * (Kw * Ku * (Ku + 1)) * (th + ka) * n) ^ 2 =
        b ^ 2 / 4 + 4 * (Kw * Ku * (Ku + 1)) ^ 2 * (th + ka) ^ 2 * n ^ 2 -
        2 * ((Kw * Ku * (Ku + 1)) * (th + ka) * b * n) := by ring
    linarith
  have g3 : (th + ka) ^ 2 ≤ 2 * (th ^ 2 + ka ^ 2) := by
    have h := sq_nonneg (th - ka)
    have h2 : 2 * (th ^ 2 + ka ^ 2) - (th + ka) ^ 2 = (th - ka) ^ 2 := by ring
    linarith
  have hsq_le : 4 * (Kw * Ku * (Ku + 1)) ^ 2 * (th + ka) ^ 2 * n ^ 2 ≤
      8 * (Kw * Ku * (Ku + 1)) ^ 2 * (th ^ 2 + ka ^ 2) * n ^ 2 := by
    have h := mul_le_mul_of_nonneg_left g3 (by positivity : (0 : ℝ) ≤ 4 * (Kw * Ku * (Ku + 1)) ^ 2 * n ^ 2)
    have h2 : 4 * (Kw * Ku * (Ku + 1)) ^ 2 * (th + ka) ^ 2 * n ^ 2 =
        4 * (Kw * Ku * (Ku + 1)) ^ 2 * n ^ 2 * (th + ka) ^ 2 := by ring
    have h3 : 8 * (Kw * Ku * (Ku + 1)) ^ 2 * (th ^ 2 + ka ^ 2) * n ^ 2 =
        4 * (Kw * Ku * (Ku + 1)) ^ 2 * n ^ 2 * (2 * (th ^ 2 + ka ^ 2)) := by ring
    linarith
  have hmin0 : 0 ≤ min (1 / 2) m := le_min (by norm_num) hm.le
  have k1 : min (1 / 2) m * b ^ 2 ≤ 1 / 2 * b ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg b)
  have k2 : min (1 / 2) m * lam2 * n ^ 2 ≤ m * lam2 * n ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hl) (sq_nonneg n)
  have k3 : 0 ≤ (6 * diagonalActionBoundConstant) * (th ^ 2 + ka ^ 2) * n ^ 2 + 8 * (Kw * Ku * (Ku + 1)) ^ 2 * ph * n ^ 2 := by
    positivity
  have k4 : 0 ≤ diagonalActionBoundConstant * ph * n ^ 2 := by positivity
  have k5 : 0 ≤ lam2 * m * n ^ 2 := by positivity
  have hfin : min (1 / 2) m * b ^ 2 + (min (1 / 2) m * lam2 -
      (6 * diagonalActionBoundConstant + 8 * (Kw * Ku * (Ku + 1)) ^ 2) * (th ^ 2 + ka ^ 2 + ph)) * n ^ 2 =
      min (1 / 2) m * b ^ 2 + min (1 / 2) m * lam2 * n ^ 2 - 3 * diagonalActionBoundConstant * ph * n ^ 2 * 2 -
      8 * (Kw * Ku * (Ku + 1)) ^ 2 * (th ^ 2 + ka ^ 2) * n ^ 2 -
      ((6 * diagonalActionBoundConstant) * (th ^ 2 + ka ^ 2) * n ^ 2 + 8 * (Kw * Ku * (Ku + 1)) ^ 2 * ph * n ^ 2) := by ring
  have hf3 : lam2 * (m * n ^ 2) = m * lam2 * n ^ 2 := by ring
  have hb2 := sq_nonneg b
  rw [hfin]
  linarith

end PerturbedConnectionInequality
open PerturbedConnectionInequality

theorem divCovariantDeriv_norm_sq_inequality_holds [Fact DivCovariantDerivCurvatureEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact UnitaryGaugeNormComparison] [Fact ExistsSeedCoordinates] [Fact ScalarIdentities]
    [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : NormSqDivCovariantDerivLowerBound := by
  obtain ⟨Kw, hKw, hWz⟩ := (Fact.out : DivCovariantDerivCurvatureEstimate)
  obtain ⟨δu, hδu, Ku, hKu, hUG⟩ := (Fact.out : UnitaryGaugeNormComparison)
  obtain ⟨η, Am, m, hS⟩ := (Fact.out : ExistsSeedCoordinates)
  have hSB : SeedAndUnitaryGaugeReduction := Fact.out
  have hsc : ScalarIdentities := Fact.out
  have hW : SelfDualCurrentIdentities := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hm := hS.constant_pos
  have hR0 : 0 ≤ infinitesimalActionNorm := norm_nonneg _
  have hC3 := momentMapBoundConstant_nonneg
  have hC4 := diagonalActionBoundConstant_pos
  have hs1p : 0 < infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) + 1 := by positivity
  have hs2p : 0 < 3 * momentMapBoundConstant + 1 := by positivity
  refine ⟨min δu (min 1 (min (1 / (4 * (infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) + 1)))
      (m / (3 * momentMapBoundConstant + 1)))), lt_min hδu (lt_min one_pos (lt_min (by positivity) (by positivity))),
    min (1 / 2) m, lt_min (by norm_num) hm, 6 * diagonalActionBoundConstant + 8 * (Kw * Ku * (Ku + 1)) ^ 2,
    by positivity, ?_⟩
  intro e U f lam a φ hsol x hx hφ
  have hug := hsol.isUnitaryGauge
  obtain ⟨hth, -, -, hsA, hpt, hsl, -, -⟩ := hSB e U f hug.frame_isSmoothOn hug.contDiffOn_f
  have n1 : ‖φ x‖ ≤ δu := hφ.trans (min_le_left _ _)
  have n2 : ‖φ x‖ ≤ 1 := hφ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have n3 : ‖φ x‖ ≤ 1 / (4 * (infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) + 1)) :=
    hφ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have n4 : ‖φ x‖ ≤ m / (3 * momentMapBoundConstant + 1) :=
    hφ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs1 : infinitesimalActionNorm * (Ku + Ku * (Ku * (Ku + 1))) * ‖φ x‖ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at n3
    nlinarith [norm_nonneg (φ x)]
  have hs2 : 3 * momentMapBoundConstant * ‖φ x‖ ≤ m := by
    rw [le_div_iff₀ hs2p] at n4
    nlinarith [norm_nonneg (φ x)]
  have hB : ∀ i, seedCovariantDeriv e f φ x i ∈ normalSlice := (hsl a φ hug x hx).1
  have hB'eq : ∀ i, covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x i =
      seedCovariantDeriv e f φ x i + bifundamentalDoubletFirstRep.infinitesimalAction (a x i) (firstRepBasePointAtOne + φ x) := (hsl a φ hug x hx).2
  have hsplit : covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x =
      seedCovariantDeriv e f φ x + infinitesimalActionComponents (a x) firstRepBasePointAtOne + infinitesimalActionComponents (a x) (φ x) := by
    ext1 i
    rw [hB'eq i, PiLp.add_apply, PiLp.add_apply, infinitesimalActionComponents_apply, infinitesimalActionComponents_apply, map_add, add_assoc]
  have hc1 : covariantDeriv e (perturbedTwistedConnection e f a) φ x = seedCovariantDeriv e f φ x + infinitesimalActionComponents (a x) (φ x) := by
    ext1 i
    rw [PiLp.add_apply, infinitesimalActionComponents_apply, covariantDeriv_perturbedTwistedConnection]
  obtain ⟨-, u2, u3⟩ := hUG (a x) (φ x) (seedCovariantDeriv e f φ x) (covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x)
    (hug.mem_normalSlice x hx) n1 hB hB'eq
  have hα := u3 (hsol.principalSymbol_eq_zero x hx)
  have hid := divCovariantDeriv_norm_sq_eq hsc hW hV hSB hug hx
  have hX := sq_norm_sub_le_inner_cross (a x) (φ x) (seedCovariantDeriv e f φ x) hB
  rw [← hsplit, ← hc1] at hX
  have hwz := hWz 2 2 RepresentationSpace bifundamentalDoubletFirstRep e U (fun y => seedPotential e f y + a y) (quarterComplexGradient e f) (fun y => firstRepBasePointAtOne + φ y)
    hV hug.frame_isSmoothOn (hsA.add hug.contDiffOn_potential) hth (contDiffOn_const.add hug.contDiffOn_spinor)
    (fun y hy => by rw [firstOrderOperator_eq_principalSymbol]; exact hsol.principalSymbol_eq_zero y hy) x hx
  beta_reduce at hwz
  have hF : ∀ b, selfDualFieldStrength e (fun y => seedPotential e f y + a y) x b = quarterTwistSelfDualCurvature e f x b • diagonalImagUnit +
      lam x ^ 2 • (bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (firstRepBasePointAtOne + φ x) (firstRepBasePointAtOne + φ x) b - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne firstRepBasePointAtOne b) := by
    intro b
    rw [hsol.selfDualFieldStrength_eq x hx b, (hpt x hx).2.2.1 b]
  have hcv : lam x ^ 2 * (2 * m * ‖φ x‖ ^ 2 - 3 * momentMapBoundConstant * ‖φ x‖ ^ 3) -
      3 * diagonalActionBoundConstant * ‖quarterTwistSelfDualCurvature e f x‖ * ‖φ x‖ ^ 2 ≤ ⟪φ x, ∑ b, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b)
        (bifundamentalDoubletFirstRep.infinitesimalAction (selfDualFieldStrength e (fun y => seedPotential e f y + a y) x b) (firstRepBasePointAtOne + φ x) +
          e.twistSelfDualCurvature (quarterComplexGradient e f) x b • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + φ x))⟫ :=
    le_inner_sum_quaternionMul_curvature hS hV (hug.mem_normalSlice x hx) n2 (sq_nonneg (lam x)) (quarterTwistSelfDualCurvature e f x) _ hF
  have hY : lam x ^ 2 * (2 * m * ‖φ x‖ ^ 2 - 3 * momentMapBoundConstant * ‖φ x‖ ^ 3) -
      3 * diagonalActionBoundConstant * ‖quarterTwistSelfDualCurvature e f x‖ * ‖φ x‖ ^ 2 -
      ‖φ x‖ * (Kw * (‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖) * ‖covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x‖) ≤
      ⟪φ x, divCovariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x⟫ := by
    set Lp := divCovariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x
    set Cv := ∑ b, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits b)
        (bifundamentalDoubletFirstRep.infinitesimalAction (selfDualFieldStrength e (fun y => seedPotential e f y + a y) x b) (firstRepBasePointAtOne + φ x) +
          e.twistSelfDualCurvature (quarterComplexGradient e f) x b • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (firstRepBasePointAtOne + φ x))
    have h1 : ⟪φ x, Lp⟫ = ⟪φ x, Cv⟫ + ⟪φ x, Lp - Cv⟫ := by rw [inner_sub_right]; ring
    have h2 := abs_le.1 (abs_real_inner_le_norm (φ x) (Lp - Cv))
    have h3 : ‖φ x‖ * ‖Lp - Cv‖ ≤ ‖φ x‖ * (Kw * (‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖) *
        ‖covariantDeriv e (perturbedTwistedConnection e f a) (fun y => firstRepBasePointAtOne + φ y) x‖) := mul_le_mul_of_nonneg_left hwz (norm_nonneg _)
    linarith
  exact min_mul_sq_add_le_of_bounds (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (sq_nonneg _) hm hKu hKw hid hX hα u2 hY hs1 hs2

instance instFactNormSqDivCovariantDerivLowerBound
    [Fact DivCovariantDerivCurvatureEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact UnitaryGaugeNormComparison] [Fact ExistsSeedCoordinates] [Fact ScalarIdentities]
    [Fact SelfDualCurrentIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact NormSqDivCovariantDerivLowerBound := ⟨divCovariantDeriv_norm_sq_inequality_holds⟩

end MonopoleEquations
