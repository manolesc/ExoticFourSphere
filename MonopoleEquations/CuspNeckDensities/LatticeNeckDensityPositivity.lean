import MonopoleEquations.CuspNeckDensities.LatticePointNearNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeNeckDensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma traceSecondDeriv_latticeNeckDensity (UA : LatticeBumpSumProperties) (L : TraceSecondDerivRules) (P : LengthIndependentData) (hψ : IsSmoothConvexRamp P.transition) (hR : 0 < P.bumpRadius) {τ B : ℝ} {X : ℂ}
    (hX : (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, X) ∈ latticeBumpSumDomain) (hk : ContDiff ℝ ∞ (periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B))) :
    traceSecondDeriv (P.latticeNeckDensity τ B) X = traceSecondDeriv (latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B)) X +
      smoothStep (τ - 3) * deriv (deriv (periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B))) (X.re - P.neckPeriod τ B / 2) := by
  have hF : ContDiff ℝ ∞ (fun x => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (x - P.neckPeriod τ B / 2)) :=
    hk.comp (contDiff_id.sub contDiff_const)
  have hFd : deriv (deriv (fun x => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (x - P.neckPeriod τ B / 2))) =
      fun x => deriv (deriv (periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B))) (x - P.neckPeriod τ B / 2) := by
    have h1 : deriv (fun x => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (x - P.neckPeriod τ B / 2)) =
        fun x => deriv (periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B)) (x - P.neckPeriod τ B / 2) :=
      funext fun x => deriv_comp_sub_const _ _ _
    rw [h1]; funext x; exact deriv_comp_sub_const _ _ _
  have hFre : ContDiff ℝ ∞ (fun y : ℂ => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) :=
    hF.comp reCLM.contDiff
  have hsU := isSmoothNear_latticeBumpSum UA hψ hR hX
  have hsF : IsSmoothNear (fun y : ℂ => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) X :=
    Eventually.of_forall fun y => hFre.contDiffAt
  have hsK : IsSmoothNear (fun y : ℂ => smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) X :=
    Eventually.of_forall fun y => (contDiff_const.mul hFre).contDiffAt
  have hsC : IsSmoothNear (fun _ : ℂ => P.massConst) X := Eventually.of_forall fun y => contDiffAt_const
  have hsUK : IsSmoothNear (fun y => latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) y +
      smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) X :=
    (hsU.and hsK).mono fun y h => h.1.add h.2
  have e : P.latticeNeckDensity τ B = fun y => (fun y => latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) y +
      smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) y + (fun _ => P.massConst) y := rfl
  rw [e, (L.traceSecondDeriv_add_sub hsUK hsC).1, L.traceSecondDeriv_const, add_zero, (L.traceSecondDeriv_add_sub hsU hsK).1, L.traceSecondDeriv_const_mul _ hsF]
  rw [traceSecondDeriv_comp_re L hF X, hFd]

theorem traceSecondDerivLatticeNeckDensityPos_of_profile_bounds (UA : LatticeBumpSumProperties) (L : TraceSecondDerivRules) (P : LengthIndependentData) (hψ : IsSmoothConvexRamp P.transition) (hl0 : 100 ≤ P.baseModulus) (hss : 1 ≤ P.sliceParam)
    (hB0 : 0 ≤ P.baseBound) {C : ℝ} (hC : 0 < C)
    (hkd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => periodicCosecantProfile P.smoothing P.sliceParam q.1 q.2) {q | 4 < q.1})
    (hkap : ∀ Q, 4 < Q → (∀ x (j : ℤ), periodicCosecantProfile P.smoothing P.sliceParam Q (x + j * Q) = periodicCosecantProfile P.smoothing P.sliceParam Q x) ∧
      (∀ x, -(C / P.sliceParam) ≤ deriv (deriv (periodicCosecantProfile P.smoothing P.sliceParam Q)) x) ∧
      ∀ x, 1 < x → x < Q - 1 → 0 < deriv (deriv (periodicCosecantProfile P.smoothing P.sliceParam Q)) x)
    {c0 : ℝ} (hc0 : ∀ z : ℂ, P.baseModulus / 8 ≤ ‖z‖ → ‖z‖ ≤ P.baseModulus / 2 + 8 → c0 ≤ traceSecondDeriv (logPoleBump P.transition P.bumpRadius) z)
    (hcs : C / P.sliceParam < c0) : P.TraceSecondDerivLatticeNeckDensityPos := by
  intro τ B hD X hX
  have hB : 0 ≤ B := hB0.trans hD.1
  have hR : 0 < P.bumpRadius := by unfold LengthIndependentData.bumpRadius; linarith
  have hb0 : 0 ≤ smoothStep (τ - 4) := Real.smoothTransition.nonneg _
  have hper : P.neckPeriod τ B = P.baseModulus / 2 + smoothStep (τ - 4) * B := rfl
  have hper4 : 4 < P.neckPeriod τ B := by rw [hper]; nlinarith
  have hk := contDiff_periodicCosecantProfile_of_contDiffOn hkd hper4
  obtain ⟨hkp, hklo, hkpos⟩ := hkap _ hper4
  rw [traceSecondDeriv_latticeNeckDensity UA L P hψ hR hX hk]
  obtain ⟨-, -, hbump, hU⟩ := UA P.transition P.bumpRadius hψ hR
  have hne : (P.secondPeriod τ B * conj (P.firstPeriod τ B)).im ≠ 0 := hX.1
  obtain ⟨-, -, -, -, hUz, -⟩ := hU _ _ _ hne
  obtain ⟨-, hUl0, hUb, -⟩ := hUz X hX
  by_cases h3 : smoothStep (τ - 3) = 0
  · rw [h3, zero_mul, add_zero]
    have hτ : τ ≤ 4 := by
      by_contra h; push_neg at h
      have : smoothStep (τ - 3) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [this] at h3; exact one_ne_zero h3
    have hb : smoothStep (τ - 4) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    obtain ⟨m, hm⟩ := exists_norm_sub_latticePoint_le_half_add_pi (a := P.baseModulus) (c := smoothStep (τ - 2) * P.baseModulus / 2) (q := P.basePuncture) (by linarith) X
    have he1 : P.firstPeriod τ B = (P.baseModulus : ℂ) := by simp [LengthIndependentData.firstPeriod, hb]
    have he2 : P.secondPeriod τ B = ((smoothStep (τ - 2) * P.baseModulus / 2 : ℝ) : ℂ) + 2 * π * I := by simp [LengthIndependentData.secondPeriod, hb]
    have hp : P.polePosition τ B = (P.basePuncture : ℂ) := by simp [LengthIndependentData.polePosition, hb]
    have hz0 : X - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m ≠ 0 := sub_ne_zero.2 (hX.2 m).1
    have h1 := (hUb m).1
    rw [he1, he2, hp] at h1 hz0 ⊢
    have hpos := (hbump _ hz0).2.2.1 (by unfold LengthIndependentData.bumpRadius; linarith [Real.pi_lt_four])
    linarith
  · have hs3 : 0 < smoothStep (τ - 3) := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm h3)
    have hs31 : smoothStep (τ - 3) ≤ 1 := Real.smoothTransition.le_one _
    have hτ : 3 < τ := by
      by_contra h; push_neg at h; exact h3 (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hs : smoothStep (τ - 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hper0 : 0 < P.neckPeriod τ B := by linarith
    have hj1 : (⌊(X.re - P.neckPeriod τ B / 2) / P.neckPeriod τ B⌋ : ℝ) * P.neckPeriod τ B ≤ X.re - P.neckPeriod τ B / 2 := by
      have := Int.floor_le ((X.re - P.neckPeriod τ B / 2) / P.neckPeriod τ B)
      rwa [le_div_iff₀ hper0] at this
    have hj2 : X.re - P.neckPeriod τ B / 2 < ((⌊(X.re - P.neckPeriod τ B / 2) / P.neckPeriod τ B⌋ : ℝ) + 1) * P.neckPeriod τ B := by
      have := Int.lt_floor_add_one ((X.re - P.neckPeriod τ B / 2) / P.neckPeriod τ B)
      rwa [div_lt_iff₀ hper0] at this
    set j : ℤ := ⌊(X.re - P.neckPeriod τ B / 2) / P.neckPeriod τ B⌋ with hjdef
    by_cases hmid : 1 < X.re - P.neckPeriod τ B / 2 - j * P.neckPeriod τ B ∧
        X.re - P.neckPeriod τ B / 2 - j * P.neckPeriod τ B < P.neckPeriod τ B - 1
    · have hpos := hkpos _ hmid.1 hmid.2
      have hpd := deriv_deriv_add_period (f := periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B)) (a := j * P.neckPeriod τ B) (fun y => hkp y j)
        (X.re - P.neckPeriod τ B / 2 - j * P.neckPeriod τ B)
      rw [sub_add_cancel] at hpd
      rw [hpd]
      have := mul_pos hs3 hpos
      linarith
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, |X.re - P.neckPeriod τ B / 2 - n * P.neckPeriod τ B| ≤ 1 := by
        by_cases h1 : X.re - P.neckPeriod τ B / 2 - j * P.neckPeriod τ B ≤ 1
        · exact ⟨j, by rw [abs_le]; constructor <;> linarith⟩
        · have h2 : P.neckPeriod τ B - 1 ≤ X.re - P.neckPeriod τ B / 2 - j * P.neckPeriod τ B := by
            by_contra h; push_neg at h; exact hmid ⟨by linarith, h⟩
          exact ⟨j + 1, by push_cast; rw [abs_le]; constructor <;> linarith⟩
      have he1 : P.firstPeriod τ B = ((2 * P.neckPeriod τ B : ℝ) : ℂ) := by
        rw [hper]; simp only [LengthIndependentData.firstPeriod]; push_cast; ring
      have he2 : P.secondPeriod τ B = (P.neckPeriod τ B : ℂ) + 2 * π * I := by
        rw [hper]; simp only [LengthIndependentData.secondPeriod, hs]; push_cast; ring
      have hp : P.polePosition τ B = ((P.basePuncture + smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) := rfl
      obtain ⟨hs00, hs01⟩ := puncturePos_nonneg_and_le_one P.baseModulus (by linarith)
      have hs00' : 0 ≤ P.basePuncture := hs00
      have hs01' : P.basePuncture ≤ 1 := hs01
      have hd : |P.neckPeriod τ B / 2 - (P.basePuncture + smoothStep (τ - 4) * B / 2)| = P.baseModulus / 4 - P.basePuncture := by
        rw [hper, abs_of_nonneg] <;> [ring; linarith]
      have hk2 := hklo (X.re - P.neckPeriod τ B / 2)
      have hm1 : smoothStep (τ - 3) * (-(C / P.sliceParam)) ≤
          smoothStep (τ - 3) * deriv (deriv (periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B))) (X.re - P.neckPeriod τ B / 2) :=
        mul_le_mul_of_nonneg_left hk2 hs3.le
      have hCs : 0 < C / P.sliceParam := div_pos hC (by linarith)
      have hm2 : -(C / P.sliceParam) ≤ smoothStep (τ - 3) * (-(C / P.sliceParam)) := by nlinarith
      obtain ⟨m, hm | hm⟩ := exists_norm_sub_latticePoint_near_neck_middle (per := P.neckPeriod τ B) (pr := P.basePuncture + smoothStep (τ - 4) * B / 2) X n hn
      · have h1 := (hUb m).1
        rw [he1, he2, hp] at h1 ⊢
        rw [hd] at hm
        have hc := hc0 _ (le_trans (by linarith) hm.1) (le_trans hm.2 (by linarith [Real.pi_lt_four]))
        linarith
      · have h1 := (hUb m).2
        have e : X + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m =
            X + ((P.basePuncture + smoothStep (τ - 4) * B / 2 : ℝ) : ℂ) - latticePoint ((2 * P.neckPeriod τ B : ℝ) : ℂ)
              ((P.neckPeriod τ B : ℂ) + 2 * π * I) m := by rw [he1, he2, hp]
        rw [e] at h1
        rw [he1, he2, hp] at h1 ⊢
        rw [hd] at hm
        have hc := hc0 _ (le_trans (by linarith) hm.1) (le_trans hm.2 (by linarith [Real.pi_lt_four]))
        linarith

end MonopoleEquations.LatticeNeckDensityPositivity

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LatticeNeckDensityPositivity

theorem eventuallyPotentialGradientPos_holds [Fact LatticeBumpSumProperties] [Fact PeriodicCosecantProfileProperties] [Fact TraceSecondDerivRules] : EventuallyPotentialGradientPos := by
  have UA : LatticeBumpSumProperties := Fact.out
  have KA : PeriodicCosecantProfileProperties := Fact.out
  have L : TraceSecondDerivRules := Fact.out
  unfold EventuallyPotentialGradientPos EventuallyInChoiceOrder
  refine Eventually.of_forall fun c tw G Gi ρ ψ sm _ _ hψ hsm => ?_
  obtain ⟨C, hC, hK⟩ := KA sm hsm
  rw [eventually_sequentialChoiceFilter_iff]
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with l0 hl0
  obtain ⟨c0, hc0, hc0b⟩ := exists_pos_le_traceSecondDeriv_logPoleBump_of_annulus UA L hψ (R := l0 + 10) (a := l0 / 8) (b := l0 / 2 + 8)
    (by linarith) (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (max 1 (C / c0 + 1))] with ss hss
  refine Eventually.of_forall fun Mc => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B0 hB0
  have hss1 : 1 ≤ ss := le_trans (le_max_left _ _) hss
  have hss2 : C / c0 + 1 ≤ ss := le_trans (le_max_right _ _) hss
  obtain ⟨hkd, hkap⟩ := hK ss hss1
  refine traceSecondDerivLatticeNeckDensityPos_of_profile_bounds UA L _ hψ hl0 hss1 hB0 hC hkd
    (fun Q hQ => ⟨(hkap Q hQ).2.1, (hkap Q hQ).2.2.2.2.1, (hkap Q hQ).2.2.2.2.2⟩) (c0 := c0) hc0b ?_
  have h1 : C / c0 < ss := by linarith
  rw [div_lt_iff₀ hc0] at h1
  show C / ss < c0
  rw [div_lt_iff₀ (by linarith)]; linarith

instance instFactGluedDensityPos [Fact LatticeBumpSumProperties] [Fact PeriodicCosecantProfileProperties] [Fact TraceSecondDerivRules] :
    Fact EventuallyPotentialGradientPos := ⟨eventuallyPotentialGradientPos_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
