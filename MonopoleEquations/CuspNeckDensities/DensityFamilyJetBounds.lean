import MonopoleEquations.CuspNeckDensities.NeckPotential
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


variable {P : LengthIndependentData}

theorem hasUniformDerivBounds_neckPotential [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderComp] [Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) :
    HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.neckPotential q) := by
  obtain ⟨c, c0, hc⟩ := exists_pos_le_deriv_lineNeckRescale hS.isAdmissible.isNeckCoordinate
  have k := constant_bounds hS
  have hA : 0 < P.constants.lengthOffset := by linarith
  have a4 := le_thickRadius hS
  have cst : ∀ (f : NeckChartParameters P → ℝ) (C : ℝ), (∀ i, |f i| ≤ C) → HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i _ => f i) :=
    fun f C h => hasUniformDerivBounds_const f C h
  have hm : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.rescaledLevel q) := by
    refine hasUniformDerivBounds_add (cst _ P.constants.lengthOffset fun i => ?_) (hasUniformDerivBounds_neckCoordinate_div_radius hS)
    have b := (i.modulus_pos_radius_pos hS).2.1
    rw [abs_of_pos (by positivity), div_le_iff₀ b]
    have := i.thickRadius_le_radius; nlinarith
  have hAl : ∀ i : NeckChartParameters P, 0 ≤ P.constants.lengthOffset / i.modulus ∧ P.constants.lengthOffset / i.modulus ≤ 1 := fun i => by
    have a := (i.modulus_pos_radius_pos hS).1
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ a]; have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := i.three_baseModulus_le_modulus; linarith
  have hden : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.invDenominator q) := by
    refine hasUniformDerivBounds_inv (c := 2 / 3) (by norm_num) (hasUniformDerivBounds_add (hasUniformDerivBounds_mul (cst (fun _ => 2) 2 (by simp))
      (hasUniformDerivBounds_exp_neg_sub (fun i => i.centreTime) (fun i => i.abs_time_sub_centreTime_le_one))) (cst _ 2 fun i => ?_)) ?_
    · rw [abs_of_nonneg (by linarith [(hAl i).1])]; linarith [(hAl i).2]
    · intro i x hx
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx
      subst hx
      have := (exp_neg_bounds_of_abs_le_one i.abs_time_sub_centreTime_le_one).1
      simp only [NeckChartParameters.decayFactor]
      linarith [(hAl i).1]
  have hz : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.sincArgument q) := by
    refine hasUniformDerivBounds_mul (hasUniformDerivBounds_mul hm (cst _ 1 fun i => ?_)) hden
    obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
    rw [abs_of_pos (by positivity), div_le_iff₀ a]; linarith [i.radius_le_modulus]
  have hz0 : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => i.sincArgumentBase q) := by
    refine hasUniformDerivBounds_mul (cst _ 1 fun i => ?_) hden
    rw [abs_of_nonneg (hAl i).1]; exact (hAl i).2
  have hLs : ∀ y ∈ Icc (0 : ℝ) (1 - c / 14), IsSmoothNear logSincPi y := fun y hy =>
    isSmoothNear_logSincPi (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h1 : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => logSincPi (i.sincArgument q)) :=
    hasUniformDerivBounds_comp_of_isCompact (F := logSincPi) (g := fun (i : NeckChartParameters P) q => i.sincArgument q) isCompact_Icc hLs hz (fun i x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx; subst hx; exact (i.bounds_at_basePoint hS c0 hc).2.1)
  have h2 : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => logSincPi (i.sincArgumentBase q)) :=
    hasUniformDerivBounds_comp_of_isCompact (F := logSincPi) (g := fun (i : NeckChartParameters P) q => i.sincArgumentBase q) isCompact_Icc hLs hz0 (fun i x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx; subst hx; exact (i.bounds_at_basePoint hS c0 hc).2.2.1)
  have h3 : HasUniformDerivBounds 15 (NeckChartParameters.basePointSet (P := P)) 1 (fun i q => Real.log (i.rescaledLevel q)) :=
    hasUniformDerivBounds_log (c := c / 2) (by positivity) hm (fun i x hx => by
      rw [NeckChartParameters.basePointSet, mem_singleton_iff] at hx; subst hx; exact (i.bounds_at_basePoint hS c0 hc).1)
  exact hasUniformDerivBounds_add (hasUniformDerivBounds_sub (hasUniformDerivBounds_add (hasUniformDerivBounds_mul (cst (fun _ => -2) 2 (by simp)) h3)
    (cst (fun _ => 2 * Real.log (P.constants.lengthOffset * neckRadiusRatio P)) _ (fun _ => le_rfl))) (hasUniformDerivBounds_mul (cst (fun _ => 2) 2 (by simp)) h1))
    (hasUniformDerivBounds_mul (cst (fun _ => 2) 2 (by simp)) h2)

theorem densityFamily_eventuallyEq_neckPotential [Fact NeckRescalingFamilyProperties] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) {l X ε τ₀ : ℝ} {ζ : ℂ} (c : IsNeckCentre P l ζ X ε) (i : NeckChartParameters P)
    (hl : i.modulus = l) (hτ : i.centreTime = τ₀)
    (hc : (X ≤ l ∧ i.radius = X ∧ i.perturbation = 1) ∨ (l < X ∧ i.radius = 2 * l - X ∧ i.perturbation = -1)) :
    densityFamily P l X ε τ₀ =ᶠ[𝓝 (i.time, i.discPoint)] i.neckPotential := by
  obtain ⟨a, b, -⟩ := i.modulus_pos_radius_pos hS
  obtain ⟨e, f⟩ := i.baseRadialFactor_bounds hS
  obtain ⟨r0, -, -⟩ := neckRadiusRatio_bounds hS
  have k := constant_bounds hS
  have hA : 0 < P.constants.lengthOffset := by linarith
  have e0 : 0 < ε := by linarith [(c.radius_bounds hS).1]
  have hcont : Continuous i.scaledRadius := by unfold NeckChartParameters.scaledRadius NeckChartParameters.radialFactor; fun_prop
  have p1 : 0 < i.scaledRadius (i.time, i.discPoint) := by show 0 < i.radius * i.baseRadialFactor; positivity
  have p2 : i.scaledRadius (i.time, i.discPoint) < 2 * i.modulus := by
    show i.radius * i.baseRadialFactor < 2 * i.modulus
    have := i.radius_le_modulus; nlinarith
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds p1), hcont.continuousAt.eventually (gt_mem_nhds p2)]
    with q q1 q2
  have pl' : 0 < modulusOfTime i.modulus i.centreTime q.1 := modulusOfTime_pos a
  have hmin : (0 : ℝ) ≤ min (2 * i.modulus) (2 * modulusOfTime i.modulus i.centreTime q.1) / 4 := by
    have : 0 ≤ min (2 * i.modulus) (2 * modulusOfTime i.modulus i.centreTime q.1) := le_min (by linarith) (by linarith)
    linarith
  have n0 : 0 ≤ i.neckCoordinate q := le_lineNeckRescale hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hmin q1.le
  have n1 : i.neckCoordinate q ≤ 2 * modulusOfTime i.modulus i.centreTime q.1 := by
    have := lineNeckRescale_le_sub hS.isAdmissible.isNeckCoordinate (show 0 < 2 * i.modulus by linarith) (show 0 < 2 * modulusOfTime i.modulus i.centreTime q.1 by linarith) hmin
      (x := i.scaledRadius q) (by linarith)
    rw [sub_zero] at this; exact this
  obtain ⟨z1, z2⟩ := i.sincArgument_eq hS q
  have hlam : ∃ lam, lineNeckRescale P.profile P.profileInv (2 * l) (2 * modulusOfTime l τ₀ q.1) (X - ε * q.2.re) = lam ∧ ε = neckRadiusRatio P * i.radius ∧
      (lam = i.neckCoordinate q ∨ lam = 2 * modulusOfTime i.modulus i.centreTime q.1 - i.neckCoordinate q) := by
    rcases hc with ⟨h, hY, hs⟩ | ⟨h, hY, hs⟩
    · obtain ⟨u, -, w⟩ := lineNeckRescale_eq_neckCoordinate_of_le hS c h i hl hY hs hτ q
      exact ⟨_, u, w, Or.inl rfl⟩
    · obtain ⟨u, -, w⟩ := lineNeckRescale_eq_sub_neckCoordinate_of_lt hS c h i hl hY hs hτ q
      exact ⟨_, u, w, Or.inr (by rw [hl, hτ])⟩
  obtain ⟨lam, g1, g2, g3⟩ := hlam
  simp only [densityFamily, densityAtModulus, densityOfHolomorphicCoord]
  rw [lineNeckRescale_sub_re_holomorphicCoordAtModulus e0.ne', g1, g2, scaleOfModulus, ← hl, ← hτ, selfInteractionTerm_add_farInteractionTerm_add_log_eq hA pl' n0 n1 b r0 g3, NeckChartParameters.neckPotential, z1, z2, NeckChartParameters.rescaledLevel]

theorem iteratedFDeriv_congr_of_eventuallyEq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ]) h.self_of_nhds n

theorem exists_jetBoundedOn_densityFamily [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderComp] [Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l ζ X ε τ₀, IsNeckCentre P l ζ X ε →
      JetBoundedOn 15 C (Icc (τ₀ - 1) (τ₀ + 1) ×ˢ ball (0 : ℂ) 1) (densityFamily P l X ε τ₀) := by
  obtain ⟨hsm, C, hC0, hC⟩ := hasUniformDerivBounds_neckPotential hS
  refine ⟨C + 1, by linarith, fun l ζ X ε τ₀ c q hq => ?_⟩
  obtain ⟨i, hl, hτ, hqi, hc⟩ := exists_neckChartParameters_mem_basePointSet hS c hq
  have hq' : q = (i.time, i.discPoint) := hqi
  have e : densityFamily P l X ε τ₀ =ᶠ[𝓝 q] i.neckPotential := by rw [hq']; exact densityFamily_eventuallyEq_neckPotential hS c i hl hτ hc
  constructor
  · have h1 := hsm i q hqi
    have h2 := e.eventually_nhds
    filter_upwards [h1, h2] with y y1 y2
    exact y1.congr_of_eventuallyEq y2
  · intro j hj
    have := hC i q hqi j hj
    simp only [Pi.one_apply, mul_one] at this
    rw [iteratedFDeriv_congr_of_eventuallyEq e j]
    linarith

end MonopoleEquations.LongNeckCharts
