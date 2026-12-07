import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DiscSolutionRegularity

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by simp [planeComplexCoord, complexEmbedding]

theorem norm_fst_le_norm (y : EquationSpace) : ‖y.fst‖ ≤ ‖y‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 y
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖y.snd‖]) (norm_nonneg _) |>.2

theorem DiscSolution.mono {t₀ t' U₀ b b' : ℝ} {z₀ : ℂ} {c : ℂ → FieldSpace} {e : ℂ → BoundedPolynomialMap} (hb : b ≤ b')
    (h : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e) : SmallDefectDiscSolution t₀ t' U₀ b' z₀ c e :=
  ⟨h.contDiffOn_field, h.contDiffOn_perturbation, h.isEquivariant, fun i hi x hx => (h.iteratedFDerivBoundedOn_perturbation i hi x hx).trans hb, h.perturbedEquations_eq_zero_and_norm_le, h.integrableOn_defectDensity, h.integral_defectDensity_le.trans hb⟩

theorem exists_norm_eval_le_mul_norm [Fact PerturbationCombinationSmallness] (U₀ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (q : BoundedPolynomialMap) (v : MatterSpace), ‖v‖ ≤ U₀ → ‖q.eval v‖ ≤ C * ‖q‖ := by
  obtain ⟨C, hC⟩ := ((Fact.out : PerturbationCombinationSmallness) 0 0 0 0 (fun j => j.elim0) (fun j => j.elim0)).2.2 U₀
  exact ⟨max C 0, le_max_right _ _, fun q v hv =>
    (hC q v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

theorem norm_imaginaryUnit_add_momentMap_le [Fact NormalizedMetricIdentities] {t₀ t' U₀ b η C : ℝ} {z₀ : ℂ} {c : ℂ → FieldSpace} {e : ℂ → BoundedPolynomialMap} (hC0 : 0 ≤ C)
    (hC : ∀ (q : BoundedPolynomialMap) (v : MatterSpace), ‖v‖ ≤ U₀ → ‖q.eval v‖ ≤ C * ‖q‖) (h : SmallDefectDiscSolution t₀ t' U₀ b z₀ c e)
    (hη : ∀ i j, ‖curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z₀) i j (spinorField c z₀)‖ ≤ η)
    (k : Fin 3) :
    ‖(if k = 0 then imaginaryUnitAction 0 (spinorField c z₀) else 0) + infinitesimalRepresentation (scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField c z₀) (spinorField c z₀) k) (spinorField c z₀)‖ ≤
      2 * η + ‖infinitesimalRepresentation‖ * (C * b) * U₀ := by
  have hz : z₀ ∈ ball z₀ 5 := mem_ball_self (by norm_num)
  have hU : ‖spinorField c z₀‖ ≤ U₀ := (h.perturbedEquations_eq_zero_and_norm_le z₀ hz).2
  obtain ⟨-, hA⟩ := (Fact.out : NormalizedMetricIdentities) z₀
  obtain ⟨hE, -, -, -, hR⟩ := hA c (ball z₀ 5) isOpen_ball h.contDiffOn_field z₀ hz
  have hR := hR k (spinorField c z₀)
  have hsol : fieldEquations (doubletCouplings t₀ t') (normalizedHyperbolicProductMetric z₀) c z₀ = (e z₀).eval (c z₀).snd := by
    rw [hE]; exact sub_eq_zero.mp (h.perturbedEquations_eq_zero_and_norm_le z₀ hz).1
  have hF : selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z₀) k =
      scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField c z₀) (spinorField c z₀) k + ((e z₀).eval (spinorField c z₀)).fst k := by
    have h1 := congrArg (fun y : EquationSpace => y.fst k) hsol
    simp only [fieldEquations, QuaternionicRepresentation.curvatureResidual, liftedSpinor, complexCoord_complexEmbedding] at h1
    have h2 : (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z₀) - bifundamentalDoubletFirstRep.scaledMomentMap (doubletCouplings t₀ t') (c z₀).snd (c z₀).snd) k =
      selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z₀) k - scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField c z₀) (spinorField c z₀) k := rfl
    have h3 : selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z₀) k - scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField c z₀) (spinorField c z₀) k =
      ((e z₀).eval (spinorField c z₀)).fst k := h2.symm.trans h1
    rw [← h3]; abel
  have hE' : ‖((e z₀).eval (spinorField c z₀)).fst k‖ ≤ C * b := by
    have h1 : ‖e z₀‖ ≤ b := by
      have := h.iteratedFDerivBoundedOn_perturbation 0 (by norm_num) z₀ hz
      simpa using this
    calc ‖((e z₀).eval (spinorField c z₀)).fst k‖ ≤ ‖((e z₀).eval (spinorField c z₀)).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖(e z₀).eval (spinorField c z₀)‖ := norm_fst_le_norm _
      _ ≤ C * ‖e z₀‖ := hC _ _ hU
      _ ≤ C * b := mul_le_mul_of_nonneg_left h1 hC0
  have hρ : ‖infinitesimalRepresentation (((e z₀).eval (spinorField c z₀)).fst k) (spinorField c z₀)‖ ≤ ‖infinitesimalRepresentation‖ * (C * b) * U₀ := by
    refine (ContinuousLinearMap.le_opNorm₂ infinitesimalRepresentation _ _).trans ?_
    have h0 : 0 ≤ C * b := (norm_nonneg _).trans hE'
    gcongr
  set R := curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z₀) with hRdef
  have hX : ‖(![R 0 1 (spinorField c z₀) + R 2 3 (spinorField c z₀), R 0 2 (spinorField c z₀) + R 3 1 (spinorField c z₀),
      R 0 3 (spinorField c z₀) + R 1 2 (spinorField c z₀)] k : MatterSpace)‖ ≤ 2 * η := by
    fin_cases k
    · exact (norm_add_le _ _).trans (by linarith [hη 0 1, hη 2 3])
    · exact (norm_add_le _ _).trans (by linarith [hη 0 2, hη 3 1])
    · exact (norm_add_le _ _).trans (by linarith [hη 0 3, hη 1 2])
  have hY : (if k = 0 then imaginaryUnitAction 0 (spinorField c z₀) else 0) + infinitesimalRepresentation (scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField c z₀) (spinorField c z₀) k) (spinorField c z₀) =
      (![R 0 1 (spinorField c z₀) + R 2 3 (spinorField c z₀), R 0 2 (spinorField c z₀) + R 3 1 (spinorField c z₀),
        R 0 3 (spinorField c z₀) + R 1 2 (spinorField c z₀)] k : MatterSpace) - infinitesimalRepresentation (((e z₀).eval (spinorField c z₀)).fst k) (spinorField c z₀) := by
    have hR' : (![R 0 1 (spinorField c z₀) + R 2 3 (spinorField c z₀), R 0 2 (spinorField c z₀) + R 3 1 (spinorField c z₀),
        R 0 3 (spinorField c z₀) + R 1 2 (spinorField c z₀)] k : MatterSpace) = (if k = 0 then imaginaryUnitAction 0 (spinorField c z₀) else 0) +
        infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z₀) k) (spinorField c z₀) := hR
    rw [hR', hF, map_add, add_apply]; abel
  rw [hY]
  exact (norm_sub_le _ _).trans (add_le_add hX hρ)

end DiscSolutionRegularity
open DiscSolutionRegularity

theorem farDiscNearOrbitBounds_holds [Fact FarDiscJetBounds] [Fact FarDiscSmallnessOfJetBounds] [Fact NormalizedMetricIdentities] [Fact DefectZeroSetEstimates] [Fact PerturbationCombinationSmallness] : FarDiscNearOrbitBounds := by
  intro t₀ t' h₁ h₂ U₀
  obtain ⟨T, b₀, hb₀, hJ⟩ := (Fact.out : FarDiscJetBounds) t₀ t' h₁ h₂ U₀
  obtain ⟨⟨κ, hκ, hc1⟩, hc2, -⟩ := (Fact.out : DefectZeroSetEstimates) t₀ t' h₁ h₂
  obtain ⟨C, hC0, hC⟩ := exists_norm_eval_le_mul_norm U₀
  refine ⟨(1 + U₀) / κ, fun δ hδ => ?_⟩
  obtain ⟨b₁, hb₁, hN⟩ := hc2 δ hδ
  obtain ⟨η, hη0, hη1, hηκ, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2 * η ≤ κ ∧ 4 * η ≤ b₁ :=
    ⟨min 1 (min (κ / 2) (b₁ / 4)), by positivity, min_le_left _ _,
      by linarith [(min_le_right 1 (min (κ / 2) (b₁ / 4))).trans (min_le_left _ _)],
      by linarith [(min_le_right 1 (min (κ / 2) (b₁ / 4))).trans (min_le_right _ _)]⟩
  obtain ⟨b₂, hb₂, hS⟩ := (Fact.out : FarDiscSmallnessOfJetBounds) t₀ t' h₁ h₂ U₀ T η hη0
  have hK : 0 ≤ ‖infinitesimalRepresentation‖ * C * |U₀| := by positivity
  have hD : 0 < 2 * (1 + ‖infinitesimalRepresentation‖ * C * |U₀|) := by positivity
  refine ⟨min (min b₀ b₂) (b₁ / (2 * (1 + ‖infinitesimalRepresentation‖ * C * |U₀|))), by positivity, fun z₀ c e h => ?_⟩
  set b := min (min b₀ b₂) (b₁ / (2 * (1 + ‖infinitesimalRepresentation‖ * C * |U₀|))) with hb
  have hbb₀ : b ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hbb₂ : b ≤ b₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hb0 : 0 < b := by positivity
  have hbD : b * (2 * (1 + ‖infinitesimalRepresentation‖ * C * |U₀|)) ≤ b₁ := (le_div_iff₀ hD).mp (min_le_right _ _)
  obtain ⟨hok, hjet⟩ := hJ b hbb₀ z₀ c e h
  obtain ⟨n1, n2, n3, n4⟩ := hS z₀ c e (DiscSolution.mono hbb₂ h) hok hjet
  have hz : z₀ ∈ ball z₀ 5 := mem_ball_self (by norm_num)
  have hU : ‖spinorField c z₀‖ ≤ U₀ := (h.perturbedEquations_eq_zero_and_norm_le z₀ hz).2
  have hU0 : 0 ≤ U₀ := (norm_nonneg _).trans hU
  rw [abs_of_nonneg hU0] at hbD hK
  have hfree : doubletFirstDefect t₀ t' (spinorField c z₀) + (‖spinorField c z₀‖ ^ 2 - 3) ^ 2 / 3 ≤ κ := by
    have h1 : (‖spinorField c z₀‖ ^ 2 - 3) ^ 2 ≤ η ^ 2 := sq_le_sq' (abs_le.mp n3).1 (abs_le.mp n3).2
    nlinarith
  obtain ⟨-, hA⟩ := (Fact.out : NormalizedMetricIdentities) z₀
  obtain ⟨-, -, -, ⟨hr1, hr3⟩, -⟩ := hA c (ball z₀ 5) isOpen_ball h.contDiffOn_field z₀ hz
  have hbound : ∀ ξ : GaugeAlgebra, ‖infinitesimalRepresentation ξ (spinorField c z₀)‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z₀‖ + ‖spinorField c z₀‖ → ‖ξ‖ ≤ (1 + U₀) / κ := by
    intro ξ hξ
    rw [le_div_iff₀ hκ]
    have := hc1 _ hfree ξ
    linarith
  refine ⟨hN _ (by linarith) (by linarith) fun k => ?_, hbound _ hr1, hbound _ hr3⟩
  have h3 : ‖infinitesimalRepresentation‖ * (C * b) * U₀ = ‖infinitesimalRepresentation‖ * C * U₀ * b := by ring
  refine (norm_imaginaryUnit_add_momentMap_le hC0 hC h n4 k).trans ?_
  rw [h3]
  nlinarith

theorem smallDefectNearSeedOrbit_holds [Fact FarDiscJetBounds] [Fact FarDiscSmallnessOfJetBounds] [Fact NormalizedMetricIdentities] [Fact DefectZeroSetEstimates] [Fact PerturbationCombinationSmallness] : NearSeedOrbitOfSmallDefectOnDisc := by
  intro t₀ t' h₁ h₂ δ hδ U₀
  obtain ⟨M, hM⟩ := farDiscNearOrbitBounds_holds t₀ t' h₁ h₂ U₀
  obtain ⟨b, hb, h⟩ := hM δ hδ
  exact ⟨b, hb, fun z₀ c e a₁ a₂ a₃ a₄ a₅ a₆ a₇ => (h z₀ c e ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩).1⟩

instance instFactFarDiscNearOrbitBounds [Fact FarDiscJetBounds] [Fact FarDiscSmallnessOfJetBounds]
    [Fact NormalizedMetricIdentities] [Fact DefectZeroSetEstimates] [Fact PerturbationCombinationSmallness] : Fact FarDiscNearOrbitBounds := ⟨farDiscNearOrbitBounds_holds⟩
instance instFactSmallDefectNearSeedOrbit [Fact FarDiscJetBounds] [Fact FarDiscSmallnessOfJetBounds]
    [Fact NormalizedMetricIdentities] [Fact DefectZeroSetEstimates] [Fact PerturbationCombinationSmallness] : Fact NearSeedOrbitOfSmallDefectOnDisc := ⟨smallDefectNearSeedOrbit_holds⟩
end MonopoleEquations
