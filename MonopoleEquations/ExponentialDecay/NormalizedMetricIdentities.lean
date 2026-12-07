import MonopoleEquations.ExponentialDecay.HyperbolicProductConnectionForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductCurvature
open PlanarFieldEquations

theorem logConformalFactor_hyperbolicPlaneProductMetric (w : ℂ) : hyperbolicPlaneProductMetric.logConformalFactor w = 0 := rfl
theorem derivs_logConformalFactor_hyperbolicPlaneProductMetric (z : ℂ) : derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor z = 0 ∧ derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor z = 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [hyperbolicPlaneProductMetric])

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (p q : OrthogonalSum W W') (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; congr 1; exact Prod.ext h1 h2

theorem piLp_ext {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p q : PiLp 2 fun _ : ι => W) (h : ∀ i, p i = q i) : p = q := (WithLp.ext_iff 2).2 (funext h)

variable (z₀ z : ℂ) (c : ℂ → FieldSpace)

theorem scaledChiralOperator_normalizedHyperbolicProductMetric (f : ℂ → MatterSpace) : scaledChiralOperator (normalizedHyperbolicProductMetric z₀) c f z = scaledChiralOperator hyperbolicPlaneProductMetric c f z := by
  unfold scaledChiralOperator; rw [(derivs_logConformalWarpProduct_normalizedHyperbolicMetric z₀ z).1, (derivs_logConformalWarpProduct_normalizedHyperbolicMetric z₀ z).2, (derivs_logConformalWarpProduct_hyperbolicPlaneProductMetric z).1, (derivs_logConformalWarpProduct_hyperbolicPlaneProductMetric z).2]; rfl
theorem curvatureReFirstFiber_normalizedHyperbolicProductMetric : curvatureReFirstFiber (normalizedHyperbolicProductMetric z₀) c z = curvatureReFirstFiber hyperbolicPlaneProductMetric c z := by unfold curvatureReFirstFiber; rw [(derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).1]; rfl
theorem curvatureImFirstFiber_normalizedHyperbolicProductMetric : curvatureImFirstFiber (normalizedHyperbolicProductMetric z₀) c z = curvatureImFirstFiber hyperbolicPlaneProductMetric c z := by unfold curvatureImFirstFiber; rw [(derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).2]; rfl
theorem curvatureReSecondFiber_normalizedHyperbolicProductMetric : curvatureReSecondFiber (normalizedHyperbolicProductMetric z₀) c z = curvatureReSecondFiber hyperbolicPlaneProductMetric c z := by unfold curvatureReSecondFiber; rw [(derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).1]; rfl
theorem curvatureImSecondFiber_normalizedHyperbolicProductMetric : curvatureImSecondFiber (normalizedHyperbolicProductMetric z₀) c z = curvatureImSecondFiber hyperbolicPlaneProductMetric c z := by unfold curvatureImSecondFiber; rw [(derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).2]; rfl
theorem curvatureReIm_normalizedHyperbolicProductMetric : curvatureReIm (normalizedHyperbolicProductMetric z₀) c z = curvatureReIm hyperbolicPlaneProductMetric c z := rfl

variable [Fact FieldEquationsCoordFormulas] [Fact InterpolatedMetricFamilyProperties]

theorem fieldEquations_normalizedHyperbolicProductMetric (hcz : DifferentiableAt ℝ c z) (t : GaugeFactor 2 2 → ℝ) : fieldEquations t (normalizedHyperbolicProductMetric z₀) c z = fieldEquations t hyperbolicPlaneProductMetric c z := by
  have hH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  obtain ⟨N1, N2, N3, N4, -⟩ := (Fact.out : FieldEquationsCoordFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀) t c z trivial hcz
  obtain ⟨H1, H2, H3, H4, -⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH t c z trivial hcz
  simp only [logConformalFactor_normalizedHyperbolicProductMetric, logConformalFactor_hyperbolicPlaneProductMetric, mul_zero, Real.exp_zero, one_smul] at N1 N2 N3 N4 H1 H2 H3 H4
  apply orthogonalSum_ext
  · apply piLp_ext; intro i; fin_cases i
    · show (fieldEquations t (normalizedHyperbolicProductMetric z₀) c z).fst 0 = (fieldEquations t hyperbolicPlaneProductMetric c z).fst 0
      rw [N2, H2, curvatureReFirstFiber_normalizedHyperbolicProductMetric, curvatureImSecondFiber_normalizedHyperbolicProductMetric]
    · show (fieldEquations t (normalizedHyperbolicProductMetric z₀) c z).fst 1 = (fieldEquations t hyperbolicPlaneProductMetric c z).fst 1
      rw [N3, H3, curvatureReIm_normalizedHyperbolicProductMetric]
    · show (fieldEquations t (normalizedHyperbolicProductMetric z₀) c z).fst 2 = (fieldEquations t hyperbolicPlaneProductMetric c z).fst 2
      rw [N4, H4, curvatureReSecondFiber_normalizedHyperbolicProductMetric, curvatureImFirstFiber_normalizedHyperbolicProductMetric]
  · rw [N1, H1, scaledChiralOperator_normalizedHyperbolicProductMetric]

theorem spinorCovariantDeriv_normalizedHyperbolicProductMetric (hcz : DifferentiableAt ℝ c z) (hph : DifferentiableAt ℝ (spinorField c) z) :
    spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z := by
  have hH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  obtain ⟨-, -, -, -, -, -, -, N8⟩ := (Fact.out : FieldEquationsCoordFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀) 1 c z trivial hcz
  obtain ⟨-, -, -, -, -, -, -, H8⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH 1 c z trivial hcz
  obtain ⟨-, N0, N2, N1, N3⟩ := N8 (spinorField c) hph
  obtain ⟨-, H0, H2, H1, H3⟩ := H8 (spinorField c) hph
  simp only [logConformalFactor_normalizedHyperbolicProductMetric, logConformalFactor_hyperbolicPlaneProductMetric, neg_zero, Real.exp_zero, one_smul] at N0 N1 N2 N3 H0 H1 H2 H3
  apply piLp_ext; intro i; fin_cases i
  · show spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z 0 = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 0
    rw [N0, H0, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logConformalFactor_hyperbolicPlaneProductMetric z).2]; rfl
  · show spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z 1 = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 1
    rw [N1, H1, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).1, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).2]
  · show spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z 2 = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 2
    rw [N2, H2, (derivs_logConformalFactor_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logConformalFactor_hyperbolicPlaneProductMetric z).1]; rfl
  · show spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z 3 = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 3
    rw [N3, H3, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).1, (derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric z₀ z).2, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).1, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).2]

theorem antiSelfDualFieldStrength_normalizedHyperbolicProductMetric (hcz : DifferentiableAt ℝ c z) :
    antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) := by
  have hH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  obtain ⟨-, -, -, -, N5, N6, N7, -⟩ := (Fact.out : FieldEquationsCoordFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀) 1 c z trivial hcz
  obtain ⟨-, -, -, -, H5, H6, H7, -⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH 1 c z trivial hcz
  simp only [logConformalFactor_normalizedHyperbolicProductMetric, logConformalFactor_hyperbolicPlaneProductMetric, mul_zero, Real.exp_zero, one_smul] at N5 N6 N7 H5 H6 H7
  apply piLp_ext; intro i; fin_cases i
  · show antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 0 = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) 0
    rw [N5, H5, curvatureReFirstFiber_normalizedHyperbolicProductMetric, curvatureImSecondFiber_normalizedHyperbolicProductMetric]
  · show antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1
    rw [N6, H6, curvatureReIm_normalizedHyperbolicProductMetric]
  · show antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 2 = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) 2
    rw [N7, H7, curvatureReSecondFiber_normalizedHyperbolicProductMetric, curvatureImFirstFiber_normalizedHyperbolicProductMetric]

theorem norm_imaginaryUnitAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (k : Fin 3) (v : MatterSpace) : ‖imaginaryUnitAction k v‖ = ‖v‖ := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hs : star (imaginaryUnits k) * imaginaryUnits k = 1 := by fin_cases k <;> ext <;> simp [imaginaryUnits]
  have h : ‖imaginaryUnitAction k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    unfold imaginaryUnitAction
    rw [hV.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hV.quaternionMul_mul, hs, hV.quaternionMul_one]; rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have := (Real.tanh_sq_lt_one x).le
  nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]

theorem norm_le_of_eq_add_half_imaginaryUnitAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (n r : MatterSpace) (a : ℝ) (φ : MatterSpace) (ha : |a| ≤ 1)
    (h : n = r + (1 / 2 : ℝ) • (a • imaginaryUnitAction 0 φ - (0 : ℝ) • imaginaryUnitAction 2 φ) ∨ n = r + (1 / 2 : ℝ) • (a • imaginaryUnitAction 0 φ + (0 : ℝ) • imaginaryUnitAction 2 φ)) :
    ‖r‖ ≤ ‖n‖ + ‖φ‖ := by
  have key : ‖n - r‖ ≤ ‖φ‖ := by
    rcases h with h | h <;> rw [h, add_sub_cancel_left] <;>
      simp only [zero_smul, sub_zero, add_zero, norm_smul, norm_imaginaryUnitAction, Real.norm_eq_abs] <;>
      nlinarith [norm_nonneg φ, abs_nonneg a, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc ‖r‖ = ‖n - (n - r)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖n‖ + ‖n - r‖ := norm_sub_le _ _
    _ ≤ ‖n‖ + ‖φ‖ := by linarith

theorem norm_gaugeAction_fiberPotentials_le [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (hcz : DifferentiableAt ℝ c z) (hph : DifferentiableAt ℝ (spinorField c) z) :
    ‖infinitesimalRepresentation (firstFiberPotential c z) (spinorField c z)‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ + ‖spinorField c z‖ ∧
    ‖infinitesimalRepresentation (secondFiberPotential c z) (spinorField c z)‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ + ‖spinorField c z‖ := by
  have hH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  obtain ⟨-, -, -, -, -, -, -, H8⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH 1 c z trivial hcz
  obtain ⟨-, -, -, H1, H3⟩ := H8 (spinorField c) hph
  simp only [logConformalFactor_hyperbolicPlaneProductMetric, neg_zero, Real.exp_zero, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).1, (derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric z).2, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).1, (derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric z).2] at H1 H3
  have n1 := PiLp.norm_apply_le (spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z) 1
  have n3 := PiLp.norm_apply_le (spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z) 3
  constructor
  · have := norm_le_of_eq_add_half_imaginaryUnitAction (spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 1) (infinitesimalRepresentation (firstFiberPotential c z) (spinorField c z)) (Real.tanh z.re) (spinorField c z) (abs_tanh_le_one _)
      (Or.inl H1)
    linarith
  · have := norm_le_of_eq_add_half_imaginaryUnitAction (spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 3) (infinitesimalRepresentation (secondFiberPotential c z) (spinorField c z)) (Real.tanh z.im) (spinorField c z) (abs_tanh_le_one _)
      (Or.inr H3)
    linarith

theorem selfDualFieldStrength_eq_fieldStrength_add {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : selfDualFieldStrength e A x 0 = fieldStrength e A x 0 1 + fieldStrength e A x 2 3 ∧
    selfDualFieldStrength e A x 1 = fieldStrength e A x 0 2 + fieldStrength e A x 3 1 ∧ selfDualFieldStrength e A x 2 = fieldStrength e A x 0 3 + fieldStrength e A x 1 2 :=
  ⟨rfl, rfl, rfl⟩

theorem curvature_positiveSpinorConnection_imaginaryUnitAction [Fact WarpedFrameFormulas] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (hcz : DifferentiableAt ℝ c z) (k : Fin 3) (v : MatterSpace) :
    let R := curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z)
    (![R 0 1 v + R 2 3 v, R 0 2 v + R 3 1 v, R 0 3 v + R 1 2 v] k : MatterSpace) =
      (if k = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) k) v := by
  intro R
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hL := (Fact.out : RepresentationBracketIdentities) 2 2 MatterSpace bifundamentalDoubletFirstRep hV
  obtain ⟨-, hpz, hpzs, -⟩ := (Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) Set.univ (normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀)
  have hA : ∀ k, DifferentiableAt ℝ (fun y => liftedPotential c y k) (complexEmbedding z) := by
    intro k
    have h1 : DifferentiableAt ℝ c (planeComplexCoord (complexEmbedding z)) := by rw [hpz]; exact hcz
    exact ((piLpProj GaugeAlgebra k ∘L orthogonalSumFst _ _).differentiableAt).comp (complexEmbedding z)
      (h1.comp (complexEmbedding z) (hpzs.differentiable (by simp) _))
  have hR : ∀ i j, R i j = bifundamentalDoubletFirstRep.quaternionMul (selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) i j) +
      bifundamentalDoubletFirstRep.infinitesimalAction (fieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) i j) :=
    fun i j => curvature_positiveSpinorConnection_eq bifundamentalDoubletFirstRep hL hV.quaternionMul_mul _ _ _ i j (differentiableAt_selfDualConnectionForm_hyperbolicProduct z₀ _) hA
  obtain ⟨S0, S1, S2⟩ := selfDualSpinorCurvature_hyperbolicProduct_sums z₀ z
  obtain ⟨F0, F1, F2⟩ := selfDualFieldStrength_eq_fieldStrength_add (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z)
  fin_cases k
  · show R 0 1 v + R 2 3 v = (if (0 : Fin 3) = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 0) v
    rw [if_pos rfl, F0, hR, hR, imaginaryUnitAction, ← S0]
    simp only [map_add, ContinuousLinearMap.add_apply]
    abel
  · show R 0 2 v + R 3 1 v = (if (1 : Fin 3) = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 1) v
    rw [if_neg (by decide), F1, hR, hR]
    have : bifundamentalDoubletFirstRep.quaternionMul (selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 0 2) v + bifundamentalDoubletFirstRep.quaternionMul (selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 3 1) v = 0 := by
      rw [← ContinuousLinearMap.add_apply, ← map_add, S1, map_zero, ContinuousLinearMap.zero_apply]
    simp only [map_add, ContinuousLinearMap.add_apply]
    rw [add_add_add_comm, this, zero_add]
  · show R 0 3 v + R 1 2 v = (if (2 : Fin 3) = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) 2) v
    rw [if_neg (by decide), F2, hR, hR]
    have : bifundamentalDoubletFirstRep.quaternionMul (selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 0 3) v + bifundamentalDoubletFirstRep.quaternionMul (selfDualSpinorCurvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (complexEmbedding z) 1 2) v = 0 := by
      rw [← ContinuousLinearMap.add_apply, ← map_add, S2, map_zero, ContinuousLinearMap.zero_apply]
    simp only [map_add, ContinuousLinearMap.add_apply]
    rw [add_add_add_comm, this, zero_add]

end HyperbolicProductCurvature
open HyperbolicProductCurvature PlanarFieldEquations

theorem normalizedMetricIdentities_holds [Fact FieldEquationsCoordFormulas] [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : NormalizedMetricIdentities := by
  intro z₀
  refine ⟨normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ z₀, fun c U hU hc z hz => ?_⟩
  have hcz : DifferentiableAt ℝ c z := (hc.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hph : DifferentiableAt ℝ (spinorField c) z := ((orthogonalSumSnd _ _).differentiableAt).comp z hcz
  exact ⟨fun t => fieldEquations_normalizedHyperbolicProductMetric z₀ z c hcz t, spinorCovariantDeriv_normalizedHyperbolicProductMetric z₀ z c hcz hph, antiSelfDualFieldStrength_normalizedHyperbolicProductMetric z₀ z c hcz, norm_gaugeAction_fiberPotentials_le z c hcz hph,
    fun k v => curvature_positiveSpinorConnection_imaginaryUnitAction z₀ z c hcz k v⟩

instance instFactNormalizedMetricIdentities
    [Fact FieldEquationsCoordFormulas] [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact NormalizedMetricIdentities :=
  ⟨normalizedMetricIdentities_holds⟩
end MonopoleEquations
