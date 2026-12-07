import MonopoleEquations.RadialAndCylinderGauges.ReducedFieldSpace
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ReducedFieldEquations

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma derivAlongReal_clm_comp (L : A →L[ℝ] B) (g : ℂ → A) (z : ℂ) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun x => L (g x)) z = L (derivAlongReal g z) := by
  have h := (L.hasFDerivAt (x := g z)).comp z hg.hasFDerivAt
  unfold derivAlongReal
  rw [show (fun x => L (g x)) = L ∘ g from rfl, h.fderiv]; rfl
lemma derivAlongImag_clm_comp (L : A →L[ℝ] B) (g : ℂ → A) (z : ℂ) (hg : DifferentiableAt ℝ g z) :
    derivAlongImag (fun x => L (g x)) z = L (derivAlongImag g z) := by
  have h := (L.hasFDerivAt (x := g z)).comp z hg.hasFDerivAt
  unfold derivAlongImag
  rw [show (fun x => L (g x)) = L ∘ g from rfl, h.fderiv]; rfl
lemma derivAlongReal_eq_zero_of_eventuallyEq_const (f : ℂ → A) (c : A) (z : ℂ) (h : f =ᶠ[𝓝 z] fun _ => c) : derivAlongReal f z = 0 := by
  unfold derivAlongReal; rw [h.fderiv_eq]; simp
lemma derivAlongImag_eq_zero_of_eventuallyEq_const (f : ℂ → A) (c : A) (z : ℂ) (h : f =ᶠ[𝓝 z] fun _ => c) : derivAlongImag f z = 0 := by
  unfold derivAlongImag; rw [h.fderiv_eq]; simp
end

lemma branchedCoverMetric_eq_of_norm_lt_half [Fact BranchedCoverMetricProperties] (u : ℂ) (hu : ‖u‖ < 1 / 2) :
    branchedCoverMetric.logConformalFactor u = Real.log (3 / 2) ∧ branchedCoverMetric.firstFiberWarp u = 1 ∧ branchedCoverMetric.secondFiberWarp u = 1 := by
  obtain ⟨-, h2, -⟩ := (Fact.out : BranchedCoverMetricProperties)
  obtain ⟨hn, -, h3⟩ := h2 u
  apply h3
  rw [hn]
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by norm_num)]; norm_num
  · calc ‖u‖ ^ (3 / 2 : ℝ) ≤ ‖u‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; linarith

lemma eventually_branchedCoverMetric_eq_of_norm_lt_half [Fact BranchedCoverMetricProperties] (u : ℂ) (hu : ‖u‖ < 1 / 2) :
    ∀ᶠ x in 𝓝 u, branchedCoverMetric.logConformalFactor x = Real.log (3 / 2) ∧ branchedCoverMetric.firstFiberWarp x = 1 ∧ branchedCoverMetric.secondFiberWarp x = 1 := by
  have : ball (0 : ℂ) (1 / 2) ∈ 𝓝 u := isOpen_ball.mem_nhds (by simpa using hu)
  filter_upwards [this] with x hx
  exact branchedCoverMetric_eq_of_norm_lt_half x (by simpa using hx)

lemma logWarp_derivs_eq_zero_of_norm_lt_half [Fact BranchedCoverMetricProperties] (u : ℂ) (hu : ‖u‖ < 1 / 2) :
    derivAlongReal (logFirstFiberWarp branchedCoverMetric) u = 0 ∧ derivAlongImag (logFirstFiberWarp branchedCoverMetric) u = 0 ∧ derivAlongReal (logSecondFiberWarp branchedCoverMetric) u = 0 ∧ derivAlongImag (logSecondFiberWarp branchedCoverMetric) u = 0 ∧
    derivAlongReal (logConformalWarpProduct branchedCoverMetric) u = 0 ∧ derivAlongImag (logConformalWarpProduct branchedCoverMetric) u = 0 := by
  have hP : logFirstFiberWarp branchedCoverMetric =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_branchedCoverMetric_eq_of_norm_lt_half u hu] with x hx; simp [logFirstFiberWarp, hx.2.1]
  have hQ : logSecondFiberWarp branchedCoverMetric =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_branchedCoverMetric_eq_of_norm_lt_half u hu] with x hx; simp [logSecondFiberWarp, hx.2.2]
  have hL : logConformalWarpProduct branchedCoverMetric =ᶠ[𝓝 u] fun _ => Real.log (3 / 2) := by
    filter_upwards [eventually_branchedCoverMetric_eq_of_norm_lt_half u hu] with x hx; simp [logConformalWarpProduct, WarpedMetric.fiberWarpProduct, hx.1, hx.2.1, hx.2.2]
  exact ⟨derivAlongReal_eq_zero_of_eventuallyEq_const _ _ _ hP, derivAlongImag_eq_zero_of_eventuallyEq_const _ _ _ hP, derivAlongReal_eq_zero_of_eventuallyEq_const _ _ _ hQ, derivAlongImag_eq_zero_of_eventuallyEq_const _ _ _ hQ, derivAlongReal_eq_zero_of_eventuallyEq_const _ _ _ hL, derivAlongImag_eq_zero_of_eventuallyEq_const _ _ _ hL⟩

lemma exp_log_three_halves : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
lemma exp_two_mul_log_three_halves : Real.exp (2 * Real.log (3 / 2)) = 9 / 4 := by
  rw [two_mul, Real.exp_add, exp_log_three_halves]; norm_num

lemma coord_identities_of_fieldEquations_eq_zero [Fact FieldEquationsCoordFormulas] [Fact BranchedCoverMetricProperties] (t : GaugeFactor 2 2 → ℝ) (F : ℂ → FieldSpace) (u : ℂ) (hu : ‖u‖ < 1 / 2)
    (hd : DifferentiableAt ℝ F u) (h0 : fieldEquations t branchedCoverMetric F u = 0) :
    curvatureComponent (potentialRe branchedCoverMetric F) (potentialIm branchedCoverMetric F) u = (9 / 4 : ℝ) • (scaledPolarizedMomentMap t (spinorField F u) (spinorField F u) 1 - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential F u) (firstFiberPotential F u)) ∧
    dbar (imaginaryUnitAction 1) (spinorField F) u = -infinitesimalRepresentation (potentialRe branchedCoverMetric F u) (spinorField F u) + imaginaryUnitAction 1 (infinitesimalRepresentation (potentialIm branchedCoverMetric F u) (spinorField F u)) +
      (3 / 2 : ℝ) • (imaginaryUnitAction 0 (infinitesimalRepresentation (firstFiberPotential F u) (spinorField F u)) + imaginaryUnitAction 2 (infinitesimalRepresentation (secondFiberPotential F u) (spinorField F u))) ∧
    derivAlongReal (firstFiberPotential F) u + derivAlongImag (secondFiberPotential F) u = -InfinitesimalGaugeAlgebra.bracket (potentialRe branchedCoverMetric F u) (firstFiberPotential F u) - InfinitesimalGaugeAlgebra.bracket (potentialIm branchedCoverMetric F u) (secondFiberPotential F u) +
      (3 / 2 : ℝ) • scaledPolarizedMomentMap t (spinorField F u) (spinorField F u) 0 ∧
    derivAlongReal (secondFiberPotential F) u - derivAlongImag (firstFiberPotential F) u = -InfinitesimalGaugeAlgebra.bracket (potentialRe branchedCoverMetric F u) (secondFiberPotential F u) + InfinitesimalGaugeAlgebra.bracket (potentialIm branchedCoverMetric F u) (firstFiberPotential F u) +
      (3 / 2 : ℝ) • scaledPolarizedMomentMap t (spinorField F u) (spinorField F u) 2 := by
  have hsmooth : branchedCoverMetric.IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCoverMetricProperties).1
  obtain ⟨hD, hF0, hF1, hF2, -⟩ := (Fact.out : FieldEquationsCoordFormulas) branchedCoverMetric Set.univ hsmooth t F u (Set.mem_univ u) hd
  obtain ⟨hs, -, -⟩ := branchedCoverMetric_eq_of_norm_lt_half u hu
  obtain ⟨dP1, dP₂, dQ1, dQ2, dL1, dL2⟩ := logWarp_derivs_eq_zero_of_norm_lt_half u hu
  rw [h0, hs] at hD hF0 hF1 hF2
  rw [exp_log_three_halves] at hD hF0 hF2
  rw [exp_two_mul_log_three_halves] at hF1
  simp only [WithLp.zero_snd, WithLp.zero_fst, smul_zero] at hD hF0 hF1 hF2
  simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, curvatureReFirstFiber, curvatureImSecondFiber, curvatureReSecondFiber, curvatureImFirstFiber, adjointCovDerivRe, adjointCovDerivIm, dP1, dP₂, dQ1, dQ2, dL1, dL2, zero_smul, sub_zero, add_zero,
    smul_zero, hs, exp_log_three_halves, WithLp.ofLp_zero, Pi.zero_apply, map_add] at hD hF0 hF1 hF2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show curvatureReIm branchedCoverMetric F u = _
    linear_combination (norm := module) -hF1
  · unfold dbar
    linear_combination (norm := module) -hD
  · linear_combination (norm := module) -hF0
  · linear_combination (norm := module) -hF2

lemma dbar_reducedFieldProj_of_fieldEquations_eq_zero [Fact FieldEquationsCoordFormulas] [Fact BranchedCoverMetricProperties] (t : GaugeFactor 2 2 → ℝ) (F : ℂ → FieldSpace) (u : ℂ) (hu : ‖u‖ < 1 / 2)
    (hd : DifferentiableAt ℝ F u) (h0 : fieldEquations t branchedCoverMetric F u = 0) :
    dbar reducedComplexStructure (fun z => reducedFieldProj (F z)) u = reducedGaugeAction (potentialRe branchedCoverMetric F u) (reducedFieldProj (F u)) + twistedReducedGaugeAction (potentialIm branchedCoverMetric F u) (reducedFieldProj (F u)) +
      quadraticReducedTerm t (reducedFieldProj (F u)) (reducedFieldProj (F u)) := by
  obtain ⟨-, e2, e3, e4⟩ := coord_identities_of_fieldEquations_eq_zero t F u hu hd h0
  have p1 : derivAlongReal (firstFiberPotential F) u = (derivAlongReal F u).fst 1 := derivAlongReal_clm_comp (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  have q1 : derivAlongImag (firstFiberPotential F) u = (derivAlongImag F u).fst 1 := derivAlongImag_clm_comp (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  have p3 : derivAlongReal (secondFiberPotential F) u = (derivAlongReal F u).fst 3 := derivAlongReal_clm_comp (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  have q3 : derivAlongImag (secondFiberPotential F) u = (derivAlongImag F u).fst 3 := derivAlongImag_clm_comp (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  have ps : derivAlongReal (spinorField F) u = (derivAlongReal F u).snd := derivAlongReal_clm_comp (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  have qs : derivAlongImag (spinorField F) u = (derivAlongImag F u).snd := derivAlongImag_clm_comp (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) F u hd
  unfold dbar at e2 ⊢
  rw [ps, qs] at e2
  rw [p1, q3] at e3
  rw [p3, q1] at e4
  rw [derivAlongReal_clm_comp reducedFieldProj F u hd, derivAlongImag_clm_comp reducedFieldProj F u hd, show reducedFieldProj (F u) = reducedFieldMk (firstFiberPotential F u) (secondFiberPotential F u) (spinorField F u) from rfl]
  apply withLp_prod_ext
  · apply withLp_prod_ext
    · simp only [reducedFieldProj_apply, reducedComplexStructure_apply, reducedGaugeAction_apply, twistedReducedGaugeAction_apply, quadraticReducedTerm_apply, WithLp.add_fst, WithLp.sub_fst, WithLp.smul_fst,
        reducedFieldMk_fst_fst, reducedFieldMk_fst_snd, reducedFieldMk_snd]
      linear_combination (norm := module) e3
    · simp only [reducedFieldProj_apply, reducedComplexStructure_apply, reducedGaugeAction_apply, twistedReducedGaugeAction_apply, quadraticReducedTerm_apply, WithLp.add_fst, WithLp.sub_fst, WithLp.smul_fst,
        WithLp.add_snd, WithLp.sub_snd, WithLp.smul_snd, reducedFieldMk_fst_fst, reducedFieldMk_fst_snd, reducedFieldMk_snd]
      linear_combination (norm := module) e4
  · simp only [reducedFieldProj_apply, reducedComplexStructure_apply, reducedGaugeAction_apply, twistedReducedGaugeAction_apply, quadraticReducedTerm_apply, WithLp.add_snd, WithLp.sub_snd, WithLp.smul_snd,
      reducedFieldMk_fst_fst, reducedFieldMk_fst_snd, reducedFieldMk_snd]
    linear_combination (norm := module) e2

end ReducedFieldEquations
end MonopoleEquations
