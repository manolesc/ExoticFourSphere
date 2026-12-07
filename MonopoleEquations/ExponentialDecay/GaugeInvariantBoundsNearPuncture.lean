import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
open QuaternionStarNorm
namespace HalfCylinderCovariantDeriv

theorem norm_quaternionMul_of_norm_eq_one (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.quaternionMul a v‖ = ‖v‖ := by
  have h : star a * a = 1 := (quaternion_star_mul_self_eq_one_iff_norm a).2 ha
  have h1 : ⟪bifundamentalDoubletFirstRep.quaternionMul a v, bifundamentalDoubletFirstRep.quaternionMul a v⟫ = ⟪v, v⟫ := by
    rw [hV.inner_quaternionMul_left, ← mul_apply_eq_comp, ← hV.quaternionMul_mul, h, hV.quaternionMul_one]; rfl
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]

theorem norm_groupAction_of_mem_unitary (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have h : star g * g = 1 := hg.1
  have h1 : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hV.inner_groupAction_left, ← mul_apply_eq_comp, ← hV.groupAction_mul, h, hV.groupAction_one]; rfl
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  apply norm_eq_one_of_sum_sq_eq_one
  simp only [quaternionExpJ, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
  nlinarith [Real.sin_sq_add_cos_sq α]

theorem fderiv_adjointAction_apply {g : ℂ → GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAlgebra} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hf : DifferentiableAt ℝ f z) (hu : ∀ᶠ y in 𝓝 z, g y ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : ℂ) :
    fderiv ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z v = InfinitesimalGaugeAlgebra.adjointAction (g z) (fderiv ℝ f z v) +
      InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g z v * star (g z))) (InfinitesimalGaugeAlgebra.adjointAction (g z) (f z)) := by
  have hd := hg.hasFDerivAt
  have hT : HasFDerivAt (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (f y)) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L fderiv ℝ f z) z :=
    InfinitesimalGaugeAlgebra.toGaugeAlgebra.hasFDerivAt.comp z hf.hasFDerivAt
  have hS : HasFDerivAt (fun y => star (g y)) ((starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2) ∘L fderiv ℝ g z) z :=
    (starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).hasFDerivAt.comp z hd
  have h := (hd.mul' hT).mul' hS
  have hAd : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z :=
    ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) (g z)).comp z hg).clm_apply hf
  have h2 : HasFDerivAt (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)))
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L fderiv ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (f y)) z) z :=
    InfinitesimalGaugeAlgebra.toGaugeAlgebra.hasFDerivAt.comp z hAd.hasFDerivAt
  have h3 : (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (g y) (f y))) = fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (f y) * star (g y) :=
    funext fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction _ _
  rw [h3] at h2
  have h4 := congrArg (fun L => L v) (h2.unique h)
  simp [starContinuousLinearMap_apply] at h4
  obtain ⟨hB, -⟩ := star_fderiv_mul_star_eq_neg_of_unitary hd hu v
  have hBt := InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hB
  have hss : star (g z) * g z = 1 := hu.self_of_nhds.1
  obtain ⟨B, hBd⟩ : ∃ B, B = fderiv ℝ g z v * star (g z) := ⟨_, rfl⟩
  rw [← hBd] at hB hBt ⊢
  have e1 : fderiv ℝ g z v = B * g z := by rw [hBd, mul_assoc, hss, mul_one]
  have e2 : star (fderiv ℝ g z v) = -(star (g z) * B) := by
    have h5 : g z * star (fderiv ℝ g z v) = -B := by
      rw [← hB, hBd, star_mul, star_star]
    have h6 : star (fderiv ℝ g z v) = star (g z) * (g z * star (fderiv ℝ g z v)) := by
      rw [← mul_assoc, hss, one_mul]
    rw [h6, h5, mul_neg]
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [h4, map_add, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, hBt, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, e2, e1]
  noncomm_ring

theorem differentiableAt_secondFiberPotential {U : Set ℂ} {c : ℂ → FieldSpace} (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ (secondFiberPotential c) z := by
  have h : DifferentiableAt ℝ c z := (hc.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  exact ((piLpProj GaugeAlgebra (3 : Fin 4)) ∘L (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).differentiableAt.comp z h

theorem adjointCovDerivAngular_gaugeAction [Fact GaugeActionCoordFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g)
    {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {z : ℂ} (hz : z ∈ U) :
    adjointCovDerivAngular m (planarGaugeAction m g c) (secondFiberPotential (planarGaugeAction m g c)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivAngular m c (secondFiberPotential c) z) := by
  obtain ⟨-, -, -, hG⟩ := (Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc
  obtain ⟨hAt, hAh, -, ha3, -⟩ := hG z hz
  have hev : secondFiberPotential (planarGaugeAction m g c) =ᶠ[𝓝 z] fun x => InfinitesimalGaugeAlgebra.adjointAction (g x) (secondFiberPotential c x) :=
    Filter.eventually_of_mem (hm.isOpen.mem_nhds hz) fun x hx => (hG x hx).2.2.2.1
  have hgd : DifferentiableAt ℝ g z := (hg.contDiffOn.contDiffAt (hm.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hu : ∀ᶠ x in 𝓝 z, g x ∈ unitary (GaugeAmbientAlgebra 2 2) := Filter.eventually_of_mem (hm.isOpen.mem_nhds hz) hg.mem_unitary
  have hfd := differentiableAt_secondFiberPotential hm.isOpen hc hz
  have hun := hg.mem_unitary z hz
  have hDh : adjointCovDerivIm m (planarGaugeAction m g c) (secondFiberPotential (planarGaugeAction m g c)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivIm m c (secondFiberPotential c) z) := by
    simp only [adjointCovDerivIm, derivAlongImag]
    rw [hev.fderiv_eq, hAh, ha3, fderiv_adjointAction_apply hgd hfd hu, map_add, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hun, map_sub,
      sub_apply, derivAlongImag]
    abel
  have hDt : adjointCovDerivRe m (planarGaugeAction m g c) (secondFiberPotential (planarGaugeAction m g c)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (adjointCovDerivRe m c (secondFiberPotential c) z) := by
    simp only [adjointCovDerivRe, derivAlongReal]
    rw [hev.fderiv_eq, hAt, ha3, fderiv_adjointAction_apply hgd hfd hu, map_add, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hun, map_sub,
      sub_apply, derivAlongReal]
    abel
  simp only [adjointCovDerivAngular, hDh, hDt, map_sub, map_smul]

theorem adjointCovDerivIm_cylinderMetric_eq (m : WarpedMetric) (τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) (w : ℂ) (hm : m = cylinderMetric τ) :
    adjointCovDerivIm m u (secondFiberPotential u) w = twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential u) w + InfinitesimalGaugeAlgebra.bracket (shiftedPotentialIm τ y u w) (secondFiberPotential u w) := by
  subst hm
  simp only [adjointCovDerivIm, twistedDerivAlongImag, shiftedPotentialIm, map_add, add_apply]
  abel

end HalfCylinderCovariantDeriv
open HalfCylinderCovariantDeriv

theorem gaugeInvariantBoundsNearPuncture_of_halfCylinderBounds [Fact TemporalGaugeOnPuncturedDisc] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorBoundedOnHalfCylinder] [Fact HiggsBoundedOnHalfCylinder] [Fact CylinderFrameFormulas]
    [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedGaugeGroupAction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : GaugeInvariantBoundsNearPuncture := by
  intro t₀ t' h₀ h' τ y c hG hc heq
  have hτ := hG.mem_unitInterval
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨g, hgG, -, -, -, hS⟩ := (Fact.out : TemporalGaugeOnPuncturedDisc) t₀ t' h₀ h' τ hτ y c (1 / 2) le_rfl hc heq
  obtain ⟨Cp, hCp⟩ := (Fact.out : SpinorBoundedOnHalfCylinder) t₀ t' h₀ h' τ y _ hG hS
  obtain ⟨Cb, hCb, hCd⟩ := (Fact.out : HiggsBoundedOnHalfCylinder) t₀ t' h₀ h' τ y _ hG hS
  obtain ⟨⟨Ca, hCa⟩, -⟩ := (Fact.out : ConnectionDecayOnHalfCylinder) t₀ t' h₀ h' τ hτ y _ hS
  have hmO : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).1
  have hcO : ContDiffOn ℝ ∞ c puncturedPlane := (((Fact.out : WeightedGaugeGroupAction) τ hτ y).2.2.2.2.2.2.2.1 c hc).1
  set U : Set ℂ := puncturedPlane ∩ ball 0 (Real.exp (1 / 2)) with hU
  have hUo : IsOpen U := hmO.isOpen.inter isOpen_ball
  have hm : (warpedMetric τ).IsSmoothPositiveOn U := ⟨hUo, hmO.contDiffOn_logConformalFactor.mono Set.inter_subset_left, hmO.contDiffOn_firstFiberWarp.mono Set.inter_subset_left,
    hmO.contDiffOn_secondFiberWarp.mono Set.inter_subset_left, fun z hz => hmO.fiberWarps_pos z hz.1⟩
  have hcU : ContDiffOn ℝ ∞ c U := hcO.mono Set.inter_subset_left
  obtain ⟨hsm, -, -, hGF⟩ := (Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) U hm g hgG c hcU
  set K : ℝ := ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨|Cp 0| + |Cb 0| + (|Cb 0| + K * |Ca 0| * |Cb 0|), fun z hz h1 => ?_⟩
  have hz0 : z ≠ 0 := by simpa [puncturedPlane] using hz
  have hzU : z ∈ U := ⟨hz, by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt h1 (Real.one_lt_exp_iff.2 (by norm_num))⟩
  obtain ⟨-, -, ha1, ha3, hph, -⟩ := hGF z hzU
  have hun := hgG.mem_unitary z hzU
  obtain ⟨w, hw⟩ : ∃ w, w = Complex.log z := ⟨_, rfl⟩
  have hew : Complex.exp w = z := by rw [hw, Complex.exp_log hz0]
  have hre : w.re = Real.log ‖z‖ := by rw [hw, Complex.log_re]
  have hwre : w.re ≤ 0 := by rw [hre]; exact Real.log_nonpos (norm_nonneg _) h1
  obtain ⟨-, -, hbb, hph', -, -, hDh⟩ := (Fact.out : CylinderFrameFormulas) τ hτ (planarGaugeAction (warpedMetric τ) g c) w
  rw [hew] at hbb hph' hDh
  have hdiff : DifferentiableAt ℝ (planarGaugeAction (warpedMetric τ) g c) z :=
    (hsm.contDiffAt (hUo.mem_nhds hzU)).differentiableAt (by simp)
  have hDh' := hDh hdiff
  rw [adjointCovDerivAngular_gaugeAction hm hgG hcU hzU] at hDh'
  have bP : ‖spinorField (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ Cp 0 := by
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hCp 0 w hwre
  have bB : ‖fiberPotentials (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ Cb 0 := by
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hCb 0 w hwre
  have bD : ‖twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c))) w‖ ≤ Cb 0 * Real.exp (1 / 3 * w.re) := by
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hCd 0 w hwre
  have bA : ‖shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ Ca 0 * Real.exp (coneExponent τ * w.re) := by
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hCa 0 w hwre
  have n1 : ‖firstFiberPotential c z‖ ≤ Cb 0 := by
    have : ‖firstFiberPotential (planarGaugeAction (warpedMetric τ) g c) z‖ ≤ Cb 0 := by
      have h2 := congrArg Prod.fst hbb
      have h3 : ‖(fiberPotentials (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w).1‖ ≤ Cb 0 := (norm_fst_le _).trans bB
      rw [h2] at h3
      exact h3
    rwa [ha1, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun] at this
  have n3' : ‖secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ Cb 0 := (norm_snd_le _).trans bB
  have n3 : ‖secondFiberPotential c z‖ ≤ Cb 0 := by
    have : ‖secondFiberPotential (planarGaugeAction (warpedMetric τ) g c) z‖ ≤ Cb 0 := by
      have h2 := congrArg Prod.snd hbb
      have h3 : ‖(fiberPotentials (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w).2‖ ≤ Cb 0 := bB.trans' (norm_snd_le _)
      rw [h2] at h3
      exact h3
    rwa [ha3, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun] at this
  have nP : ‖spinorField c z‖ ≤ Cp 0 := by
    rw [hph', norm_quaternionMul_of_norm_eq_one hV (norm_quaternionExpJ _), hph, norm_groupAction_of_mem_unitary hV hun] at bP
    exact bP
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hE : ‖z‖ ^ (1 / 3 : ℝ) = Real.exp (1 / 3 * w.re) := by
    rw [Real.rpow_def_of_pos hzp, ← hre, mul_comm]
  have hk : 1 / 3 ≤ coneExponent τ := by
    have := hτ.1
    simp only [coneExponent]
    linarith
  have hE2 : Real.exp (coneExponent τ * w.re) ≤ Real.exp (1 / 3 * w.re) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hEp : 0 < Real.exp (1 / 3 * w.re) := Real.exp_pos _
  have nD : ‖adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ ≤ (|Cb 0| + K * |Ca 0| * |Cb 0|) * ‖z‖ ^ (1 / 3 : ℝ) := by
    rw [← InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun, ← hDh', adjointCovDerivIm_cylinderMetric_eq _ τ y _ w rfl, hE]
    have s1 : ‖InfinitesimalGaugeAlgebra.bracket (shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w) (secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w)‖ ≤
        K * ‖shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ * ‖secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    have s2 : ‖shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ |Ca 0| * Real.exp (1 / 3 * w.re) :=
      bA.trans (by gcongr; exact le_abs_self _)
    have s3 : ‖secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤ |Cb 0| := n3'.trans (le_abs_self _)
    have s4 : K * ‖shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ * ‖secondFiberPotential (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w‖ ≤
        K * (|Ca 0| * Real.exp (1 / 3 * w.re)) * |Cb 0| := by gcongr
    have s5 : Cb 0 * Real.exp (1 / 3 * w.re) ≤ |Cb 0| * Real.exp (1 / 3 * w.re) := by
      gcongr; exact le_abs_self _
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (bD.trans s5) (s1.trans s4)
      _ = _ := by ring
  have aP := abs_nonneg (Cp 0)
  have aB := abs_nonneg (Cb 0)
  have aA := abs_nonneg (Ca 0)
  have aKAB : 0 ≤ K * |Ca 0| * |Cb 0| := by positivity
  have p1 := le_abs_self (Cp 0)
  have p2 := le_abs_self (Cb 0)
  refine ⟨by linarith, by linarith, by linarith, nD.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

instance instFactHalfCylinderEndEstimates
    [Fact TemporalGaugeOnPuncturedDisc] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorBoundedOnHalfCylinder] [Fact HiggsBoundedOnHalfCylinder] [Fact CylinderFrameFormulas]
    [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact WeightedGaugeGroupAction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact GaugeInvariantBoundsNearPuncture := ⟨gaugeInvariantBoundsNearPuncture_of_halfCylinderBounds⟩
end MonopoleEquations
