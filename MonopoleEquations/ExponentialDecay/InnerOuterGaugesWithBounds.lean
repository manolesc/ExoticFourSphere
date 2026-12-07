import MonopoleEquations.ExponentialDecay.WeightedDerivativeDecayEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
open QuaternionStarNorm WeightedDerivativeDecay

theorem existsInnerOuterGaugesWithBounds [Fact TemporalGaugeOnPuncturedDisc] [Fact UniformExpBoundsOnLeftHalfPlane] [Fact ExistsUnitaryGaugeOnExterior] [Fact ExteriorDerivBoundsOfSlice] [Fact UniformExpDecayInUnitaryGauge]
    [Fact GaugeDecayOfTransformedFieldDecay] [Fact PuncturedDiscBoundsOfCylinderBounds] [Fact TransitionFunctionBounds] [Fact GaugeActionCoordFormulas] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact CylinderFrameFormulas] [Fact ConformalCoordChangeCovariance] [Fact CylinderChartProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ExistsInnerOuterGaugesWithBounds := by
  intro t₀ t' h₀ h'
  obtain ⟨δ₀, hδ₀, CU, hCU, hUG⟩ := (Fact.out : ExistsUnitaryGaugeOnExterior)
  obtain ⟨δF, hδF, hFC⟩ := (Fact.out : ExteriorDerivBoundsOfSlice) t₀ t' h₀ h'
  obtain ⟨δT, hδT, hUT⟩ := (Fact.out : UniformExpDecayInUnitaryGauge) t₀ t' h₀ h'
  have hCU0 : 0 < CU := lt_of_lt_of_le one_pos hCU
  set δ := min δ₀ (min δF δT / CU) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (div_pos (lt_min hδF hδT) hCU0)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hCδ : CU * δ ≤ min δF δT := by
    have : δ ≤ min δF δT / CU := min_le_right _ _
    rwa [le_div_iff₀ hCU0, mul_comm] at this
  refine ⟨δ, hδpos, fun M => ?_⟩
  obtain ⟨d, hd, hUTd⟩ := hUT M
  refine ⟨d, hd, fun R R₁ R₂ Y K hR hR1 => ?_⟩
  set R' := max R R₂ with hR'
  have hR'0 : 0 ≤ R' := le_trans (by linarith) (le_max_left _ _)
  have hs2 : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  have hμ : 0 < Real.log (R + 3) - Real.log (R + 2) :=
    sub_pos.2 (Real.log_lt_log (by linarith) (by linarith))
  obtain ⟨Ctu, hCtu⟩ := (Fact.out : UniformExpBoundsOnLeftHalfPlane) t₀ t' h₀ h' M Y (Real.log (R + 2)) _ hs2 hμ
  set C' : ℕ → ℝ := fun j => max (Ctu j) ‖(1 : GaugeAmbientAlgebra 2 2)‖ with hC'
  obtain ⟨Cib, hCib⟩ := (Fact.out : PuncturedDiscBoundsOfCylinderBounds) Y (Real.log (R + 2)) 1 C' one_pos (Real.log_pos (by linarith))
  choose CF hCF using fun j => hFC j M (K (j + 1))
  choose CT hCT using fun j => hUTd M R' j hR'0
  set Lf : GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace →L[ℝ] GaugeAlgebra := ContinuousLinearMap.fst ℝ _ _ with hLf
  set Lf2 : GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace →L[ℝ] GaugeAlgebra :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hLf2
  set L0 : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra (0 : Fin 4) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace with hL0
  set L2 : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra (2 : Fin 4) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace with hL2
  set Kt : ℕ → ℝ := fun j => max (max (‖Lf‖ * Cib j) (‖Lf2‖ * Cib j)) (max (‖L0‖ * CF j) (‖L2‖ * CF j))
    with hKt
  choose CB hCB using fun j => (Fact.out : TransitionFunctionBounds) j (Kt j)
  refine ⟨fun j => max (max (C' j) (CB j)) (CT j + compactPartBound (R' + 3) d (CF j)),
    fun τ y e c hG hY hP hK hW hA hN => ?_⟩
  have hCle1 : ∀ j, C' j ≤ max (max (C' j) (CB j)) (CT j + compactPartBound (R' + 3) d (CF j)) :=
    fun j => (le_max_left _ _).trans (le_max_left _ _)
  have hCle2 : ∀ j, CB j ≤ max (max (C' j) (CB j)) (CT j + compactPartBound (R' + 3) d (CF j)) :=
    fun j => (le_max_right _ _).trans (le_max_left _ _)
  have hCle3 : ∀ j, CT j + compactPartBound (R' + 3) d (CF j) ≤ max (max (C' j) (CB j)) (CT j + compactPartBound (R' + 3) d (CF j)) :=
    fun j => le_max_right _ _
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := hG.mem_unitInterval
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hMZ := (Fact.out : InterpolatedMetricFamilyProperties)
  have hmO : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := (hMZ.2.2.2.2.2.1 τ hτ).1
  have hmH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := hMZ.2.2.1
  have hWG := ((Fact.out : WeightedGaugeGroupAction) τ hτ y).2.2.2.2.2.2.2.1 c hW.weightedConfiguration
  have hcO : ContDiffOn ℝ ∞ c puncturedPlane := hWG.1
  have hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z)) := hWG.2.1
  have hclim : Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) := hWG.2.2.2.1
  have hev0 : ∀ z, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → ∀ v, (e z).eval v = 0 := by
    intro z h v; rw [hP.eq_zero_of_norm_le_or_ge z h]; simp [BoundedPolynomialMap.eval]
  have heqn : ∀ z ∈ puncturedPlane, ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖ → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0 := by
    intro z hz h
    have := hW.perturbedEquations_eq_zero z hz
    simpa only [perturbedEquations, hev0 z h, sub_zero] using this
  have hR3 : Real.exp (Real.log (R + 3)) = R + 3 := Real.exp_log (by linarith)
  have hR2 : Real.exp (Real.log (R + 2)) = R + 2 := Real.exp_log (by linarith)
  have hs3 : 1 / 2 ≤ Real.log (R + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  obtain ⟨gi, hgiG, hgiE, hgiT, hgiA, hgiS⟩ := (Fact.out : TemporalGaugeOnPuncturedDisc) t₀ t' h₀ h' τ hτ y c (Real.log (R + 3))
    hs3 hW.weightedConfiguration (fun z hz h2 => heqn z hz (Or.inl (by linarith)))
  rw [hR3] at hgiG hgiE
  set U0 : Set ℂ := puncturedPlane ∩ ball 0 (R + 3) with hU0
  have hU0o : IsOpen U0 := isOpen_compl_singleton.inter isOpen_ball
  have hmU0 : (warpedMetric τ).IsSmoothPositiveOn U0 := isSmoothPositiveOn_mono hmO hU0o Set.inter_subset_left
  have hcU0 : ContDiffOn ℝ ∞ c U0 := hcO.mono Set.inter_subset_left
  set c1 := planarGaugeAction (warpedMetric τ) gi c with hc1
  obtain ⟨hc1sm, -, -, hG1⟩ := (Fact.out : GaugeActionCoordFormulas) (warpedMetric τ) U0 hmU0 gi hgiG c hcU0
  have hchg := conformalCoordChange_restrict_leftHalfPlane ((Fact.out : CylinderChartProperties).1 τ hτ).1 (Real.log (R + 3))
  rw [hR3] at hchg
  obtain ⟨hsmC, hcov⟩ := (Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ hchg 1 (one_mem _) c1 hc1sm
  have hsmu : ContDiffOn ℝ ∞ (toCylinderFrame c1) (leftHalfPlane (Real.log (R + 3))) := hsmC
  have hsum : Real.log (R + 2) + (Real.log (R + 3) - Real.log (R + 2)) = Real.log (R + 3) := by ring
  have hcond : ∀ w ∈ leftHalfPlane (Real.log (R + 3)), fieldEquations (doubletCouplings t₀ t') (cylinderMetric τ) (toCylinderFrame c1) w = 0 ∧ potentialRe (cylinderMetric τ) (toCylinderFrame c1) w = 0 ∧
      ‖spinorField (toCylinderFrame c1) w‖ ≤ M ∧ ‖firstFiberPotential (toCylinderFrame c1) w‖ ≤ M ∧ ‖secondFiberPotential (toCylinderFrame c1) w‖ ≤ M := by
    intro w hw
    have hz : Complex.exp w ∈ U0 := hchg.mapsTo hw
    obtain ⟨-, -, ha1, ha3, hph, -, -, -, heq1, -⟩ := hG1 _ hz
    have hun := hgiG.mem_unitary _ hz
    obtain ⟨-, -, hbb, hph', -⟩ := (Fact.out : CylinderFrameFormulas) τ hτ c1 w
    obtain ⟨hb1, hb2, hb3⟩ := hA.norm_spinorField_and_potentials_le _ hz.1
    refine ⟨?_, hgiA w hw, ?_, ?_, ?_⟩
    · have h1 := ((hcov w hw).2.2.1 t₀ t').1
      have h2 : fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c (Complex.exp w) = 0 :=
        heqn _ hz.1 (Or.inl (by have := mem_ball_zero_iff.1 hz.2; linarith))
      have h3 : toCylinderFrame c1 = fieldPullback Complex.exp (fun z => rotationLift ((fun w : ℂ => w.im) z) 1) c1 := rfl
      rw [h3, h1, heq1, h2, map_zero, map_zero]
    · rw [hph', norm_quaternionMul_of_norm_eq_one hV (norm_quaternionExpJ _), hph, norm_groupAction_of_mem_unitary hV hun]; exact hb1
    · have h2 : firstFiberPotential (toCylinderFrame c1) w = firstFiberPotential c1 (Complex.exp w) := congrArg Prod.fst hbb
      rw [h2, ha1, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun]; exact hb2
    · have h2 : secondFiberPotential (toCylinderFrame c1) w = secondFiberPotential c1 (Complex.exp w) := congrArg Prod.snd hbb
      rw [h2, ha3, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun]; exact hb3
  obtain ⟨Cb0, hCb0, -, -⟩ := hgiS.exists_expBoundedOnLeftHalfPlane
  obtain ⟨hTA, hTb, hTp⟩ := hCtu τ hτ y (toCylinderFrame c1) hY (by rw [hsum]; exact hsmu) (by rw [hsum]; exact hcond)
    ⟨Cb0, hCb0⟩
  have hone : ∀ j, IteratedFDerivBoundedOn j (C' j) (1 : ℂ → GaugeAmbientAlgebra 2 2) (ball 0 (R + 2)) := by
    intro j i _ x _
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      exact le_max_right _ _
    · show ‖iteratedFDeriv ℝ i (fun _ : ℂ => (1 : GaugeAmbientAlgebra 2 2)) x‖ ≤ _
      rw [iteratedFDeriv_const_of_ne hpos.ne']
      simp only [Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans (le_max_right _ _)
  have hU2 : puncturedPlane ∩ ball 0 (R + 2) ⊆ U0 := Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hIB : ∀ j, IteratedFDerivBoundedOn j (Cib j) (coordComponents (warpedMetric τ) c1) (closedExterior (1 / 2) ∩ ball 0 (R + 2)) := fun j =>
    (hCib τ hτ y c1 1 (R + 2) hY (by linarith) hR2.ge (hc1sm.mono hU2)
      ⟨contDiffOn_const, fun _ _ => one_mem _⟩ (fun _ _ => rfl) hone
      (fun w hw => hgiA w (lt_of_lt_of_le hw (Real.log_le_log (by linarith) (by linarith))))
      (expBoundedOnLeftHalfPlane_mono hTA fun j => le_max_left _ _) (expBoundedOnLeftHalfPlane_mono hTb fun j => le_max_left _ _)
      (expBoundedOnLeftHalfPlane_mono hTp fun j => le_max_left _ _) j).2.2.2.2
  have hExO : openExterior R ⊆ puncturedPlane := fun z hz => by
    have : 0 < ‖z‖ := lt_of_le_of_lt (by linarith) (show R < ‖z‖ from hz)
    exact norm_pos_iff.1 this
  have hEx1 : ∀ z ∈ openExterior R, 1 < ‖z‖ := fun z hz => lt_of_le_of_lt (by linarith) (show R < ‖z‖ from hz)
  have hcE : ContDiffOn ℝ ∞ c (openExterior R) := hcO.mono hExO
  have hmHE : hyperbolicPlaneProductMetric.IsSmoothPositiveOn (openExterior R) := isSmoothPositiveOn_mono hmH (isOpen_openExterior R) (Set.subset_univ _)
  have hphsm : ContDiffOn ℝ ∞ (spinorField c) (openExterior R) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hcE
  have hphlim : Tendsto (spinorField c) (cocompact ℂ) (𝓝 basePointSpinor) := by
    have h1 := (((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.tendsto 0).comp hclim).add_const basePointSpinor
    rw [map_zero, zero_add] at h1
    refine h1.congr fun z => ?_
    simp only [Function.comp_apply, map_sub]
    have : orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (hyperbolicProductSeed z) = basePointSpinor := rfl
    rw [this, sub_add_cancel]; rfl
  obtain ⟨go, hgoG, hgoE, hgolim, hgoS⟩ := hUG δ hδle R (by linarith) (spinorField c) hphsm
    (fun z hz => ⟨hN z hz, congrArg (fun v : FieldSpace => v.snd) (hceq z (hExO hz))⟩) hphlim
  set c' := planarGaugeAction hyperbolicPlaneProductMetric go c with hc'
  obtain ⟨hc'sm, -, -, hGo⟩ := (Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric (openExterior R) hmHE go hgoG c hcE
  have hSeed := (Fact.out : SeedReferenceProperties)
  have hloc : ∀ z ∈ openExterior R, (∀ t, fieldEquations t hyperbolicPlaneProductMetric c z = fieldEquations t (warpedMetric τ) c z) ∧
      ∀ t₀ t', planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = planarDefectDensity t₀ t' (warpedMetric τ) c z := fun z hz => equations_defectDensity_eq_warpedMetric_of_one_lt_norm hτ (hEx1 z hz) c
  have hpt : ∀ z ∈ openExterior R, perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric e c' z = 0 ∧ InSlice (CU * δ) (spinorField c' z) ∧ ‖firstFiberPotential c' z‖ ≤ M ∧
      ‖secondFiberPotential c' z‖ ≤ M := by
    intro z hz
    obtain ⟨-, -, ha1, ha3, hph, -, -, -, -, -, -, heqE, -⟩ := hGo z hz
    have hun := hgoG.mem_unitary z hz
    obtain ⟨-, hb2, hb3⟩ := hA.norm_spinorField_and_potentials_le z (hExO hz)
    refine ⟨?_, by rw [hph]; exact hgoS z hz, by rw [ha1, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun]; exact hb2,
      by rw [ha3, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hun]; exact hb3⟩
    rw [heqE e _ (hP.isEquivariant z)]
    have : perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric e c z = 0 := by
      simp only [perturbedEquations]; rw [(hloc z hz).1]; exact hW.perturbedEquations_eq_zero z (hExO hz)
    rw [this, map_zero]
  have hFar : ∀ j, IteratedFDerivBoundedOn j (CF j) (c' - hyperbolicProductSeed) (closedExterior (R + 1 / 4)) := fun j =>
    hCF j R c' e hc'sm hP.contDiff.contDiffOn (iteratedFDerivBoundedOn_mono (hK (j + 1)) le_rfl le_rfl (Set.subset_univ _))
      (fun z hz => ⟨hP.isEquivariant z, (hpt z hz).1,
        ⟨(hpt z hz).2.1.1.trans (hCδ.trans (min_le_left _ _)), (hpt z hz).2.1.2⟩, (hpt z hz).2.2⟩)
  have hExR' : openExterior R' ⊆ openExterior R := fun z (hz : R' < ‖z‖) => show R < ‖z‖ from lt_of_le_of_lt (le_max_left _ _) hz
  have hExR'2 : ∀ z ∈ openExterior R', R₂ ≤ ‖z‖ := fun z (hz : R' < ‖z‖) => (le_max_right R R₂).trans (le_of_lt hz)
  have hvol : ∀ z ∈ openExterior R, (warpedMetric τ).volumeDensity z = coshWeight z := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := warpedMetric_apply_of_one_le_norm hτ (hEx1 z hz).le
    simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, h1, h2, h3, mul_zero, Real.exp_zero, one_mul, coshWeight]
  have hdfv : ∀ z ∈ openExterior R, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c' z * coshWeight z = defectVolumeDensity t₀ t' τ c z := by
    intro z hz
    obtain ⟨-, -, -, -, -, -, -, -, -, hdf, -⟩ := hGo z hz
    rw [hdf, (hloc z hz).2, defectVolumeDensity, hvol z hz]
  have hev : ∀ᶠ z in cocompact ℂ, z ∈ openExterior R := by
    filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz
    simpa [openExterior, mem_closedBall_zero_iff] using hz
  have hph'lim : Tendsto (spinorField c') (cocompact ℂ) (𝓝 basePointSpinor) := by
    have hact : Continuous (bifundamentalDoubletFirstRep.groupAction) := hV.contDiff_groupAction.continuous
    have h1 : Tendsto (fun z => (bifundamentalDoubletFirstRep.groupAction (go z), spinorField c z)) (cocompact ℂ) (𝓝 (bifundamentalDoubletFirstRep.groupAction 1, basePointSpinor)) :=
      ((hact.tendsto 1).comp hgolim).prodMk_nhds hphlim
    have h2 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp h1
    simp only [hV.groupAction_one, ContinuousLinearMap.one_apply] at h2
    refine h2.congr' ?_
    filter_upwards [hev] with z hz
    obtain ⟨-, -, -, -, hph, -⟩ := hGo z hz
    exact hph.symm
  have hIntM : IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c' z * coshWeight z) (openExterior R') :=
    (hA.integrableOn_defectVolumeDensity.mono_set (hExR'.trans hExO)).congr_fun (fun z hz => (hdfv z (hExR' hz)).symm)
      (isOpen_openExterior R').measurableSet
  have hEnM : ∫ z in openExterior R', planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c' z * coshWeight z ≤ M := by
    rw [setIntegral_congr_fun (isOpen_openExterior R').measurableSet (fun z hz => hdfv z (hExR' hz))]
    refine le_trans (setIntegral_mono_set hA.integrableOn_defectVolumeDensity ?_ (hExR'.trans hExO).eventuallyLE) hA.integral_defectVolumeDensity_le
    refine ae_restrict_of_forall_mem isOpen_compl_singleton.measurableSet fun z _ => ?_
    have hP1 := ((hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z).2.2.2.2.1
    have hQ1 := ((hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z).2.2.2.2.2.1
    have := defectDensity_nonneg h₀ h' (warpedMetric τ) c z
    have : 0 ≤ (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z := by nlinarith
    simp only [Pi.zero_apply, defectVolumeDensity, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]
    positivity
  have hFT : ∀ j, ExpWeightedDerivL2BoundOutsideBall (R' + 3) d j (CT j) (c' - hyperbolicProductSeed) := fun j =>
    hCT j c' (hc'sm.mono hExR') (fun z hz => by
      obtain ⟨-, -, -, -, -, -, -, -, heq', -⟩ := hGo z (hExR' hz)
      refine ⟨?_, ⟨(hpt z (hExR' hz)).2.1.1.trans (hCδ.trans (min_le_right _ _)), (hpt z (hExR' hz)).2.1.2⟩,
        (hpt z (hExR' hz)).2.2⟩
      rw [heq', (hloc z (hExR' hz)).1, heqn z (hExO (hExR' hz)) (Or.inr (hExR'2 z hz)), map_zero])
      hph'lim hIntM hEnM
  have hc'sE : ContDiffOn ℝ ∞ (c' - hyperbolicProductSeed) (openExterior R) := hc'sm.sub hSeed.1.contDiffOn
  have hFarM : ∀ j, ExpWeightedDerivL2BoundOutsideBall (R + 1) d j (CT j + compactPartBound (R' + 3) d (CF j)) (c' - hyperbolicProductSeed) := fun j =>
    expWeightedDerivL2BoundOutsideBall_of_bounded_annulus hc'sE (by linarith) (fun z hz _ => (hFar j) j le_rfl z (show R + 1 / 4 ≤ ‖z‖ by linarith))
      (hFT j)
  have hcfar : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall (R + 1) 0 j C (c - hyperbolicProductSeed) := by
    intro j
    obtain ⟨Cw, hBw⟩ := hW.weightedConfiguration.exists_weightedBounds j
    refine ⟨Cw, expWeightedDerivL2BoundOutsideBall_of_weightedL2BoundAwayFromOrigin hBw.bound_away_from_origin (by linarith) fun z hz => ?_⟩
    have hev1 : (c - referenceConfiguration τ y) =ᶠ[𝓝 z] (c - hyperbolicProductSeed) := by
      filter_upwards [(isOpen_openExterior 1).mem_nhds (show (1 : ℝ) < ‖z‖ by linarith)] with x hx
      simp only [Pi.sub_apply, (hSeed.2.2.2.2.2.1 τ hτ y).2.1 x (le_of_lt hx)]
    exact congrArg norm ((hev1.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds)
  have hc'far : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall (R + 1) 0 j C (planarGaugeAction hyperbolicPlaneProductMetric go c - hyperbolicProductSeed) := fun j =>
    ⟨_, expWeightedDerivL2BoundOutsideBall_zero_of_nonneg hc'sE (by linarith) hd.le (hFarM j)⟩
  have hgofar : ∀ j, ∃ C', ExpWeightedDerivL2BoundOutsideBall (R + 1) 0 j C' fun z => go z - 1 := by
    intro j
    obtain ⟨Cg, hCg⟩ := (Fact.out : GaugeDecayOfTransformedFieldDecay) R (R + 1) c go (by linarith) (by linarith) hcE hgoG hgolim
      hcfar hc'far j
    have hgs : ContDiffOn ℝ ∞ (fun z => go z - 1) (openExterior R) := hgoG.contDiffOn.sub contDiffOn_const
    have hKc : IsCompact (closedBall (0 : ℂ) (R + 1 + 1) ∩ {z | R + 1 ≤ ‖z‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn ((continuousOn_iteratedFDerivNorm (isOpen_openExterior R) hgs j).mono
      fun z hz => show R < ‖z‖ by have h2 : R + 1 ≤ ‖z‖ := hz.2; linarith)
    refine ⟨_, expWeightedDerivL2BoundOutsideBall_of_bounded_annulus (B := B) hgs (by linarith) (fun z hz1 hz2 => ?_) hCg⟩
    have := hB z ⟨mem_closedBall_zero_iff.2 hz2, hz1⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  set U : Set ℂ := openExterior R ∩ ball 0 (R + 3) with hU
  have hUo : IsOpen U := (isOpen_openExterior R).inter isOpen_ball
  have hUU0 : U ⊆ U0 := fun z hz => ⟨hExO hz.1, hz.2⟩
  have hUE : U ⊆ openExterior R := Set.inter_subset_left
  have hgiU : IsSmoothUnitaryGauge U gi := ⟨hgiG.contDiffOn.mono hUU0, fun z hz => hgiG.mem_unitary z (hUU0 hz)⟩
  have hgoU : IsSmoothUnitaryGauge U go := ⟨hgoG.contDiffOn.mono hUE, fun z hz => hgoG.mem_unitary z (hUE hz)⟩
  set h : ℂ → GaugeAmbientAlgebra 2 2 := fun z => go z * star (gi z) with hh
  have hhG : IsSmoothUnitaryGauge U h := ⟨hgoU.contDiffOn.mul ((starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hgiU.contDiffOn),
    fun z hz => mul_mem (hgoU.mem_unitary z hz) (Unitary.star_mem (hgiU.mem_unitary z hz))⟩
  have hmHU : hyperbolicPlaneProductMetric.IsSmoothPositiveOn U := isSmoothPositiveOn_mono hmH hUo (Set.subset_univ _)
  have hmZU : (warpedMetric τ).IsSmoothPositiveOn U := isSmoothPositiveOn_mono hmO hUo (hUU0.trans Set.inter_subset_left)
  have hcU : ContDiffOn ℝ ∞ c U := hcO.mono (hUU0.trans Set.inter_subset_left)
  have hc1U : ContDiffOn ℝ ∞ c1 U := hc1sm.mono hUU0
  obtain ⟨hgmsm, -, -, -⟩ := (Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric U hmHU gi hgiU c hcU
  obtain ⟨-, hcomp, -, -⟩ := (Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric U hmHU h hhG c hcU
  obtain ⟨-, -, -, hGh⟩ := (Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric U hmHU h hhG c1 hc1U
  have hσ0 : ∀ x ∈ U, (warpedMetric τ).logConformalFactor x = hyperbolicPlaneProductMetric.logConformalFactor x := fun x hx => by
    rw [(warpedMetric_apply_of_one_le_norm hτ (hEx1 x hx.1).le).1]; rfl
  have hhgi : IsSmoothUnitaryGauge U (h * gi) := ⟨hhG.contDiffOn.mul hgiU.contDiffOn, fun z hz => mul_mem (hhG.mem_unitary z hz) (hgiU.mem_unitary z hz)⟩
  have hkey : ∀ x ∈ U, planarGaugeAction hyperbolicPlaneProductMetric h c1 x = c' x := by
    intro x hx
    have e1 : c1 x = planarGaugeAction hyperbolicPlaneProductMetric gi c x :=
      gaugeAction_congr hmZU hmHU hgiU hgiU hcU hcU hx (hσ0 x hx) EventuallyEq.rfl rfl
    have e2 : planarGaugeAction hyperbolicPlaneProductMetric h c1 x = planarGaugeAction hyperbolicPlaneProductMetric h (planarGaugeAction hyperbolicPlaneProductMetric gi c) x :=
      gaugeAction_congr hmHU hmHU hhG hhG hc1U hgmsm hx rfl EventuallyEq.rfl e1
    have e3 : planarGaugeAction hyperbolicPlaneProductMetric (h * gi) c x = planarGaugeAction hyperbolicPlaneProductMetric go c x := gaugeAction_congr hmHU hmHU hhgi hgoU hcU hcU hx rfl
      (Filter.eventually_of_mem (hUo.mem_nhds hx) fun z hz => by
        show go z * star (gi z) * gi z = go z
        rw [mul_assoc, Unitary.star_mul_self_of_mem (hgiU.mem_unitary z hz), mul_one]) rfl
    rw [e2, ← hcomp gi hgiU x hx, e3]
  set L1 : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra (1 : Fin 4) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace with hL1
  set L3 : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra (3 : Fin 4) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace with hL3
  set Lc : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace :=
    L0.prod (L2.prod (L1.prod (L3.prod (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)))) with hLc
  have hasm : ContDiffOn ℝ ∞ (potentialRe hyperbolicPlaneProductMetric c1) U :=
    (L0.contDiff.comp_contDiffOn hc1U).congr fun x _ => potentialRe_hyperbolicPlaneProductMetric c1 x
  have hbsm : ContDiffOn ℝ ∞ (potentialIm hyperbolicPlaneProductMetric c1) U :=
    (L2.contDiff.comp_contDiffOn hc1U).congr fun x _ => potentialIm_hyperbolicPlaneProductMetric c1 x
  have hpatch : ∀ j, IteratedFDerivBoundedOn j (CB j) h (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4)) := by
    intro j i hi z hz
    have hz1' : R + 1 / 4 ≤ ‖z‖ := hz.1
    have hzU : z ∈ U := ⟨show R < ‖z‖ by linarith, ball_subset_ball (by linarith) hz.2⟩
    have hz1 : 1 < ‖z‖ := hEx1 z hzU.1
    have hzI : z ∈ closedExterior (1 / 2) ∩ ball 0 (R + 2) :=
      ⟨show (1 : ℝ) / 2 ≤ ‖z‖ by linarith, ball_subset_ball (by linarith) hz.2⟩
    have hc1at : ContDiffAt ℝ ∞ c1 z := hc1U.contDiffAt (hUo.mem_nhds hzU)
    have hcmp : coordComponents (warpedMetric τ) c1 =ᶠ[𝓝 z] Lc ∘ c1 := by
      filter_upwards [(isOpen_openExterior 1).mem_nhds hz1] with x hx
      have hσx := (warpedMetric_apply_of_one_le_norm hτ (le_of_lt hx)).1
      show (potentialRe (warpedMetric τ) c1 x, potentialIm (warpedMetric τ) c1 x, firstFiberPotential c1 x, secondFiberPotential c1 x, spinorField c1 x) = Lc (c1 x)
      simp only [potentialRe, potentialIm, hσx, Real.exp_zero, one_smul]
      rfl
    have hCc := iteratedFDerivBoundedOn_congr_of_eventuallyEq hcmp (iteratedFDerivBoundedOn_mono (hIB j) le_rfl le_rfl (Set.singleton_subset_iff.2 hzI))
    have hLcat : ContDiffAt ℝ ∞ (Lc ∘ c1) z := Lc.contDiff.contDiffAt.comp z hc1at
    have ha : IteratedFDerivBoundedOn j (Kt j) (potentialRe hyperbolicPlaneProductMetric c1) {z} := by
      have h1 := iteratedFDerivBoundedOn_clm_comp Lf hLcat hCc
      have e : (Lf ∘ (Lc ∘ c1)) = potentialRe hyperbolicPlaneProductMetric c1 := funext fun x => (potentialRe_hyperbolicPlaneProductMetric c1 x).symm
      rw [e] at h1
      exact iteratedFDerivBoundedOn_mono h1 ((le_max_left _ _).trans (le_max_left _ _)) le_rfl subset_rfl
    have hb : IteratedFDerivBoundedOn j (Kt j) (potentialIm hyperbolicPlaneProductMetric c1) {z} := by
      have h1 := iteratedFDerivBoundedOn_clm_comp Lf2 hLcat hCc
      have e : (Lf2 ∘ (Lc ∘ c1)) = potentialIm hyperbolicPlaneProductMetric c1 := funext fun x => (potentialIm_hyperbolicPlaneProductMetric c1 x).symm
      rw [e] at h1
      exact iteratedFDerivBoundedOn_mono h1 ((le_max_right _ _).trans (le_max_left _ _)) le_rfl subset_rfl
    have hc'at : ContDiffAt ℝ ∞ (c' - hyperbolicProductSeed) z := hc'sE.contDiffAt ((isOpen_openExterior R).mem_nhds hzU.1)
    have hF1 := iteratedFDerivBoundedOn_mono (hFar j) le_rfl le_rfl (Set.singleton_subset_iff.2 (show z ∈ closedExterior (R + 1 / 4) from hz.1))
    have hga0 : gaugeTransformComponent h (potentialRe hyperbolicPlaneProductMetric c1) 1 =ᶠ[𝓝 z] L0 ∘ (c' - hyperbolicProductSeed) := by
      filter_upwards [hUo.mem_nhds hzU] with x hx
      have h2 : gaugeTransformComponent h (potentialRe hyperbolicPlaneProductMetric c1) 1 x = potentialRe hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric h c1) x := by rw [(hGh x hx).1]; rfl
      rw [h2, potentialRe_hyperbolicPlaneProductMetric, hkey x hx]
      show (c' x).fst 0 = L0 (c' x - hyperbolicProductSeed x)
      rw [map_sub]
      show (c' x).fst 0 = (c' x).fst 0 - (hyperbolicProductSeed x).fst 0
      have : (hyperbolicProductSeed x).fst 0 = 0 := rfl
      rw [this, sub_zero]
    have hgb0 : gaugeTransformComponent h (potentialIm hyperbolicPlaneProductMetric c1) Complex.I =ᶠ[𝓝 z] L2 ∘ (c' - hyperbolicProductSeed) := by
      filter_upwards [hUo.mem_nhds hzU] with x hx
      have h2 : gaugeTransformComponent h (potentialIm hyperbolicPlaneProductMetric c1) Complex.I x = potentialIm hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric h c1) x := by rw [(hGh x hx).2.1]; rfl
      rw [h2, potentialIm_hyperbolicPlaneProductMetric, hkey x hx]
      show (c' x).fst 2 = L2 (c' x - hyperbolicProductSeed x)
      rw [map_sub]
      show (c' x).fst 2 = (c' x).fst 2 - (hyperbolicProductSeed x).fst 2
      have : (hyperbolicProductSeed x).fst 2 = 0 := rfl
      rw [this, sub_zero]
    have hga : IteratedFDerivBoundedOn j (Kt j) (gaugeTransformComponent h (potentialRe hyperbolicPlaneProductMetric c1) 1) {z} :=
      iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_congr_of_eventuallyEq hga0.symm (iteratedFDerivBoundedOn_clm_comp L0 hc'at hF1))
        ((le_max_left _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    have hgb : IteratedFDerivBoundedOn j (Kt j) (gaugeTransformComponent h (potentialIm hyperbolicPlaneProductMetric c1) Complex.I) {z} :=
      iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_congr_of_eventuallyEq hgb0.symm (iteratedFDerivBoundedOn_clm_comp L2 hc'at hF1))
        ((le_max_right _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    exact hCB j U h (potentialRe hyperbolicPlaneProductMetric c1) (potentialIm hyperbolicPlaneProductMetric c1) z hUo hzU hhG hasm hbsm ha hb hga hgb i (by omega) z rfl
  refine ⟨gi, go, hgiG, hgiE, hgiT, hgiA, expBoundedOnLeftHalfPlane_mono hTA (fun j => (le_max_left _ _).trans (hCle1 j)),
    expBoundedOnLeftHalfPlane_mono hTb (fun j => (le_max_left _ _).trans (hCle1 j)),
    expBoundedOnLeftHalfPlane_mono hTp (fun j => (le_max_left _ _).trans (hCle1 j)), hgoG, hgoE, hgolim,
    fun j => ⟨expWeightedDerivL2BoundOutsideBall_mono (hFarM j) (hCle3 j), hgofar j⟩,
    fun j => iteratedFDerivBoundedOn_mono (hpatch j) (hCle2 j) le_rfl subset_rfl⟩

instance instFactExistsInnerOuterGaugesWithBounds
    [Fact TemporalGaugeOnPuncturedDisc] [Fact UniformExpBoundsOnLeftHalfPlane] [Fact ExistsUnitaryGaugeOnExterior] [Fact ExteriorDerivBoundsOfSlice] [Fact UniformExpDecayInUnitaryGauge] [Fact GaugeDecayOfTransformedFieldDecay] [Fact PuncturedDiscBoundsOfCylinderBounds]
    [Fact TransitionFunctionBounds] [Fact GaugeActionCoordFormulas] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact CylinderFrameFormulas] [Fact ConformalCoordChangeCovariance]
    [Fact CylinderChartProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact ExistsInnerOuterGaugesWithBounds := ⟨existsInnerOuterGaugesWithBounds⟩

end MonopoleEquations
