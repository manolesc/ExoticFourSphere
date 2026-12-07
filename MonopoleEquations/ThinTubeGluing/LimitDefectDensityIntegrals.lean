import MonopoleEquations.ThinTubeGluing.LimitDefectDensity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LimitDefectDensityBounds

section
variable [Fact CoverCoordinateDeckProperties]

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  obtain ⟨-, -, -, -, -, -, c7, c8, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  rw [← c8 u]; exact (c7 u 0 0).1

theorem threeHalvesRadius_complexEmbedding (u : ℂ) : threeHalvesRadius (complexEmbedding u) = ‖threeHalvesPow u‖ := by rw [threeHalvesRadius, complexCoord_complexEmbedding]

theorem continuous_complexEmbedding : Continuous complexEmbedding := by
  obtain ⟨-, -, -, -, -, -, -, c8, -, c10, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have : complexEmbedding = fun u => ofCoords (u, (0 : ℝ), (0 : ℝ)).1 (u, (0 : ℝ), (0 : ℝ)).2.1 (u, (0 : ℝ), (0 : ℝ)).2.2 := by
    funext u; exact (c8 u).symm
  rw [this]
  exact c10.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_norm_threeHalvesPow : Continuous fun u : ℂ => ‖threeHalvesPow u‖ := by
  obtain ⟨-, -, -, c4, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have : (fun u : ℂ => ‖threeHalvesPow u‖) = fun u => threeHalvesRadius (complexEmbedding u) := by funext u; rw [threeHalvesRadius_complexEmbedding]
  rw [this]; exact c4.comp continuous_complexEmbedding

theorem continuous_volumeDensity : Continuous fun u : ℂ => branchedCoverMetric.volumeDensity u := by
  obtain ⟨-, -, c3, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have : (fun u : ℂ => branchedCoverMetric.volumeDensity u) = fun u => branchedCoverMetric.volumeDensity (planeComplexCoord (complexEmbedding u)) := by funext u; rw [complexCoord_complexEmbedding]
  rw [this]; exact c3.comp continuous_complexEmbedding

theorem volumeDensity_pos (u : ℂ) : 0 < branchedCoverMetric.volumeDensity u := by
  obtain ⟨-, c2, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have := (c2 (complexEmbedding u)).2; rwa [complexCoord_complexEmbedding] at this

theorem norm_threeHalvesPow (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨-, -, -, -, -, c6, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have := (c6 (complexEmbedding u)).1; rwa [threeHalvesRadius_complexEmbedding, complexCoord_complexEmbedding] at this

theorem norm_le_rpow_of_norm_threeHalvesPow_le (u : ℂ) (J : ℝ) (h : ‖threeHalvesPow u‖ ≤ J) : ‖u‖ ≤ J ^ (2 / 3 : ℝ) := by
  rw [norm_threeHalvesPow] at h
  have h1 : ‖u‖ = (‖u‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul (norm_nonneg u)]; norm_num
  rw [h1]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) _) h (by norm_num)

theorem setOf_norm_threeHalvesPow_le_subset_closedBall (J : ℝ) : {u : ℂ | ‖threeHalvesPow u‖ ≤ J} ⊆ closedBall 0 (J ^ (2 / 3 : ℝ)) :=
  fun u hu => mem_closedBall_zero_iff.mpr (norm_le_rpow_of_norm_threeHalvesPow_le u J hu)

theorem integrableOn_of_norm_threeHalvesPow_le {f : ℂ → ℝ} (hf : Continuous f) (J : ℝ) (s : Set ℂ) (hs : s ⊆ {u | ‖threeHalvesPow u‖ ≤ J}) :
    IntegrableOn f s :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (J ^ (2 / 3 : ℝ)))).mono_set
    (hs.trans (setOf_norm_threeHalvesPow_le_subset_closedBall J))

end

section
variable [Fact CoverCoordinateDeckProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance]

theorem orthonormalFrame_isSmoothOn_tube (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := by
  obtain ⟨c1, -, -, -, -, -, -, -, -, -, c11, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ⟨(c11 ρ).1, c1.contDiffOn.mono (subset_univ _), fun x _ => c1.isInvertible x trivial⟩

theorem measurableSet_annularBox (a ρ₁ ρ₂ : ℝ) : MeasurableSet (annularBox a ρ₁ ρ₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (c13 a ρ₁ ρ₂).1.isClosed.measurableSet

theorem isCompact_annularBox (a ρ₁ ρ₂ : ℝ) : IsCompact (annularBox a ρ₁ ρ₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c13, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (c13 a ρ₁ ρ₂).1

theorem annularBox_subset_tube (a ρ₁ ρ₂ ρ : ℝ) (h : ρ₂ < ρ) : annularBox a ρ₁ ρ₂ ⊆ tube ρ :=
  fun x hx => lt_of_le_of_lt hx.2.2.2 h

theorem continuousOn_defectDensity_and_eqOn_fieldGaugeTransform {K δ₁ δ₂ R₁ R₃ : ℝ} {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hz : IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ L ρ N h c) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryOn g (tube ρ)) :
    ContinuousOn (frameDefectDensity branchedCoverMetric.orthonormalFrame c) (tube ρ) ∧ EqOn (frameDefectDensity branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c)) (frameDefectDensity branchedCoverMetric.orthonormalFrame c) (tube ρ) := by
  obtain ⟨-, hop⟩ := (Fact.out : DeformationOperatorCalculus)
  obtain ⟨-, -, hdf, -, -, hga⟩ := hop branchedCoverMetric.orthonormalFrame (tube ρ) N c (orthonormalFrame_isSmoothOn_tube ρ) hz.isTubeBackground.contDiffOn_rhs hz.solvesOn.1 hz.isTubeBackground.map_groupAction
  exact ⟨hdf.continuousOn, fun x hx => ((hga g hg).2.2.1 x hx).1⟩

theorem setIntegral_defectDensity_fieldGaugeTransform_le {K δ₁ δ₂ R₁ R₃ : ℝ} {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hz : IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ L ρ N h c) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryOn g (tube ρ)) (hm : L.mesh ≤ 1 / 10)
    (R' J : ℝ) (hR : R₃ ≤ R') (hRJ : R' ≤ J) (hJ : J < ρ) :
    ∫ x in annularBox 1 R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ 100 * K := by
  obtain ⟨hcont, heq⟩ := continuousOn_defectDensity_and_eqOn_fieldGaugeTransform hz g hg
  have e1 : ∫ x in annularBox 1 R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) =
      ∫ x in annularBox 1 R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame c x * branchedCoverMetric.volumeDensity (planeComplexCoord x) :=
    setIntegral_congr_fun (measurableSet_annularBox 1 R' J) fun x hx => by rw [heq (annularBox_subset_tube 1 R' J ρ hJ hx)]
  rw [e1]
  have hdi : IsDeckInvariant L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame c) :=
    ((Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hz.isTubeBackground).2 h hz.mem_unitary c hz.solvesOn.1 hz.isDeckEquivariantField |>.1
  have hnn : ∀ x ∈ tube ρ, 0 ≤ frameDefectDensity branchedCoverMetric.orthonormalFrame c x := fun x _ => defectDensity_nonneg _ _ _
  have p1 := (Fact.out : NormalizedIntegralProperties) L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame c) hcont hnn R' J hJ
  have p2 := (Fact.out : NormalizedIntegralProperties) L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame c) hcont hnn R₃ J hJ
  have p3 := (Fact.out : NormalizedIntegralProperties) L ρ (frameDefectDensity branchedCoverMetric.orthonormalFrame c) hcont hnn R₃ R' (lt_of_le_of_lt hRJ hJ)
  have hb := (p1.2.2.2.2.2.2.1 hdi hm 1 le_rfl (by norm_num)).2
  have hsplit := p2.2.2.1 R' hR hRJ
  have hk := hz.normalizedIntegral_defectDensity_le J hJ
  have := p3.1
  linarith

theorem continuous_defectDensity (c : RealFourSpace → FieldSpace) (hc : ContDiff ℝ ∞ c) : Continuous (frameDefectDensity branchedCoverMetric.orthonormalFrame c) := by
  obtain ⟨c1, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have : frameDefectDensity branchedCoverMetric.orthonormalFrame c = fun x => defectDensityOfJet branchedCoverMetric.orthonormalFrame (x, c x, fderiv ℝ c x).1 (x, c x, fderiv ℝ c x).2.1
      (x, c x, fderiv ℝ c x).2.2 := by
    funext x; exact defectDensity_eq_defectDensityOfJet _ _ _ (hc.differentiable (by simp) x)
  rw [this]
  exact (continuous_defectDensityOfJet branchedCoverMetric.orthonormalFrame c1).comp (continuous_id.prodMk (hc.continuous.prodMk (hc.continuous_fderiv (by simp))))

theorem continuous_volumeDensity_complexCoord : Continuous fun x : RealFourSpace => branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, -, c3, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact c3

theorem volumeDensity_complexCoord_pos (x : RealFourSpace) : 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  obtain ⟨-, c2, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (c2 x).2

theorem setIntegral_defectDensity_pullback_le_of_tendsto [Fact PlaneLiftCompatibility] {ι : Type} (l : Ultrafilter ι) (F : TubeFieldFamily ι) (N₀ : RealFourSpace → MatterSpace → EquationSpace)
    (hF : F.IsAdmissible (l : Filter ι) N₀) {K δ₁ δ₂ R₁ R₃ : ℝ} (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)
    (hZ : ∀ᶠ n in (l : Filter ι), IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ (F.lattice n) (F.radius n) (F.nonlinearity n) (F.gaugeElement n) (F.field n) ∧
      IsSmoothUnitaryOn (G n) (tube (F.radius n))) (z : ℂ → FieldSpace) (hz : ContDiff ℝ ∞ z)
    (hS : TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z)) (R' J : ℝ) (hR : R₃ ≤ R') (hRJ : R' ≤ J) :
    ∫ x in annularBox 1 R' J, frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤ 100 * K := by
  obtain ⟨c1, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hup : ContDiff ℝ ∞ (pullback z) := ((Fact.out : PlaneLiftCompatibility) z hz).1
  set Kb := annularBox 1 R' J with hKb
  have hKc : IsCompact Kb := isCompact_annularBox 1 R' J
  have hsc := (Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace FieldSpace univ (F.gaugeTransformedField G) (pullback z)
  obtain ⟨-, hSd, -, hK, -⟩ := hsc.1 (l : Filter ι) hS
  obtain ⟨h0, hev⟩ := hK Kb (subset_univ _) hKc
  have hsd := (Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] FieldSpace) univ (fun n => fderiv ℝ (F.gaugeTransformedField G n)) (fderiv ℝ (pullback z))
  have h1 := ((hsd.1 _ hSd).2.2.2.1 Kb (subset_univ _) hKc).1
  have hd : ∀ᶠ n in (l : Filter ι), ∀ x ∈ Kb, DifferentiableAt ℝ (F.gaugeTransformedField G n) x :=
    hev.mono fun n ⟨O, hO, hKO, hc⟩ x hx => (hc.contDiffAt (hO.mem_nhds (hKO hx))).differentiableAt (by simp)
  have hu := eventually_abs_defectDensity_sub_lt_of_tendstoUniformlyOn branchedCoverMetric.orthonormalFrame c1 (l : Filter ι) (F.gaugeTransformedField G) (pullback z) hup Kb hKc h0 h1 hd
  set V := ∫ x in Kb, branchedCoverMetric.volumeDensity (planeComplexCoord x) with hV
  have hVnonneg : 0 ≤ V := setIntegral_nonneg (measurableSet_annularBox 1 R' J) fun x _ => (volumeDensity_complexCoord_pos x).le
  have hvi : IntegrableOn (fun x => branchedCoverMetric.volumeDensity (planeComplexCoord x)) Kb := continuous_volumeDensity_complexCoord.continuousOn.integrableOn_compact hKc
  have hui : IntegrableOn (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) Kb :=
    ((continuous_defectDensity _ hup).mul continuous_volumeDensity_complexCoord).continuousOn.integrableOn_compact hKc
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε / (V + 1) := div_pos hε (by linarith)
  have hmesh : ∀ᶠ n in (l : Filter ι), (F.lattice n).mesh ≤ 1 / 10 :=
    (hF.eventually_isCloseToModel 0 (1 / 10) 0 (by norm_num)).mono fun n h => h.mesh_le
  have hrho : ∀ᶠ n in (l : Filter ι), J < F.radius n := hF.tendsto_radius.eventually (eventually_gt_atTop J)
  obtain ⟨n, hn1, ⟨hn2, hn3⟩, hn4, hn5⟩ := ((hu _ hε').and (hZ.and (hmesh.and hrho))).exists
  obtain ⟨hcont, heq⟩ := continuousOn_defectDensity_and_eqOn_fieldGaugeTransform hn2 (G n) hn3
  have hsub := annularBox_subset_tube 1 R' J (F.radius n) hn5
  have hgi : IntegrableOn (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (F.gaugeTransformedField G n) x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) Kb := by
    have : IntegrableOn (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (F.field n) x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) Kb :=
      ((hcont.mono hsub).mul continuous_volumeDensity_complexCoord.continuousOn).integrableOn_compact hKc
    exact this.congr_fun (fun x hx => by simp only [TubeFieldFamily.gaugeTransformedField]; rw [heq (hsub hx)]) (measurableSet_annularBox 1 R' J)
  have hbd := setIntegral_defectDensity_fieldGaugeTransform_le hn2 (G n) hn3 hn4 R' J hR hRJ hn5
  have e1 : ∫ x in Kb, frameDefectDensity branchedCoverMetric.orthonormalFrame (pullback z) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) ≤
      ∫ x in Kb, (frameDefectDensity branchedCoverMetric.orthonormalFrame (F.gaugeTransformedField G n) x * branchedCoverMetric.volumeDensity (planeComplexCoord x) + ε / (V + 1) * branchedCoverMetric.volumeDensity (planeComplexCoord x)) := by
    refine setIntegral_mono_on hui (hgi.add (hvi.const_mul _)) (measurableSet_annularBox 1 R' J) fun x hx => ?_
    have := (abs_sub_lt_iff.mp (hn1 x hx)).2
    have hv := volumeDensity_complexCoord_pos x
    nlinarith
  rw [integral_add hgi (hvi.const_mul _), integral_const_mul] at e1
  have e2 : ε / (V + 1) * V ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  simp only [TubeFieldFamily.gaugeTransformedField] at hbd e1
  linarith

end

end LimitDefectDensityBounds
end MonopoleEquations
