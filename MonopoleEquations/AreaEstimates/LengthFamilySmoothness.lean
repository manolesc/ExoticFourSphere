import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LengthFamilySmoothness
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing.BaseGeometryConditions

variable (P : LengthIndependentData) (g : GluingData)

theorem baseBound_sub_one_lt_interpolatedBound (hpar : P.PathParameterBounds g.depth) (s : ℝ) : P.baseBound - 1 < P.interpolatedBound g.depth s := by
  obtain ⟨h1, h2, -⟩ := hpar.collarLength_spec s
  have h3 : P.collarLength P.baseBound ≤ P.collarLength (P.interpolatedBound g.depth s) := h1 ▸ h2
  unfold LengthIndependentData.collarLength at h3
  linarith

theorem isSmoothNear_of_contDiff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} (hf : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun _ => hf.contDiffAt

theorem contDiff_complexCoordinate (hP : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) : ContDiff ℝ ∞ (P.complexCoordinate τ B) := by
  obtain ⟨gi, hdif⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have h : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => P.complexCoordinate q.1.1 q.1.2 q.2) (P.admissibleParams ×ˢ univ) := hdif.contDiffOn_map
  have hi : ContDiffOn ℝ ∞ (fun x : ℂ => (((τ, B) : ℝ × ℝ), x)) univ :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hm : MapsTo (fun x : ℂ => (((τ, B) : ℝ × ℝ), x)) univ (P.admissibleParams ×ˢ univ) := fun x _ => ⟨hB, trivial⟩
  have h2 := h.comp hi hm
  exact contDiffOn_univ.mp h2

theorem complexCoordinate_injective (hP : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) : Function.Injective (P.complexCoordinate τ B) := by
  obtain ⟨gi, hdif⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  intro x y hxy
  have hx := hdif.left_inv (τ, B) hB x
  have hy := hdif.left_inv (τ, B) hB y
  simp only at hx hy hxy
  rw [← hx, ← hy, hxy]

theorem abs_scaleParameter_lt (hpar : P.PathParameterBounds g.depth) : |scaleParameter P.constants g.depth| < 2 * scaleOfModulus P.constants P.baseModulus := by
  obtain ⟨⟨h0, h1⟩, -, h2, -⟩ := hpar.scaleParameter_spec
  rw [abs_of_pos h2]; linarith

theorem infinity_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

theorem lengthFamily_baseData_coord (s : ℝ) (z : ℂ) :
    ((P.lengthFamily g).baseData s).coord z = P.complexCoordinate (P.shiftedDepth g.depth s) (P.interpolatedBound g.depth s) (P.modulusChange g.depth P.baseModulus z) := by
  simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp]

theorem lengthFamily_baseData_logDensity (s : ℝ) (z : ℂ) :
    ((P.lengthFamily g).baseData s).logDensity z = P.density (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth s) (P.interpolatedBound g.depth s) (P.modulusChange g.depth P.baseModulus z) := by
  simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData, Function.comp]

theorem lengthFamily_baseData_phaseDifferential (s : ℝ) (z : ℂ) :
    ((P.lengthFamily g).baseData s).phaseDifferential z = (P.phaseForm (P.shiftedDepth g.depth s) (P.modulusChange g.depth P.baseModulus z)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) z) := by
  simp only [LengthIndependentData.lengthFamily, pullback, LengthIndependentData.fibreData]

theorem collarLength_baseBound_pos (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) : 0 < P.collarLength P.baseBound := by
  have h1 := hP.isAdmissible.ten_mul_radius_le_stretchThreshold
  have h2 := hP.isAdmissible.one_le_neckShift
  have h3 := hpar.scaleParameter_spec.2.2.2.2.1
  unfold LengthIndependentData.collarLength LengthIndependentData.halfBaseModulus
  unfold LengthIndependentData.bumpRadius at h1
  linarith

theorem lengthFamily_coordSmooth (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (C : ℝ) :
    CoordSmooth P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  obtain ⟨gi, hdif⟩ := hP.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have h : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => P.complexCoordinate q.1.1 q.1.2 q.2) (P.admissibleParams ×ˢ univ) := hdif.contDiffOn_map
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((P.shiftedDepth g.depth p.1, P.interpolatedBound g.depth p.1), P.modulusChange g.depth P.baseModulus p.2)) :=
    ((hpar.contDiff.1.comp contDiff_fst).prodMk (hpar.contDiff.2.1.comp contDiff_fst)).prodMk (hd.contDiff_modulusChange.1.comp contDiff_snd)
  have hm : MapsTo (fun p : ℝ × ℂ => ((P.shiftedDepth g.depth p.1, P.interpolatedBound g.depth p.1), P.modulusChange g.depth P.baseModulus p.2))
      (univ ×ˢ g.cuspComplement) (P.admissibleParams ×ˢ univ) := fun p _ => ⟨baseBound_sub_one_lt_interpolatedBound P g hpar p.1, trivial⟩
  have e : (fun p : ℝ × ℂ => ((P.lengthFamily g).baseData p.1).coord p.2) =
      fun p => P.complexCoordinate (P.shiftedDepth g.depth p.1) (P.interpolatedBound g.depth p.1) (P.modulusChange g.depth P.baseModulus p.2) := funext fun p => lengthFamily_baseData_coord P g _ _
  unfold CoordSmooth; rw [e]
  have h3 := h.comp hφ.contDiffOn hm
  exact h3

theorem lengthFamily_logDensitySmooth (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (C : ℝ) :
    LogDensitySmooth P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  have h : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.density q.1.1 q.1.2.1 q.1.2.2 q.2)
      {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} := hP.densityProperties.contDiffOn_density
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      ((scaleParameter P.constants g.depth, P.shiftedDepth g.depth p.1, P.interpolatedBound g.depth p.1), P.modulusChange g.depth P.baseModulus p.2)) :=
    (contDiff_const.prodMk ((hpar.contDiff.1.comp contDiff_fst).prodMk (hpar.contDiff.2.1.comp contDiff_fst))).prodMk
      (hd.contDiff_modulusChange.1.comp contDiff_snd)
  have hm : MapsTo (fun p : ℝ × ℂ => ((scaleParameter P.constants g.depth, P.shiftedDepth g.depth p.1, P.interpolatedBound g.depth p.1), P.modulusChange g.depth P.baseModulus p.2))
      (univ ×ˢ g.cuspComplement) {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} :=
    fun p hp => ⟨baseBound_sub_one_lt_interpolatedBound P g hpar p.1, abs_scaleParameter_lt P g hpar, ((hd.mem_cuspComplement_iff p.2).2.2 hp.2).2⟩
  have e : (fun p : ℝ × ℂ => ((P.lengthFamily g).baseData p.1).logDensity p.2) =
      fun p => P.density (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth p.1) (P.interpolatedBound g.depth p.1) (P.modulusChange g.depth P.baseModulus p.2) := funext fun p => lengthFamily_baseData_logDensity P g _ _
  unfold LogDensitySmooth; rw [e]
  have h3 := h.comp hφ.contDiffOn hm
  exact h3

theorem lengthFamily_phaseDifferentialSmooth (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (C : ℝ) :
    PhaseDifferentialSmooth P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  have hα : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P.phaseForm q.1 q.2) (univ ×ˢ offPunctures P.baseModulus) := hP.phaseFormProperties.contDiffOn_phaseForm
  have hN := hd.contDiff_modulusChange.1
  have hφ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (P.shiftedDepth g.depth p.1, P.modulusChange g.depth P.baseModulus p.2)) :=
    (hpar.contDiff.1.comp contDiff_fst).prodMk (hN.comp contDiff_snd)
  have hm : MapsTo (fun p : ℝ × ℂ => (P.shiftedDepth g.depth p.1, P.modulusChange g.depth P.baseModulus p.2)) (univ ×ˢ g.cuspComplement) (univ ×ˢ offPunctures P.baseModulus) :=
    fun p hp => ⟨trivial, ((hd.mem_cuspComplement_iff p.2).1.mp hp.2).1⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => P.phaseForm (P.shiftedDepth g.depth p.1) (P.modulusChange g.depth P.baseModulus p.2)) (univ ×ˢ g.cuspComplement) := by
    have hc := hα.comp hφ.contDiffOn hm
    exact hc
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℂ => fderiv ℝ (P.modulusChange g.depth P.baseModulus) p.2) :=
    (contDiff_infty_iff_fderiv.mp hN).2.comp contDiff_snd
  have e : (fun p : ℝ × ℂ => ((P.lengthFamily g).baseData p.1).phaseDifferential p.2) =
      fun p => (P.phaseForm (P.shiftedDepth g.depth p.1) (P.modulusChange g.depth P.baseModulus p.2)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) p.2) :=
    funext fun p => lengthFamily_baseData_phaseDifferential P g _ _
  unfold PhaseDifferentialSmooth; rw [e]
  have h3 := h1.clm_comp h2.contDiffOn
  exact h3

theorem lengthFamily_depthPeriodOffsetSmooth (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (C : ℝ) :
    DepthPeriodOffsetSmooth P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  refine ⟨?_, ?_, contDiff_const⟩
  · exact hP.cuspDepthProperties.contDiffOn_cuspDepth.comp hd.contDiff_modulusChange.1.contDiffOn (fun z hz => ((hd.mem_cuspComplement_iff z).1.mp hz).1)
  · have hpos : ∀ s, 0 < P.interpolatedCollarLength g.depth s := fun s => lt_of_lt_of_le (collarLength_baseBound_pos P g hP hpar) (hpar.collarLength_spec s).2.1
    exact contDiff_const.div hpar.contDiff.2.2 (fun s => (hpos s).ne')

theorem lengthFamily_constantOutsideDeformationTime (hpar : P.PathParameterBounds g.depth) (hlate : P.IsStationaryAfterSix) (C : ℝ) : ConstantOutsideDeformationTime P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  have hdd : 0 ≤ P.totalDepth g.depth := by unfold LengthIndependentData.totalDepth; linarith [hpar.scaleParameter_spec.2.2.2.1]
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · show pullback _ (P.fibreData _ (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) = pullback _ (P.fibreData _ (P.shiftedDepth g.depth 0) (P.interpolatedBound g.depth 0))
    rw [(hpar.rampTime_spec σ).1 hσ, (hpar.rampTime_spec 0).1 le_rfl, (hpar.collarLength_spec σ).2.2.2.1 (hσ.trans hdd), (hpar.collarLength_spec 0).2.2.2.1 hdd]
  · have hd' : (P.lengthFamily g).deformationTime = P.totalDepth g.depth := rfl
    rw [hd'] at hσ
    have h1 : P.interpolatedCollarLength g.depth σ = P.interpolatedCollarLength g.depth (P.totalDepth g.depth + 1) :=
      ((hpar.collarLength_spec σ).2.2.2.2 hσ).trans ((hpar.collarLength_spec _).2.2.2.2 le_rfl).symm
    have hBs : P.interpolatedBound g.depth σ = P.interpolatedBound g.depth (P.totalDepth g.depth + 1) := by unfold LengthIndependentData.interpolatedBound; rw [h1]
    have t1 : 6 ≤ P.shiftedDepth g.depth σ := ((hpar.rampTime_spec σ).2.2.1).mp (by linarith)
    have t2 : 6 ≤ P.shiftedDepth g.depth (P.totalDepth g.depth + 1) := ((hpar.rampTime_spec _).2.2.1).mp (by linarith)
    refine ⟨?_, ?_⟩
    · show pullback _ (P.fibreData _ (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) =
        pullback _ (P.fibreData _ (P.shiftedDepth g.depth (P.totalDepth g.depth + 1)) (P.interpolatedBound g.depth (P.totalDepth g.depth + 1)))
      rw [(hlate _ _ _ t1).1, (hlate _ _ _ t2).1, hBs]
    · show 2 * π / P.interpolatedCollarLength g.depth σ = 2 * π / P.interpolatedCollarLength g.depth (P.totalDepth g.depth + 1)
      rw [h1]

theorem inj (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (C : ℝ) :
    CoordInjOn P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro σ x _ y _ hxy
  have h1 : P.modulusChange g.depth P.baseModulus x = P.modulusChange g.depth P.baseModulus y := complexCoordinate_injective P hP (baseBound_sub_one_lt_interpolatedBound P g hpar σ) hxy
  have h2 := congrArg (P.modulusChange P.baseModulus g.depth) h1
  rwa [hd.contDiff_modulusChange.2.2.1, hd.contDiff_modulusChange.2.2.1] at h2

theorem lengthFamily_phaseDifferentialLocallyExact (hP : P.StandardHypotheses) (hd : P.CoordinateCorrespondence g) (C : ℝ) : PhaseDifferentialLocallyExact P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro σ z hz
  have hx : P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus := ((hd.mem_cuspComplement_iff z).1.mp hz).1
  obtain ⟨ph, hph, hev⟩ := hP.phaseFormProperties.phaseForm_locally_exact (P.shiftedDepth g.depth σ) _ hx
  have hN := hd.contDiff_modulusChange.1
  have ht := hN.continuous.tendsto z
  refine ⟨ph ∘ P.modulusChange g.depth P.baseModulus, ?_, ?_⟩
  · exact (ht.eventually hph).mono fun y hy => hy.comp y hN.contDiffAt
  · filter_upwards [ht.eventually hev, ht.eventually hph] with y hy1 hy2
    show (P.phaseForm _ (P.modulusChange g.depth P.baseModulus y)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) y) = _
    rw [hy1, fderiv_comp y (hy2.differentiableAt infinity_ne_zero) (hN.differentiable infinity_ne_zero y)]

theorem lengthFamily_latticeEquivariant (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (hpun : LengthIndependentData.PunctureCoordSpec P.baseModulus) (hca : CarriesHolomorphicallySpec)
    (C : ℝ) : LatticeEquivariant P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro σ j k z hz
  have hx : P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) < g.depth / 2 := (hd.mem_cuspComplement_iff z).1.mp hz
  have hlat := (hd.modulusChange_add_lattice j k).2
  have hB := baseBound_sub_one_lt_interpolatedBound P g hpar σ
  have hN := hd.contDiff_modulusChange.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hd.mem_cuspComplement_iff _).1, hlat z, hP.cuspDepthProperties.cuspDepth_add_latticePoint, (hpun.isOpen_offPunctures_and_invariant.2 _ _ _).1]; exact hx
  · show P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus (z + g.torusLattice j k)) = P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z) + P.periodLatticePoint _ _ j k
    rw [hlat z]; exact (hP.coordinateFamilySpec.complexCoordinate_map_add_latticePoint _ _ hB _ j k).1
  · show P.density _ _ _ (P.modulusChange g.depth P.baseModulus (z + g.torusLattice j k)) = P.density _ _ _ (P.modulusChange g.depth P.baseModulus z)
    rw [hlat z]; exact hP.densityProperties.density_add_latticePoint _ _ _ hB _ j k
  · show P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus (z + g.torusLattice j k)) = P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z)
    rw [hlat z]; exact hP.cuspDepthProperties.cuspDepth_add_latticePoint _ j k
  · have hc0 : CarriesHolomorphicallyAt (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ))
        (fun y => y + rectangularLatticePoint P.baseModulus j k) (P.modulusChange g.depth P.baseModulus z) := hP.phaseFormProperties.carriesHolomorphicallyAt_add_latticePoint _ _ _ hB _ hx.1 j k
    have hZs : IsSmoothNear (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)).coord (P.modulusChange g.depth P.baseModulus z) :=
      isSmoothNear_of_contDiff (contDiff_complexCoordinate P hP hB) _
    have h1 := hca.pullback_left (isSmoothNear_of_contDiff hN z) hZs hc0
    have hfun : (P.modulusChange g.depth P.baseModulus ∘ fun y => y + g.torusLattice j k) = (fun y => y + rectangularLatticePoint P.baseModulus j k) ∘ P.modulusChange g.depth P.baseModulus :=
      funext fun y => hlat y
    have h2 : CarriesHolomorphicallyAt (pullback (P.modulusChange g.depth P.baseModulus) (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)))
        (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ)) (P.modulusChange g.depth P.baseModulus ∘ fun y => y + g.torusLattice j k) z := by
      rw [hfun]; exact h1
    exact (hca.pullback_right_iff (isSmoothNear_of_contDiff (contDiff_id.add contDiff_const) z) (isSmoothNear_of_contDiff hN _)).mpr h2

theorem lengthFamily_connectionFormAfterDeformation (hP : P.StandardHypotheses) (hpar : P.PathParameterBounds g.depth) (hd : P.CoordinateCorrespondence g) (hpun : LengthIndependentData.PunctureCoordSpec P.baseModulus) (C : ℝ) :
    ConnectionFormAfterDeformation P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C := by
  intro σ hσ z hz
  have hx := ((hd.mem_cuspComplement_iff z).1.mp hz).1
  have ht : 6 ≤ P.shiftedDepth g.depth σ := ((hpar.rampTime_spec σ).2.2.1).mp hσ
  have hs : smoothStep (P.shiftedDepth g.depth σ) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hbe : ContDiffAt ℝ ∞ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) := hP.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt (hpun.isOpen_offPunctures_and_invariant.1.mem_nhds hx)
  have hdr : DifferentiableAt ℝ (fun y => -(P.cuspDepthOfData y) / 2) (P.modulusChange g.depth P.baseModulus z) := by
    have h0 : DifferentiableAt ℝ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) := hbe.differentiableAt infinity_ne_zero
    have e : (fun y => -P.cuspDepthOfData y / 2) = fun y => (-1 / 2 : ℝ) * P.cuspDepthOfData y := funext fun y => by ring
    rw [e]; exact h0.const_mul _
  have hdh : DifferentiableAt ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) (P.modulusChange g.depth P.baseModulus z) :=
    ofRealCLM.differentiableAt.comp _ hdr
  have hN := hd.contDiff_modulusChange.1
  show (P.phaseForm (P.shiftedDepth g.depth σ) (P.modulusChange g.depth P.baseModulus z)).comp (fderiv ℝ (P.modulusChange g.depth P.baseModulus) z) =
    fderiv ℝ ((fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) ∘ P.modulusChange g.depth P.baseModulus) z
  rw [fderiv_comp z hdh (hN.differentiable infinity_ne_zero z)]
  congr 1
  unfold LengthIndependentData.phaseForm
  rw [hs]
  simp

end MonopoleEquations.LengthFamilySmoothness

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.LengthFamilySmoothness

theorem regularityConditions_holds [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact PunctureEstimatesHold] [Fact CarriesHolomorphicallySpec] : RegularityConditions := by
  intro P g hth C
  have hP := hth.standardHypotheses
  have hpar : P.PathParameterBounds g.depth := (Fact.out : DepthParameterHypotheses) P g hth
  have hd : P.CoordinateCorrespondence g := (Fact.out : GluingDictionary) P g hth
  have hlate : P.IsStationaryAfterSix := (Fact.out : LateTimeIndependence) P hP
  have hpun : LengthIndependentData.PunctureCoordSpec P.baseModulus := (Fact.out : PunctureEstimatesHold) P.baseModulus hpar.scaleParameter_spec.2.2.2.2.1
  exact ⟨lengthFamily_coordSmooth P g hP hpar hd C, lengthFamily_logDensitySmooth P g hP hpar hd C, lengthFamily_phaseDifferentialSmooth P g hP hpar hd C, lengthFamily_depthPeriodOffsetSmooth P g hP hpar hd C,
    lengthFamily_constantOutsideDeformationTime P g hpar hlate C, inj P g hP hpar hd C, lengthFamily_phaseDifferentialLocallyExact P g hP hd C, lengthFamily_latticeEquivariant P g hP hpar hd hpun Fact.out C,
    lengthFamily_connectionFormAfterDeformation P g hP hpar hd hpun C⟩

instance instFactRegularityConditions [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence]
    [Fact PunctureEstimatesHold] [Fact CarriesHolomorphicallySpec] : Fact RegularityConditions := ⟨regularityConditions_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
