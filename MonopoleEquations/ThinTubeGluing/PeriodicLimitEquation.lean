import MonopoleEquations.ThinTubeGluing.PeriodicLimitUniformBounds
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicLimitSolution

theorem tendstoSmoothLocally_const {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Filter ι) {f : RealFourSpace → W}
    (hf : ContDiff ℝ ∞ f) : TendstoSmoothLocally l univ (fun _ => f) f :=
  ⟨isOpen_univ, hf.contDiffOn, fun _ _ _ => ⟨1, one_pos, fun ε hε => Filter.Eventually.of_forall fun _ =>
    ⟨hf.contDiffOn, fun j _ y _ => by simp only [sub_self, norm_zero]; exact hε.le⟩⟩⟩

theorem tendstoSmoothLocally_clm_apply {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (l : Ultrafilter ι)
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (L : W →L[ℝ] W') (hS : TendstoSmoothLocally (l : Filter ι) univ f g) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n x => L (f n x)) (fun x => L (g x)) := by
  have hSC : TendstoSmoothLocallyProperties := Fact.out
  have hU : UniformContDiffBoundClosure := Fact.out
  obtain ⟨hlb, -, hpt, -⟩ := (hSC ι RealFourSpace W univ f g).1 l hS
  refine (hSC ι RealFourSpace W' univ (fun n x => L (f n x)) (fun x => L (g x))).2.2 l isOpen_univ ?_ ?_
  · intro x hx k
    obtain ⟨r, hr, hub⟩ := hlb x hx k
    exact ⟨r, hr, (hU ι RealFourSpace W W' W' l (fun _ => ball x r)).2.2.2.1 k L f hub⟩
  · intro x hx
    exact (L.continuous.tendsto _).comp (hpt x hx)

theorem complexCoord_complexEmbedding_and_coords_eq_zero (hC : CoverCoordinateDeckProperties) (u : ℂ) : planeComplexCoord (complexEmbedding u) = u ∧ complexEmbedding u 1 = 0 ∧ complexEmbedding u 3 = 0 := by
  obtain ⟨-, -, -, -, -, -, hpt, hl0, -⟩ := hC
  rw [← hl0 u]
  exact ⟨(hpt u 0 0).1, (hpt u 0 0).2.1, (hpt u 0 0).2.2⟩

theorem screwMotion_complexEmbedding (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (u : ℂ) : L.screwMotion (complexEmbedding u) = ofCoords (cubeRootOfUnity * u) L.screwShift 0 := by
  obtain ⟨h1, h2, h3⟩ := complexCoord_complexEmbedding_and_coords_eq_zero hC u
  simp [DeckLattice.screwMotion, DeckLattice.deckTransform, h1, h2, h3]

theorem isEquivariant_limit (hC : CoverCoordinateDeckProperties) {ι : Type} {l : Ultrafilter ι} (F : TubeFieldFamily ι) (G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)
    (z : ℂ → FieldSpace) (h' : GaugeAmbientAlgebra 2 2) (hmesh : Tendsto (fun n => (F.lattice n).mesh) (l : Filter ι) (𝓝 0))
    (hρ : Tendsto F.radius (l : Filter ι) atTop)
    (hev : ∀ᶠ n in (l : Filter ι), IsTubeBackground (F.lattice n) (F.radius n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n) ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧ IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n))
    (hz : TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z)) (ha : TendstoSmoothLocally (l : Filter ι) univ a fun _ => h') :
    IsThreefoldEquivariant h' z := by
  have hSC : TendstoSmoothLocallyProperties := Fact.out
  intro u
  set x := complexEmbedding u
  obtain ⟨hpzx, -, -⟩ := complexCoord_complexEmbedding_and_coords_eq_zero hC u
  have T1 : Tendsto (fun n => F.gaugeTransformedField G n x) (l : Filter ι) (𝓝 (pullback z x)) := tendsto_apply_of_tendstoSmoothLocally hz tendsto_const_nhds
  have hsh : Tendsto (fun n => (F.lattice n).screwShift) (l : Filter ι) (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hmesh
    exact le_max_left _ _
  have hptc : Continuous fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hsm, -⟩ := hC
    exact hsm.continuous
  have hdz : Tendsto (fun n => (F.lattice n).screwMotion x) (l : Filter ι) (𝓝 (complexEmbedding (cubeRootOfUnity * u))) := by
    have e : complexEmbedding (cubeRootOfUnity * u) = ofCoords (cubeRootOfUnity * u) 0 0 := by
      obtain ⟨-, -, -, -, -, -, -, hl0, -⟩ := hC
      exact (hl0 _).symm
    rw [e]
    simp only [x, screwMotion_complexEmbedding hC]
    exact (hptc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hsh.prodMk_nhds tendsto_const_nhds))
  have T2 : Tendsto (fun n => F.gaugeTransformedField G n ((F.lattice n).screwMotion x)) (l : Filter ι) (𝓝 (pullback z (complexEmbedding (cubeRootOfUnity * u)))) :=
    tendsto_apply_of_tendstoSmoothLocally hz hdz
  have T3 : Tendsto (fun n => a n x) (l : Filter ι) (𝓝 h') := tendsto_apply_of_tendstoSmoothLocally ha tendsto_const_nhds
  have hfd : Tendsto (fun n => fderiv ℝ (a n) x) (l : Filter ι) (𝓝 0) := by
    obtain ⟨-, hd, -⟩ := (hSC ι RealFourSpace (GaugeAmbientAlgebra 2 2) univ a fun _ => h').1 l ha
    have := tendsto_apply_of_tendstoSmoothLocally hd (tendsto_const_nhds (x := x))
    simpa using this
  have T5 := ((continuous_deckRelationRightSide branchedCoverMetric.orthonormalFrame x).tendsto _).comp (T3.prodMk_nhds (T2.prodMk_nhds hfd))
  rw [deckRelationRightSide_zero] at T5
  have hev2 : ∀ᶠ n in (l : Filter ι), F.gaugeTransformedField G n x =
      deckRelationRightSide branchedCoverMetric.orthonormalFrame x (a n x, F.gaugeTransformedField G n ((F.lattice n).screwMotion x), fderiv ℝ (a n) x) := by
    filter_upwards [hev, hρ.eventually_gt_atTop (threeHalvesRadius x)] with n hn hxρ
    obtain ⟨hbg, hh, hc, hX, hN⟩ := hn
    exact fieldGaugeTransform_eq_deckRelationRightSide hbg hh hc hX hN x hxρ
  have T6 : Tendsto (fun n => F.gaugeTransformedField G n x) (l : Filter ι) (𝓝 (fieldSymmetryAction (rotationLift thirdTurnAngle h') (pullback z (complexEmbedding (cubeRootOfUnity * u))))) :=
    (T5.congr' (hev2.mono fun n hn => hn.symm))
  have hlim := tendsto_nhds_unique T1 T6
  obtain ⟨hpz2, -, -⟩ := complexCoord_complexEmbedding_and_coords_eq_zero hC (cubeRootOfUnity * u)
  simp only [pullback, hpz2, x, hpzx] at hlim
  exact hlim

theorem eqn_limit_eq_nonlinearity (hC : CoverCoordinateDeckProperties) (hOp : DeformationOperatorCalculus) (hUp : PlaneLiftCompatibility) {ι : Type} {l : Ultrafilter ι} (F : TubeFieldFamily ι)
    (N₀ : RealFourSpace → MatterSpace → EquationSpace) (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2) (z : ℂ → FieldSpace) (hadm : F.IsAdmissible (l : Filter ι) N₀)
    (hG : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (G n) (tube (F.radius n))) (hzs : ContDiff ℝ ∞ z)
    (hz : TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z)) :
    ∀ u, fieldEquations firstRepCouplings branchedCoverMetric z u = N₀ (complexEmbedding u) (z u).snd := by
  have hv : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  have hLE : EquationsPassToSmoothLimit := Fact.out
  intro u
  set x := complexEmbedding u
  obtain ⟨hpzx, hx1, hx3⟩ := complexCoord_complexEmbedding_and_coords_eq_zero hC u
  have hupz := hUp z hzs
  set D : ι → LocalConfiguration 2 2 MatterSpace := fun n => tubeLocalConfiguration (F.radius n) (F.gaugeTransformedField G n)
  set D' : LocalConfiguration 2 2 MatterSpace := ⟨univ, branchedCoverMetric.orthonormalFrame, potentialPart (pullback z), spinorPart (pullback z)⟩
  have hwf : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := hC.1
  have hSe : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).frame) D'.frame :=
    tendstoSmoothLocally_const (l : Filter ι) (contDiffOn_univ.1 hwf.contDiffOn)
  have hSA : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).potential) D'.potential := tendstoSmoothLocally_clm_apply l (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) hz
  have hSΦ : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).spinor) D'.spinor := tendstoSmoothLocally_clm_apply l (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) hz
  obtain ⟨-, hη, hDc, -⟩ := hLE 2 2 MatterSpace bifundamentalDoubletFirstRep firstRepCouplings hv ι l D D' hwf hSe hSA hSΦ
  have hsw : Tendsto (fun n => bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart (F.gaugeTransformedField G n)) (spinorPart (F.gaugeTransformedField G n)) x) (l : Filter ι)
      (𝓝 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart (pullback z)) (spinorPart (pullback z)) x)) := by
    have h1 : Tendsto (fun n => WithLp.ofLp (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart (F.gaugeTransformedField G n)) (spinorPart (F.gaugeTransformedField G n)) x))
        (l : Filter ι) (𝓝 (WithLp.ofLp (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart (pullback z)) (spinorPart (pullback z)) x))) :=
      tendsto_pi_nhds.2 fun a => tendsto_apply_of_tendstoSmoothLocally (hη a) (tendsto_const_nhds (x := x))
    have h2 := ((PiLp.continuous_toLp 2 _).tendsto _).comp h1
    exact h2
  have hD : Tendsto (fun n => bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (potentialPart (F.gaugeTransformedField G n)) (spinorPart (F.gaugeTransformedField G n)) x) (l : Filter ι)
      (𝓝 (bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (potentialPart (pullback z)) (spinorPart (pullback z)) x)) := tendsto_apply_of_tendstoSmoothLocally hDc (tendsto_const_nhds (x := x))
  have hL : Tendsto (fun n => periodicFieldEquations branchedCoverMetric.orthonormalFrame (F.gaugeTransformedField G n) x) (l : Filter ι) (𝓝 (periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback z) x)) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hsw.prodMk_nhds hD)
  have hval : Tendsto (fun n => (F.gaugeTransformedField G n x).snd) (l : Filter ι) (𝓝 (pullback z x).snd) :=
    ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.tendsto _).comp (tendsto_apply_of_tendstoSmoothLocally hz (tendsto_const_nhds (x := x)))
  have hxbox : ∀ J, threeHalvesRadius x ≤ J → x ∈ box 4 J := fun J hJ => ⟨by rw [hx1]; norm_num, by rw [hx3]; norm_num, hJ⟩
  have hUnif : TendstoUniformly (fun n w => F.nonlinearity n x w) (N₀ x) (l : Filter ι) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hadm.eventually_isCloseToModel 0 (ε / 2) (threeHalvesRadius x) (by linarith)] with n hn w
    have h1 := hn.norm_iteratedFDeriv_rhs_sub_le x (hxbox _ le_rfl) w 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h1
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hcont : ∀ᶠ n in (l : Filter ι), Continuous fun w => F.nonlinearity n x w := by
    filter_upwards [hadm.eventually_isTubeBackground_and_solvesOn, hadm.tendsto_radius.eventually_gt_atTop (threeHalvesRadius x)] with n hn hxρ
    have h1 := hn.1.contDiffOn_rhs.continuousOn
    exact h1.comp_continuous (continuous_const.prodMk continuous_id) fun w => ⟨hxρ, mem_univ w⟩
  have hN0 : Continuous (N₀ x) := hUnif.continuous hcont.frequently
  have hR : Tendsto (fun n => F.nonlinearity n x (F.gaugeTransformedField G n x).snd) (l : Filter ι) (𝓝 (N₀ x (pullback z x).snd)) :=
    hUnif.tendsto_comp hN0.continuousAt hval
  have hev : ∀ᶠ n in (l : Filter ι), periodicFieldEquations branchedCoverMetric.orthonormalFrame (F.gaugeTransformedField G n) x = F.nonlinearity n x (F.gaugeTransformedField G n x).snd := by
    filter_upwards [hadm.eventually_isTubeBackground_and_solvesOn, hG, hadm.tendsto_radius.eventually_gt_atTop (threeHalvesRadius x)] with n hn hGn hxρ
    obtain ⟨hbg, -, -, hsol⟩ := hn
    have h1 := (hOp.2 branchedCoverMetric.orthonormalFrame (tube (F.radius n)) (F.nonlinearity n) (F.field n) hbg.isTransition_screw.isLocalIsometry.source_smoothOn hbg.contDiffOn_rhs hsol.1 hbg.map_groupAction).2.2.2.2.2
      (G n) hGn
    exact h1.2.1 hsol |>.2 x hxρ
  have hlim := tendsto_nhds_unique hL (hR.congr' (hev.mono fun n hn => hn.symm))
  rw [hupz.2.1 x] at hlim
  simp only [pullback] at hlim
  rw [hpzx] at hlim
  exact hlim

end PeriodicLimitSolution
end MonopoleEquations
