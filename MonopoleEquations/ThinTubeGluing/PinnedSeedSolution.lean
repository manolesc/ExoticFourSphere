import MonopoleEquations.ThinTubeGluing.LocalGluingCongruence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalGluingCongr

theorem contDiffOn_fieldSpace_mk {A : GaugePotential 2 2} {Φ : RealFourSpace → MatterSpace} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (A x, Φ x) : FieldSpace)) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (hA.prodMk hΦ)

theorem zero_mem_normalSlice : (0 : RepresentationSpace) ∈ normalSlice := fun _ => inner_zero_right _

theorem apply_firstRepBasePointAtOne_eq_diagonalImagUnit {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) : n firstRepBasePointAtOne = diagonalImagUnit := by
  have h := (hT.apply_seed_add_of_mem_normalSlice 0 zero_mem_normalSlice (by simpa using hT.radius_pos_and_le.1)).1
  simpa using h

theorem differential_firstRepBasePointAtOne_eq_zero {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) : distSeedOrbit firstRepBasePointAtOne = 0 := by
  have h := (hT.apply_seed_add_of_mem_normalSlice 0 zero_mem_normalSlice (by simpa using hT.radius_pos_and_le.1)).2
  simpa using h

theorem seed_isPinnedSolution_of_cutoff_eq_one [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (U : Set RealFourSpace)
    (f ρ lam : RealFourSpace → ℝ) (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hl : ContDiffOn ℝ ∞ lam U) (h1 : ∀ x ∈ U, ρ x = 1) :
    LocalConfiguration.IsPinnedSolution ⟨U, e, seedPotential e f, fun _ => firstRepBasePointAtOne⟩ n f ρ lam := by
  obtain ⟨_, _, _, hsA, hpt, _, hsymb, _⟩ := (Fact.out : SeedAndUnitaryGaugeReduction) e U f he hf
  refine ⟨⟨he, hsA, contDiffOn_const⟩, hf, hρ, hl, fun b x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hF, _, hmu, _⟩ := hpt x hx
    show bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (seedPotential e f) (fun _ => firstRepBasePointAtOne) x b = curvatureEquationRhs n e f ρ lam b (x, firstRepBasePointAtOne)
    simp only [QuaternionicRepresentation.curvatureResidual, curvatureEquationRhs, h1 x hx, apply_firstRepBasePointAtOne_eq_diagonalImagUnit hT, hmu b]
    rw [PiLp.sub_apply, (hF b).1, hmu b]
    module
  · obtain ⟨_, hc, _, _⟩ := hpt x hx
    show bifundamentalDoubletFirstRep.chiralOperator e (seedPotential e f) (fun _ => firstRepBasePointAtOne) x = chiralEquationRhs e f ρ (x, firstRepBasePointAtOne)
    have h := hsymb (seedPotential e f) (fun _ => firstRepBasePointAtOne) x
    have h0 : twistedCovariantDeriv e f (seedPotential e f) (fun _ => firstRepBasePointAtOne) x = 0 := hc
    rw [h0, map_zero] at h
    have h2 : chiralEquationRhs e f ρ (x, firstRepBasePointAtOne) = chiralEquationRhs e f (fun _ => 1) (x, firstRepBasePointAtOne) := by simp only [chiralEquationRhs, h1 x hx]
    rw [h2]; exact (sub_eq_zero.1 h.symm)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem contDiffOn_localize {u : X → ℝ} (h : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (𝒜.localize u a) (𝒜.chartTarget a) :=
  contMDiffOn_iff_contDiffOn.1 (h.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)))

theorem one_mem_ineffectiveKernel [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := ⟨one_mem _, (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).groupAction_one⟩

theorem fieldEquations_eq_pinnedPerturbation_of_seedEquivalent [Fact SeedAndUnitaryGaugeReduction] [Fact LocalUnitaryGaugeExistsUnique] [Fact DeformationOperatorCalculus] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {O : Set X} (hO : IsOpen O) (lam : X → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor) (hρ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.cutoff)
    (hl : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.IsLocallySeedEquivalent O c₀)
    (h1 : ∀ p ∈ O, S.cutoff p = 1) (a : Fin 𝒜.numCharts) (y : RealFourSpace) (hy : y ∈ 𝒜.chartTargetOver O a) :
    periodicFieldEquations (S.metric.frame a) (c₀.toFields a) y = S.pinnedPerturbation n 1 lam a y (c₀.matterField a y) := by
  set U := 𝒜.chartTargetOver O a with hU
  set e := S.metric.frame a with he_def
  set f := 𝒜.localize S.conformalFactor a with hf_def
  have hUo : IsOpen U := isOpen_chartTargetOver hO a
  have he : e.IsSmoothOn U := isSmoothOn_mono (S.metric.frame_isSmoothOn a) hUo (fun x hx => hx.1)
  have hfU : ContDiffOn ℝ ∞ f U := (contDiffOn_localize hf a).mono (fun x hx => hx.1)
  have hρU : ContDiffOn ℝ ∞ (fun x => 1 * 𝒜.localize S.cutoff a x) U :=
    contDiffOn_const.mul ((contDiffOn_localize hρ a).mono (fun x hx => hx.1))
  have hlU : ContDiffOn ℝ ∞ (𝒜.localize lam a) U := (contDiffOn_localize hl a).mono (fun x hx => hx.1)
  have h1U : ∀ x ∈ U, (fun x => 1 * 𝒜.localize S.cutoff a x) x = 1 := fun x hx => by
    simp only [FiniteAtlas.localize, Function.comp_apply, one_mul]; exact h1 _ hx.2
  have hpin := seed_isPinnedSolution_of_cutoff_eq_one hT e U f _ _ he hfU hρU hlU h1U
  have hcf : ContDiffOn ℝ ∞ (c₀.toFields a) U := contDiffOn_fieldSpace_mk (hc.isConfigurationOver.contDiffOn_potential a) (hc.isConfigurationOver.contDiffOn_matterField a)
  have hLoc : LocalConfiguration.IsLocallyGaugeEquivalent ⟨U, e, seedPotential e f, fun _ => firstRepBasePointAtOne⟩ (c₀.potential a) (c₀.matterField a) := by
    intro y' hy'
    obtain ⟨r, hr, g₀, hball, hun, hg⟩ := hc.locallyGaugeEquivalent_seed a y' hy'
    refine ⟨r, hr, fun x => star (g₀ x), hball, isSmoothUnitaryOn_star hun, fun z hz => ?_⟩
    have hW : e.IsSmoothOn (ball y' r) := isSmoothOn_mono he isOpen_ball hball
    obtain ⟨-, -, -, hcomp, hgam, -⟩ := ((Fact.out : DeformationOperatorCalculus).2 e (ball y' r) 0 (c₀.toFields a) hW
      (by simpa using contDiffOn_const) (hcf.mono hball) (fun x _ g _ v => by simp)).2.2.2.2.2 g₀ hun
    have k1 := hcomp (fun x => star (g₀ x)) (isSmoothUnitaryOn_star hun) hz
    have k2 : fieldGaugeTransform e (fun x => star (g₀ x) * g₀ x) (c₀.toFields a) z = fieldGaugeTransform e (fun _ => 1) (c₀.toFields a) z := by
      apply fieldGaugeTransform_congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact Unitary.star_mul_self_of_mem (hun.mem_unitary x hx)
    have k3 := (hgam 1 one_mem_ineffectiveKernel).2 hz
    have k4 : fieldGaugeTransform e g₀ (c₀.toFields a) z = WithLp.toLp 2 (seedPotential e f z, firstRepBasePointAtOne) := by
      obtain ⟨hA, hΦ⟩ := hg z hz
      show WithLp.toLp 2 (gaugeTransform e g₀ (c₀.potential a) z, bifundamentalDoubletFirstRep.groupAction (g₀ z) (c₀.matterField a z)) = _
      exact congrArg₂ (fun p q => (WithLp.toLp 2 (p, q) : FieldSpace)) hA hΦ
    have k5 : fieldGaugeTransform e (fun x => star (g₀ x)) (fieldGaugeTransform e g₀ (c₀.toFields a)) z =
        fieldGaugeTransform e (fun x => star (g₀ x)) (fun x => WithLp.toLp 2 (seedPotential e f x, firstRepBasePointAtOne)) z :=
      fieldGaugeTransform_congr_of_apply_eq e _ k4
    have heq := k5.symm.trans (k1.trans (k2.trans k3))
    exact ⟨congrArg (fun v : FieldSpace => v.fst) heq, congrArg (fun v : FieldSpace => v.snd) heq⟩
  obtain ⟨-, hsol, -⟩ := ((Fact.out : LocalUnitaryGaugeExistsUnique) δ₀ n hT ⟨U, e, seedPotential e f, fun _ => firstRepBasePointAtOne⟩ f hpin.isSmooth hfU).2.2 _ _ hLoc
  have hP := hsol _ _ hpin
  show WithLp.toLp 2 (bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e (c₀.potential a) (c₀.matterField a) y, bifundamentalDoubletFirstRep.chiralOperator e (c₀.potential a) (c₀.matterField a) y) =
    equationRhs n e f (fun y => 1 * 𝒜.localize S.cutoff a y) (𝒜.localize lam a) y (c₀.matterField a y)
  simp only [equationRhs]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · exact PiLp.ext fun b => hP.curvatureResidual_eq b y hy
  · exact hP.chiralOperator_eq y hy
end

end LocalGluingCongr
end MonopoleEquations
