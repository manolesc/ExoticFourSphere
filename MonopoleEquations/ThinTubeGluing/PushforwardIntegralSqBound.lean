import MonopoleEquations.ThinTubeGluing.FibreBallSupremumAnnulusBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open FibreBallSupremum PlanarFieldEquations DeckPeriodicTubeSolutions

theorem pushforwardIntegralSqBound_of_properties [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartIntegralFormula] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact BundleCocyclesOrthogonal]
    [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : PushforwardIntegralSqBound := by
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hD R₁ R₂ Nz Xp hP om hom hZ
  have hY : B.equationCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) B).2.1
  have hXp := hP.isEquivariantPointwise
  have hz : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, 10 ≤ ‖v‖ → Xp a y v = 0 := fun a y hy v hv =>
    hP.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v (Or.inl hv)
  obtain ⟨hR₁, hR₂⟩ := hP.radii_bounds
  obtain ⟨hqC, hqI, hqZ, -, hqB, -⟩ := (Fact.out : RightHandSideProperties).1 R₁ R₂ Nz hR₁ hP.perturbation_admissible
  have hLat := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L
  have hGc : Continuous (fibreBallSupNorm Nz) :=
    (isCompact_closedBall (0 : MatterSpace) 10).continuous_sSup (f := fun x v => ‖rhsFromZetaFrame Nz x v‖) hqC.continuous.norm
  have hcv : ∀ x, Continuous fun v => ‖rhsFromZetaFrame Nz x v‖ := fun x =>
    (hqC.continuous.comp (continuous_const.prodMk continuous_id)).norm
  have hqz : ∀ x v, 10 ≤ ‖v‖ → ‖rhsFromZetaFrame Nz x v‖ = 0 := fun x v hv => by
    rw [hqZ x v (Or.inr (Or.inr hv)), norm_zero]
  have hG0 : ∀ x, 0 ≤ fibreBallSupNorm Nz x := fun x => supClosedBallTen_nonneg _ (hcv x) (fun _ => norm_nonneg _)
  have hGle : ∀ x v, ‖rhsFromZetaFrame Nz x v‖ ≤ fibreBallSupNorm Nz x := fun x v =>
    le_supClosedBallTen _ (hcv x) (fun _ => norm_nonneg _) (hqz x) v
  have hGom : ∀ x, fibreBallSupNorm Nz x ≤ om (threeHalvesPow (planeComplexCoord x)) := fun x => supClosedBallTen_le _ _ fun v _ => hqB om hZ x v
  have hGinv : ∀ x, fibreBallSupNorm Nz (ofCoords (planeComplexCoord x) 0 0) = fibreBallSupNorm Nz x := fun x => by unfold fibreBallSupNorm; rw [hqI x 0 0]
  have hcov : ∀ x ∈ tube ρ, globalFibreBallSup Xp (T.coveringMap x) ≤ fibreBallSupNorm Nz x := by
    intro x hx
    set b := 𝒜.chartIndex (T.coveringMap x) with hbdef
    have hb : T.coveringMap x ∈ (𝒜.chart b).source := mem_chart_chartIndex_source _
    obtain ⟨k, W, hL, hxW⟩ := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD).1 b x ⟨hx, hb⟩
    have hk := (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD).2 b W k hL).2 x hxW univ isOpen_univ trivial
    have hN := hk.2.2.2.2.2.1 Xp hXp
    have hu : k x ∈ unitary (SpinGaugeMonoid 2 2) := hL.transition.mem_unitary x hxW
    show supClosedBallTen (fun v => ‖Xp b (𝒜.chart b (T.coveringMap x)) v‖) ≤ fibreBallSupNorm Nz x
    refine supClosedBallTen_le _ _ fun v _ => ?_
    have e := hN v
    rw [hP.pullback_eq x hx] at e
    have hn : ‖equationSymmetryAction (k x) (Xp b (𝒜.chart b (T.coveringMap x)) v)‖ = ‖Xp b (𝒜.chart b (T.coveringMap x)) v‖ :=
      ((Fact.out : FrameChangeActionProperties).1 (k x) (k x) hu hu).2.2.2.2.1 _
    show ‖Xp b (𝒜.chart b (T.coveringMap x)) v‖ ≤ fibreBallSupNorm Nz x
    rw [← hn, ← e]
    exact hGle x _
  have hzero : ∀ p, (T.radius p ≤ R₁ ∨ R₂ ≤ T.radius p) → globalFibreBallSup Xp p = 0 := by
    intro p hp
    refine globalFibreBallSup_eq_zero_of_forall_eq_zero fun v => hP.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo _ _ ((𝒜.chart _).map_source (mem_chart_chartIndex_source p)) v (Or.inr ?_)
    rwa [(𝒜.chart _).left_inv (mem_chart_chartIndex_source p)]
  have hoc := continuous_globalFibreBallSup hY hXp hz
  refine ⟨globalFibreBallSup Xp, hoc, norm_le_globalFibreBallSup_chart_symm hY hXp hz, ?_⟩
  have h1 : ∫ p, globalFibreBallSup Xp p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure = ∫ p in {p | R₁ ≤ T.radius p ∧ T.radius p < R₂}, globalFibreBallSup Xp p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    have : T.radius p ≤ R₁ ∨ R₂ ≤ T.radius p := by
      simp only [mem_setOf_eq, not_and_or, not_le, not_lt] at hp
      rcases hp with h | h
      · exact Or.inl h.le
      · exact Or.inr h
    rw [hzero p this]; ring
  have h2 := ((Fact.out : TubeChartIntegralFormula) X 𝒜 B S.metric Ω L ρ T hD (fun p => globalFibreBallSup Xp p ^ 2) R₁ R₂ hR₂
    (hoc.pow 2).continuousOn).2
  have huc : ContinuousOn ((fun p => globalFibreBallSup Xp p ^ 2) ∘ T.coveringMap) (tube ρ) := (hoc.pow 2).comp_continuousOn T.continuousOn_coveringMap
  have hGc2 : ContinuousOn (fun x => fibreBallSupNorm Nz x ^ 2) (tube ρ) := (hGc.pow 2).continuousOn
  have hPB1 := (Fact.out : NormalizedIntegralProperties) L ρ _ huc (fun x _ => sq_nonneg _) R₁ R₂ hR₂
  have h3 : L.normalizedIntegral R₁ R₂ ((fun p => globalFibreBallSup Xp p ^ 2) ∘ T.coveringMap) ≤ L.normalizedIntegral R₁ R₂ (fun x => fibreBallSupNorm Nz x ^ 2) :=
    hPB1.2.2.2.1 _ hGc2 fun x _ hx2 => by
      have hx : x ∈ tube ρ := show threeHalvesRadius x < ρ from hx2.trans hR₂
      exact pow_le_pow_left₀ (globalFibreBallSup_nonneg hXp _) (hcov x hx) 2
  have hPB2 := (Fact.out : NormalizedIntegralProperties) L ρ _ hGc2 (fun x _ => sq_nonneg _) R₁ R₂ hR₂
  have h4 : L.normalizedIntegral R₁ R₂ (fun x => fibreBallSupNorm Nz x ^ 2) =
      ∫ z in {z : ℂ | R₁ ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < R₂}, fibreBallSupNorm Nz (ofCoords z 0 0) ^ 2 * branchedCoverMetric.volumeDensity z :=
    hPB2.2.2.2.2.2.1 (fun z => fibreBallSupNorm Nz (ofCoords z 0 0) ^ 2) fun x _ => by
      show fibreBallSupNorm Nz x ^ 2 = fibreBallSupNorm Nz (ofCoords (planeComplexCoord x) 0 0) ^ 2
      rw [hGinv]
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (h3.trans (h4.le.trans (setIntegral_sq_fibreBallSupNorm_le_annulus Nz om hom R₁ R₂ hGc hG0 hGom)))
    hLat.1.le

instance instFactTubeChartOnRegion
    [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartIntegralFormula] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact BundleCocyclesOrthogonal]
    [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact PushforwardIntegralSqBound := ⟨pushforwardIntegralSqBound_of_properties⟩

end MonopoleEquations
