import MonopoleEquations.ThinTubeGluing.PeriodicLimitDeckRelation
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicLimitSolution

theorem tendsto_apply_of_tendstoSmoothLocally {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {f : ι → RealFourSpace → W} {G : RealFourSpace → W} (hS : TendstoSmoothLocally l univ f G) {z : ι → RealFourSpace} {y : RealFourSpace}
    (hz : Tendsto z l (𝓝 y)) : Tendsto (fun n => f n (z n)) l (𝓝 (G y)) := by
  have hGc : Continuous G := (contDiffOn_univ.1 hS.contDiffOn).continuous
  obtain ⟨ρ, hρ, hc⟩ := hS.tendsto_iteratedFDeriv y (mem_univ y) 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hG⟩ := Metric.continuous_iff.1 hGc y (ε / 2) (by linarith)
  have h1 := hc (ε / 4) (by linarith)
  have h2 : ∀ᶠ n in l, dist (z n) y < min ρ δ := (Metric.tendsto_nhds.1 hz) _ (lt_min hρ hδ)
  filter_upwards [h1, h2] with n hn hd
  have hzb : z n ∈ ball y ρ := lt_of_lt_of_le hd (min_le_left _ _)
  have e1 := hn.2 0 le_rfl (z n) hzb
  have e2 : ‖f n (z n) - G (z n)‖ ≤ ε / 4 := by
    have h4 := (iteratedFDeriv ℝ 0 (f n) (z n) - iteratedFDeriv ℝ 0 G (z n)).le_opNorm (fun _ => 0)
    simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one] at h4
    exact h4.trans e1
  have e3 := hG (z n) (lt_of_lt_of_le hd (min_le_right _ _))
  calc dist (f n (z n)) (G y) ≤ dist (f n (z n)) (G (z n)) + dist (G (z n)) (G y) := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm]; linarith

theorem norm_iteratedFDeriv_comp_isometryEquiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : RealFourSpace ≃ᵢ RealFourSpace) (g : RealFourSpace → W) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (g ∘ φ) x‖ = ‖iteratedFDeriv ℝ j g (φ x)‖ := by
  set ψ := φ.toRealAffineIsometryEquiv
  have hψ : ∀ y, φ y = ψ.linearIsometryEquiv y + φ 0 := by
    intro y
    have h := ψ.map_vadd (0 : RealFourSpace) y
    simpa [ψ] using h
  have h1 : g ∘ φ = (fun z => g (z + φ 0)) ∘ ψ.linearIsometryEquiv := by
    funext y
    show g (φ y) = g (ψ.linearIsometryEquiv y + φ 0)
    rw [← hψ y]
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_right, ← hψ]

theorem exists_isometryEquiv_deckTransform (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (a b : ℤ) : ∃ φ : RealFourSpace ≃ᵢ RealFourSpace, ⇑φ = L.deckTransform a b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
  obtain ⟨-, -, h00, hcomp, -, hsm, -⟩ := hL L
  have hl : Function.LeftInverse (L.deckTransform (-a) (-b)) (L.deckTransform a b) := by
    intro x
    rw [hcomp, neg_add_cancel, neg_add_cancel, h00]
  have hr : Function.RightInverse (L.deckTransform (-a) (-b)) (L.deckTransform a b) := by
    intro x
    rw [hcomp, add_neg_cancel, add_neg_cancel, h00]
  exact ⟨⟨⟨L.deckTransform a b, L.deckTransform (-a) (-b), hl, hr⟩, (hsm a b).2.2⟩, rfl⟩

theorem mapsTo_deckTransform_tube (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (ρ : ℝ) (a b : ℤ) : MapsTo (L.deckTransform a b) (tube ρ) (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
  obtain ⟨-, -, -, -, hinv, -⟩ := hL L
  intro x hx
  show threeHalvesRadius (L.deckTransform a b x) < ρ
  rw [(hinv a b x).1]
  exact hx

theorem tube_mono {J ρ : ℝ} (h : J ≤ ρ) : tube J ⊆ tube ρ := fun _ hx => lt_of_lt_of_le hx h

theorem exists_ball_subset_tube (hC : CoverCoordinateDeckProperties) (x : RealFourSpace) : ∃ r > 0, ball x r ⊆ tube (threeHalvesRadius x + 1) := by
  have hs : Continuous threeHalvesRadius := hC.2.2.2.1
  have hO : IsOpen (tube (threeHalvesRadius x + 1)) := isOpen_lt hs continuous_const
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO x (show threeHalvesRadius x < threeHalvesRadius x + 1 by linarith)
  exact ⟨r, hr, hb⟩

theorem locallyUniformContDiffBounded_of_uniformContDiffBound (hC : CoverCoordinateDeckProperties) {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {f : ι → RealFourSpace → W} (hf : ∀ J k, UniformContDiffBound l (fun _ => tube J) k f) : LocallyUniformContDiffBounded l univ f := by
  have hU : UniformContDiffBoundClosure := Fact.out
  intro x _ k
  obtain ⟨r, hr, hb⟩ := exists_ball_subset_tube hC x
  refine ⟨r, hr, ?_⟩
  exact (hU ι RealFourSpace W W W l (fun _ => tube (threeHalvesRadius x + 1))).2.1 k k (fun _ => ball x r) f (hf _ k) le_rfl
    (Filter.Eventually.of_forall fun _ => ⟨isOpen_ball, hb⟩)

theorem uniformContDiffBound_comp_screwMotion (hC : CoverCoordinateDeckProperties) {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    (L : ι → DeckLattice) (J : ℝ) (U : Set RealFourSpace) (hUo : IsOpen U) (hUJ : U ⊆ tube J) (k : ℕ) (f : ι → RealFourSpace → W)
    (hf : UniformContDiffBound l (fun _ => tube J) k f) : UniformContDiffBound l (fun _ => U) k (fun n x => f n ((L n).screwMotion x)) := by
  obtain ⟨C, hC'⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hC'] with n hn
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_deckTransform hC (L n) 1 0
  have hmaps : MapsTo (L n).screwMotion U (tube J) := fun x hx => mapsTo_deckTransform_tube hC (L n) J 1 0 (hUJ hx)
  have hsm : ContDiff ℝ ∞ (L n).screwMotion := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hC
    exact ((hL (L n)).2.2.2.2.2.1 1 0).1
  refine ⟨hUo, hn.2.1.comp hsm.contDiffOn hmaps, fun j hj y hy => ?_⟩
  have e : (fun x => f n ((L n).screwMotion x)) = f n ∘ φ := by funext x; simp [hφ, DeckLattice.screwMotion]
  rw [e, norm_iteratedFDeriv_comp_isometryEquiv, hφ]
  exact hn.2.2 j hj _ (hmaps hy)

theorem frameUniformBound_orthonormalFrame_ball (hC : CoverCoordinateDeckProperties) {ι : Type} (l : Filter ι) (x : RealFourSpace) (r : ℝ) :
    UniformlyBoundedFrames l (fun _ => ball x r) (fun _ => branchedCoverMetric.orthonormalFrame) := by
  have hs : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := hC.1
  have hcd : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 hs.contDiffOn
  have hco : Continuous fun y => (branchedCoverMetric.orthonormalFrame y).inverse := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact ((hs.isInvertible y (mem_univ y)).contDiffAt_map_inverse (n := 0)).continuousAt.comp hcd.continuous.continuousAt
  intro k
  set F : RealFourSpace → ℝ := fun y => ‖(branchedCoverMetric.orthonormalFrame y).inverse‖ + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖
  have hF : Continuous F := by
    refine hco.norm.add (continuous_finsetSum _ fun j _ => ?_)
    exact (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M, Filter.Eventually.of_forall fun _ => ⟨?_, fun y hy => ?_⟩⟩
  · exact ⟨isOpen_ball, hs.contDiffOn.mono (subset_univ _), fun y _ => hs.isInvertible y (mem_univ y)⟩
  · have hyM : F y ≤ M := by
      have := hM y (ball_subset_closedBall hy)
      rwa [Real.norm_of_nonneg (by positivity)] at this
    have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨?_, fun j hj => ?_⟩
    · show ‖(branchedCoverMetric.orthonormalFrame y).inverse‖ ≤ M
      linarith
    · have h1 : ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖ :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 (by omega))
      linarith [norm_nonneg (branchedCoverMetric.orthonormalFrame y).inverse]

theorem locallyUniformContDiffBounded_normalFormGauge (hC : CoverCoordinateDeckProperties) {ι : Type} {l : Filter ι} (F : TubeFieldFamily ι) (G a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)
    (hρ : Tendsto F.radius l atTop)
    (hev : ∀ᶠ n in l, IsTubeBackground (F.lattice n) (F.radius n) branchedCoverMetric.orthonormalFrame (F.nonlinearity n) ∧ F.gaugeElement n ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
      ContDiffOn ℝ ∞ (F.field n) (tube (F.radius n)) ∧ IsDeckEquivariantField (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) ∧
      IsPeriodicNormalForm (F.lattice n) (F.radius n) (F.gaugeElement n) (F.field n) (G n) (a n))
    (hub : ∀ J k, UniformContDiffBound l (fun _ => tube J) k (F.gaugeTransformedField G)) : LocallyUniformContDiffBounded l univ a := by
  have hU : UniformContDiffBoundClosure := Fact.out
  have hT : GaugeTransformBoundIff := Fact.out
  intro x _ k
  obtain ⟨r, hr, hb⟩ := exists_ball_subset_tube hC x
  refine ⟨r, hr, ?_⟩
  set J := threeHalvesRadius x + 1
  have hev' : ∀ᶠ n in l, J ≤ F.radius n := hρ.eventually_ge_atTop J
  have hrel : ∀ᶠ n in l, IsSmoothUnitaryOn (a n) (ball x r) ∧ EqOn (potentialPart (F.gaugeTransformedField G n))
      (gaugeTransform branchedCoverMetric.orthonormalFrame (a n) (pullbackPotential (potentialPart (F.gaugeTransformedField G n)) (F.lattice n).screwMotion (fun _ => screwFrameRotation))) (ball x r) := by
    filter_upwards [hev, hev'] with n hn hJ
    obtain ⟨hbg, hh, hc, hX, hN⟩ := hn
    obtain ⟨ha, hp⟩ := potentialPart_eqOn_gaugeTransform_pullback hbg hh hc hX hN
    have hsub : ball x r ⊆ tube (F.radius n) := hb.trans (tube_mono hJ)
    exact ⟨⟨ha.contDiffOn.mono hsub, fun y hy => ha.mem_unitary y (hsub hy)⟩, hp.mono hsub⟩
  have hgc : UniformContDiffBound l (fun _ => ball x r) (k + 1) (F.gaugeTransformedField G) :=
    (hU ι RealFourSpace FieldSpace FieldSpace FieldSpace l (fun _ => tube J)).2.1 (k + 1) (k + 1) (fun _ => ball x r) _ (hub J (k + 1)) le_rfl
      (Filter.Eventually.of_forall fun _ => ⟨isOpen_ball, hb⟩)
  have hA : UniformContDiffBound l (fun _ => ball x r) (k + 1) (fun n => potentialPart (F.gaugeTransformedField G n)) :=
    (hU ι RealFourSpace FieldSpace (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) l (fun _ => ball x r)).2.2.2.1 (k + 1) (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) _ hgc
  have hAz : UniformContDiffBound l (fun _ => ball x r) (k + 1) (fun n => pullbackPotential (potentialPart (F.gaugeTransformedField G n)) (F.lattice n).screwMotion (fun _ => screwFrameRotation)) := by
    have h1 := uniformContDiffBound_comp_screwMotion hC F.lattice J (ball x r) isOpen_ball hb (k + 1) (F.gaugeTransformedField G) (hub J (k + 1))
    have h2 := (hU ι RealFourSpace FieldSpace (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) l (fun _ => ball x r)).2.2.2.1 (k + 1)
      ((pullbackTensorMap screwFrameRotation (ContinuousLinearMap.id ℝ GaugeAlgebra)).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)) _ h1
    exact h2
  have hgauge : UniformContDiffBound l (fun _ => ball x r) (k + 1)
      (fun n => gaugeTransform branchedCoverMetric.orthonormalFrame (a n) (pullbackPotential (potentialPart (F.gaugeTransformedField G n)) (F.lattice n).screwMotion (fun _ => screwFrameRotation))) :=
    (hU ι RealFourSpace (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) (CotangentTensor GaugeAlgebra) l (fun _ => ball x r)).1 (k + 1) _ _ hA
      (hrel.mono fun n hn => hn.2.symm)
  have hk2 := (hT 2 2 ι l (fun _ => ball x r) (fun _ => branchedCoverMetric.orthonormalFrame) _ a (k + 1) (frameUniformBound_orthonormalFrame_ball hC l x r)
    (hrel.mono fun n hn => hn.1) hAz).1 hgauge
  exact (hU ι RealFourSpace (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2) l (fun _ => ball x r)).2.1 (k + 1 + 1) k _ a hk2 (by omega)
    (Filter.Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)

end PeriodicLimitSolution
end MonopoleEquations
