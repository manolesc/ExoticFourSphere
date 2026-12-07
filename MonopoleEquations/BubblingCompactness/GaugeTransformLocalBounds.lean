import MonopoleEquations.BubblingCompactness.GaugeTransformLimitBasic
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformLimit
open SmoothLocalConvergenceGaugeFields
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {P : QuaternionicRepresentation r s V} {l : Ultrafilter ι}

theorem uniformContDiffBound_ball_of_locallyBounded [Fact TendstoSmoothLocallyProperties] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set RealFourSpace} {f : ι → RealFourSpace → W} (hf : LocallyUniformContDiffBounded (l : Filter ι) U f)
    {x : RealFourSpace} {ρ : ℝ} (hsub : closedBall x ρ ⊆ U) (k : ℕ) :
    UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k f := by
  obtain ⟨O, _, hKO, C, hC⟩ := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f 0).2.1 l hf _ hsub
    (isCompact_closedBall x ρ) k
  exact ⟨C, hC.mono fun n hn => ⟨isOpen_ball, hn.2.1.mono (ball_subset_closedBall.trans hKO),
    fun j hj y hy => hn.2.2 j hj y (hKO (ball_subset_closedBall hy))⟩⟩

theorem uniformlyBoundedFrames_ball [Fact TendstoSmoothLocallyProperties] {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (hcv : TendstoSmoothLocally (l : Filter ι) U e e') {x : RealFourSpace} {ρ K0 : ℝ} (hsub : closedBall x ρ ⊆ U)
    (hev : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn (ball x ρ) ∧
      ∀ y ∈ ball x ρ, ‖(e n y).inverse‖ ≤ K0) :
    UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) e := by
  intro k
  obtain ⟨C, hC⟩ := uniformContDiffBound_ball_of_locallyBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally hcv) hsub k
  refine ⟨max C K0, (hC.and hev).mono fun n hn => ⟨hn.2.1, fun y hy =>
    ⟨(hn.2.2 y hy).trans (le_max_right _ _), fun j hj => (hn.1.2.2 j hj y hy).trans (le_max_left _ _)⟩⟩⟩

theorem restrict_isSmooth_mono {D : LocalConfiguration r s V} {S T : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hT : IsOpen T) (hTS : T ⊆ S) :
    (D.restrict T).IsSmooth :=
  ⟨isSmoothOn_mono h.frame_isSmoothOn hT hTS, h.potential_contDiffOn.mono hTS, h.spinor_contDiffOn.mono hTS⟩

theorem isSmoothUnitaryOn_mono {U T : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (h : IsSmoothUnitaryOn g U) (hT : T ⊆ U) : IsSmoothUnitaryOn g T :=
  ⟨h.contDiffOn.mono hT, fun x hx => h.mem_unitary x (hT hx)⟩

theorem exists_ball_restrict_isSmooth_and_unitary [Fact TendstoSmoothLocallyProperties] {D : ι → LocalConfiguration r s V} {g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace}
    {e' : Frame} {A₁ A₂ : GaugePotential r s} {Φ₁ Φ₂ : RealFourSpace → V}
    (G : ConvergesAfterGauge P (l : Filter ι) D g ⟨U, e', A₁, Φ₁⟩) (G' : ConvergesAfterGauge P (l : Filter ι) D g' ⟨U, e', A₂, Φ₂⟩)
    {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ρ > 0, ∃ K0 : ℝ, closedBall x ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x ρ)).IsSmooth ∧
      IsSmoothUnitaryOn (g n) (ball x ρ) ∧ IsSmoothUnitaryOn (g' n) (ball x ρ) ∧
      ∀ y ∈ ball x ρ, ‖((D n).frame y).inverse‖ ≤ K0 := by
  obtain ⟨ρ1, h1, hok⟩ := G.eventuallySmoothLocally x hx
  obtain ⟨ρ2, h2, hu⟩ := G.eventuallyUnitaryLocally x hx
  obtain ⟨ρ3, h3, hu'⟩ := G'.eventuallyUnitaryLocally x hx
  have hU : IsOpen U := G.frame_isSmoothOn.isOpen
  obtain ⟨ρ4, h4, hsub4⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨E, hE⟩ := G.frame_isSmoothOn.isInvertible x hx
  have hc : ContinuousAt ContinuousLinearMap.inverse (e' x) := by
    have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
    rwa [hE] at h0
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  have hce : ContinuousAt e' x := G.frame_isSmoothOn.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨ρ5, h5, hc5⟩ := Metric.continuousAt_iff.1 hce (δ / 2) (by positivity)
  obtain ⟨ρ6, h6, hcv⟩ := G.tendsto_frame.tendsto_iteratedFDeriv x hx 0
  have hev6 := hcv (δ / 4) (by positivity)
  set ρ := min (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6) / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hlt : ρ < min (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6) := by
    rw [hρdef]; have : 0 < min (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6) := by positivity
    linarith
  have m1 : ρ ≤ ρ1 := by
    have := min_le_left (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_left (min ρ1 ρ2) (min ρ3 ρ4); have := min_le_left ρ1 ρ2; linarith
  have m2 : ρ ≤ ρ2 := by
    have := min_le_left (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_left (min ρ1 ρ2) (min ρ3 ρ4); have := min_le_right ρ1 ρ2; linarith
  have m3 : ρ ≤ ρ3 := by
    have := min_le_left (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_right (min ρ1 ρ2) (min ρ3 ρ4); have := min_le_left ρ3 ρ4; linarith
  have m4 : ρ < ρ4 := by
    have := min_le_left (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_right (min ρ1 ρ2) (min ρ3 ρ4); have := min_le_right ρ3 ρ4; linarith
  have m5 : ρ ≤ ρ5 := by
    have := min_le_right (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_left ρ5 ρ6; linarith
  have m6 : ρ ≤ ρ6 := by
    have := min_le_right (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 ρ6)
    have := min_le_right ρ5 ρ6; linarith
  refine ⟨ρ, hρ, ‖(e' x).inverse‖ + 1, (closedBall_subset_ball m4).trans hsub4, ?_⟩
  filter_upwards [hok, hu, hu', hev6] with n hn1 hn2 hn3 hn6
  refine ⟨restrict_isSmooth_mono hn1 isOpen_ball (ball_subset_ball m1), isSmoothUnitaryOn_mono hn2 (ball_subset_ball m2),
    isSmoothUnitaryOn_mono hn3 (ball_subset_ball m3), fun y hy => ?_⟩
  have hy6 : y ∈ ball x ρ6 := ball_subset_ball m6 hy
  have hd1 : dist ((D n).frame y) (e' y) ≤ δ / 4 := by
    have := hn6.2 0 le_rfl y hy6
    rwa [norm_iteratedFDeriv_zero_sub_eq, ← dist_eq_norm] at this
  have hd2 : dist (e' y) (e' x) < δ / 2 := hc5 (lt_of_lt_of_le (mem_ball.1 hy) m5)
  have hd : dist ((D n).frame y) (e' x) < δ := by
    have := dist_triangle ((D n).frame y) (e' y) (e' x); linarith
  have h := hδc hd
  rw [dist_eq_norm] at h
  have := norm_le_norm_add_norm_sub' ((D n).frame y).inverse (e' x).inverse
  linarith

theorem gaugeTransform_mul_star_gaugeTransform_eqOn [Fact CurvatureGaugeCovariant] {D : LocalConfiguration r s V} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {S : Set RealFourSpace}
    (hok : (D.restrict S).IsSmooth) (hu : IsSmoothUnitaryOn g S) (hu' : IsSmoothUnitaryOn g' S) :
    EqOn (gaugeTransform D.frame (fun x => g x * star (g' x)) (gaugeTransform D.frame g' D.potential)) (gaugeTransform D.frame g D.potential) S := by
  have hc := ((Fact.out : CurvatureGaugeCovariant) r s D.frame S D.potential g' hok.frame_isSmoothOn hok.potential_contDiffOn hu').2.2.2.1 _ (isSmoothUnitaryOn_mul_star hu hu')
  refine fun x hx => (hc hx).trans ?_
  exact gaugeTransform_eqOn D.frame D.potential hok.frame_isSmoothOn.isOpen (fun y hy => mul_star_mul_cancel_of_mem_unitary (hu'.mem_unitary y hy)) hx

theorem locallyUniformContDiffBounded_mul_star [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact GaugeTransformBoundIff] [Fact CurvatureGaugeCovariant]
    {D : ι → LocalConfiguration r s V} {g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace}
    {e' : Frame} {A₁ A₂ : GaugePotential r s} {Φ₁ Φ₂ : RealFourSpace → V}
    (G : ConvergesAfterGauge P (l : Filter ι) D g ⟨U, e', A₁, Φ₁⟩) (G' : ConvergesAfterGauge P (l : Filter ι) D g' ⟨U, e', A₂, Φ₂⟩) :
    LocallyUniformContDiffBounded (l : Filter ι) U (fun n x => g n x * star (g' n x)) := by
  intro x hx k
  obtain ⟨ρ, hρ, K0, hsub, hev⟩ := exists_ball_restrict_isSmooth_and_unitary G G' hx
  have hFr : UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) (fun n => (D n).frame) :=
    uniformlyBoundedFrames_ball G.tendsto_frame hsub (hev.mono fun n h => ⟨h.1.frame_isSmoothOn, h.2.2.2⟩)
  have hB' := uniformContDiffBound_ball_of_locallyBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally G'.tendsto_potential) hsub k
  have hB := uniformContDiffBound_ball_of_locallyBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally G.tendsto_potential) hsub k
  have hUt : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (fun x => g n x * star (g' n x)) (ball x ρ) :=
    hev.mono fun n h => isSmoothUnitaryOn_mul_star h.2.1 h.2.2.1
  have hg := ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (l : Filter ι)
    (fun _ => ball x ρ)).1 k _
    (fun n => gaugeTransform (D n).frame (fun x => g n x * star (g' n x)) ((D n).applyGaugeTransform P (g' n)).potential) hB
    (hev.mono fun n h => gaugeTransform_mul_star_gaugeTransform_eqOn h.1 h.2.1 h.2.2.1)
  have ht := ((Fact.out : GaugeTransformBoundIff) r s ι (l : Filter ι) (fun _ => ball x ρ) (fun n => (D n).frame)
    (fun n => ((D n).applyGaugeTransform P (g' n)).potential) (fun n x => g n x * star (g' n x)) k hFr hUt hB').1 hg
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (GaugeAmbientAlgebra r s) (GaugeAmbientAlgebra r s) (GaugeAmbientAlgebra r s) (l : Filter ι)
    (fun _ => ball x ρ)).2.1 (k + 1) k _ _ ht (Nat.le_succ k)
    (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩

end GaugeTransformLimit
end MonopoleEquations
