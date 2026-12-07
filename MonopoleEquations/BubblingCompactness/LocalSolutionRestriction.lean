import MonopoleEquations.BubblingCompactness.LocalSolutionJetNorms
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSolutionJetBounds
open SmoothLocalConvergenceGaugeFields
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {l : Ultrafilter ι}

theorem isSmoothOn_mono {e : Frame} {U T : Set RealFourSpace} (h : e.IsSmoothOn U) (hT : IsOpen T) (hTU : T ⊆ U) :
    e.IsSmoothOn T := ⟨hT, h.contDiffOn.mono hTU, fun x hx => h.isInvertible x (hTU hx)⟩

theorem isSmooth_restrict_mono {D : LocalConfiguration r s V} {S T : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hT : IsOpen T) (hTS : T ⊆ S) :
    (D.restrict T).IsSmooth :=
  ⟨isSmoothOn_mono h.frame_isSmoothOn hT hTS, h.potential_contDiffOn.mono hTS, h.spinor_contDiffOn.mono hTS⟩

theorem frameBoundedOn_mono {e : Frame} {S T : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hT : T ⊆ S) : FrameBoundedOn e T k K := fun x hx => h x (hT hx)

theorem tendstoSmoothLocally_mono [Fact TendstoSmoothLocallyProperties] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U T : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (hT : IsOpen T) (hTU : T ⊆ U) : TendstoSmoothLocally (l : Filter ι) T f g :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.2 T hTU hT

theorem uniformContDiffBound_ball [Fact TendstoSmoothLocallyProperties] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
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
  obtain ⟨C, hC⟩ := uniformContDiffBound_ball (locallyUniformContDiffBounded_of_tendstoSmoothLocally hcv) hsub k
  refine ⟨max C K0, (hC.and hev).mono fun n hn => ⟨hn.2.1, fun y hy =>
    ⟨(hn.2.2 y hy).trans (le_max_right _ _), fun j hj => (hn.1.2.2 j hj y hy).trans (le_max_left _ _)⟩⟩⟩

theorem jetDensityFamily_mono [Fact TendstoSmoothLocallyProperties] {C : ℕ → ℝ → ℝ} {e : ι → Frame} {j : ι → ℕ → RealFourSpace → ℝ}
    {U T : Set RealFourSpace} {e' : Frame} (h : JetDensityFamily C (l : Filter ι) e j U e') (hT : IsOpen T)
    (hTU : T ⊆ U) : JetDensityFamily C (l : Filter ι) e j T e' :=
  ⟨isSmoothOn_mono h.limitFrame_isSmoothOn hT hTU, tendstoSmoothLocally_mono h.frame_tendstoSmoothLocally hT hTU, fun x hx => h.locally_jetDensityInequalities_energy_bounded x (hTU hx)⟩

end LocalSolutionJetBounds
end MonopoleEquations
