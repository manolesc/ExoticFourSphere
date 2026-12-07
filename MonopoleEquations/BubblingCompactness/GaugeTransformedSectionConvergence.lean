import MonopoleEquations.BubblingCompactness.GaugeTransformedSectionBounds
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits
open SmoothLocalConvergenceGaugeFields

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {ι : Type} {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} {ψ : ι → RealFourSpace → W}

def infinitesimalActionComponent (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (i : Fin 4) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (W →L[ℝ] W) :=
  (fderiv ℝ act 1).comp (InfinitesimalGaugeAlgebra.toGaugeAlgebra.comp (piLpProj (InfinitesimalGaugeAlgebra r s) i))

def infinitesimalAction (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (W →L[ℝ] W)) :=
  ContinuousLinearMap.pi fun i => infinitesimalActionComponent act i

theorem uniformContDiffBound_inducedConnection [Fact UniformContDiffBoundClosure] {l : Filter ι} {U : ι → Set RealFourSpace} {k : ℕ} {A : ι → GaugePotential r s}
    (h : UniformContDiffBound l U k A) : UniformContDiffBound l U k (fun n => inducedConnection act (A n)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (Fin 4 → (W →L[ℝ] W)) (Fin 4 → (W →L[ℝ] W)) l U).2.2.2.1
    k (infinitesimalAction act) A h

theorem tendstoSmoothLocally_inducedConnection [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {U : Set RealFourSpace} {A : ι → GaugePotential r s}
    {A' : GaugePotential r s} (hA : TendstoSmoothLocally (l : Filter ι) U A A') (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => inducedConnection act (A n) x i) (fun x => inducedConnection act A' x i) :=
  (hA.continuousLinearMap (infinitesimalActionComponent act i)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact CovariantCoordinateBounds] [Fact CurvatureGaugeCovariant]

theorem locallyUniformContDiffBounded_gaugeTransformedSection (h : IsSmoothUnitaryAction act) (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (hψ : LocallyUniformlyBoundedJets l D act ψ D'.domain) : LocallyUniformContDiffBounded (l : Filter ι) D'.domain (gaugeTransformedSection act g ψ) := by
  intro x hx k
  obtain ⟨ρ, hρ, hK, hev, hj⟩ := exists_closedBall_uniform_bounds hG hψ hx
  refine ⟨ρ, hρ, ?_⟩
  have hF : UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) (fun n => (D n).frame) :=
    uniformlyBoundedFrames_of_tendstoSmoothLocally hG.tendsto_frame hG.frame_isSmoothOn (isCompact_closedBall x ρ) hK isOpen_ball ball_subset_closedBall
      (hev.mono fun n hn => hn.1.frame_isSmoothOn)
  have hΓ : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k
      (fun n => inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) :=
    uniformContDiffBound_inducedConnection (uniformContDiffBound_of_locallyUniformContDiffBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally hG.tendsto_potential) (isCompact_closedBall x ρ) hK isOpen_ball
      ball_subset_closedBall k)
  obtain ⟨C, hC⟩ := hj (k + 1)
  have hev2 : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (gaugeTransformedSection act g ψ n) (ball x ρ) ∧
      ∀ I : List (Fin 4), I.length ≤ k + 1 → ∀ y ∈ ball x ρ,
        ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) I (gaugeTransformedSection act g ψ n) y‖ ≤ C := by
    filter_upwards [hev, hC] with n h1 h2
    refine ⟨(h.contDiff.comp_contDiffOn h1.2.contDiffOn).clm_apply h2.1, fun I hI y hy => ?_⟩
    rw [norm_iteratedCovariantDerivAlong_gaugeTransformedSection h h1.1 h1.2 h2.1 I y hy]
    exact h2.2 I hI y hy
  have := ((Fact.out : CovariantCoordinateBounds) ι W (l : Filter ι) (fun _ => ball x ρ) (fun n => (D n).frame) hF).2.1
    k (fun n => inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) (gaugeTransformedSection act g ψ) hΓ ⟨C, hev2⟩
  exact uniformContDiffBound_mono this isOpen_ball subset_rfl (Nat.le_succ k)

theorem exists_tendstoSmoothLocally_gaugeTransformedSection [Fact SmoothLocalCompactness] (h : IsSmoothUnitaryAction act) (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (hψ : LocallyUniformlyBoundedJets l D act ψ D'.domain) : ∃ ψ', TendstoSmoothLocally (l : Filter ι) D'.domain (gaugeTransformedSection act g ψ) ψ' :=
  (Fact.out : SmoothLocalCompactness) ι RealFourSpace W l D'.domain (gaugeTransformedSection act g ψ) hG.frame_isSmoothOn.isOpen (locallyUniformContDiffBounded_gaugeTransformedSection h hG hψ)

theorem tendsto_norm_iteratedCovariantDerivAlong (h : IsSmoothUnitaryAction act) (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (hψ : LocallyUniformlyBoundedJets l D act ψ D'.domain) {ψ' : RealFourSpace → W} (hc : TendstoSmoothLocally (l : Filter ι) D'.domain (gaugeTransformedSection act g ψ) ψ')
    {x : RealFourSpace} (hx : x ∈ D'.domain) (I : List (Fin 4)) :
    Tendsto (fun n => ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act (D n).potential) I (ψ n) x‖) (l : Filter ι)
      (𝓝 ‖iteratedCovariantDerivAlong D'.frame (inducedConnection act D'.potential) I ψ' x‖) := by
  have hs := tendstoSmoothLocally_iteratedCovariantDerivAlong (Γ := fun n => inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) (Γ' := inducedConnection act D'.potential) hG.tendsto_frame
    (tendstoSmoothLocally_inducedConnection (act := act) hG.tendsto_potential) I hc
  have ht := (continuous_norm.tendsto _).comp (tendsto_of_tendstoSmoothLocally hs x hx)
  obtain ⟨ρ, hρ, _, hev, hj⟩ := exists_closedBall_uniform_bounds hG hψ hx
  obtain ⟨C, hC⟩ := hj 0
  refine ht.congr' ?_
  filter_upwards [hev, hC] with n h1 h2
  exact norm_iteratedCovariantDerivAlong_gaugeTransformedSection h h1.1 h1.2 h2.1 I x (mem_ball_self hρ)

end InducedConnectionSectionLimits
end MonopoleEquations
