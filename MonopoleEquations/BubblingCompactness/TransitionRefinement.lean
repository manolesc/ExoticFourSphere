import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitBundleConstruction

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {l : Ultrafilter ι}

theorem tendstoSmoothLocally_mono {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (hU' : IsOpen U') (hs : U' ⊆ U) :
    TendstoSmoothLocally (l : Filter ι) U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.tendsto_iteratedFDeriv x (hs hx)⟩

theorem tendstoSmoothLocally_const {U : Set RealFourSpace} {g : RealFourSpace → W} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => g) g := by
  refine ⟨hU, hg, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ρ, hρ, fun ε hε => Eventually.of_forall fun _ =>
    ⟨hg.mono hb, fun j _ y _ => by rw [sub_self, norm_zero]; exact hε.le⟩⟩

theorem tendstoSmoothLocally_congr_locally {U : Set RealFourSpace} {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (he : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (f' n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U f' g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ₁, h₁, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ₂, h₂, hq⟩ := he x hx
  refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun ε hε => ((hc ε hε).and hq).mono fun n hn => ?_⟩
  have hs1 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨(hn.1.1.mono hs1).congr fun y hy => hn.2 (hs2 hy), fun j hj y hy => ?_⟩
  have hev : f' n =ᶠ[𝓝 y] f n :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => hn.2 (hs2 hz)
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hn.1.2 j hj y (hs1 hy)

theorem tendstoSmoothLocally_comp [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {F : ι → RealFourSpace → W} {F' : RealFourSpace → W} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hm : MapsTo ψ U U') (h : TendstoSmoothLocally (l : Filter ι) U' F F') :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => F n (ψ y)) (fun y => F' (ψ y)) := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun y hy => SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h (ψ y) (hm hy))
  obtain ⟨ρ', hρ', hub⟩ := SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h (ψ x) (hm hx) (k + 1)
  have hc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hc ρ' hρ'
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  have hρ : 0 < min δ (ε / 2) := lt_min hδ (by linarith)
  have hK : closedBall x (min δ (ε / 2)) ⊆ U :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hεU
  have hB : ball x (min δ (ε / 2)) ⊆ U := ball_subset_closedBall.trans hK
  have hd : UniformContDiffBound (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k (fun _ => fderiv ℝ ψ) :=
    ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k
      (fun _ => ψ)).2.2 U (closedBall x (min δ (ε / 2))) (fderiv ℝ ψ) hU (isCompact_closedBall _ _) hK
      (hψ.fderiv_of_isOpen hU (by simp))
      (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
  have h1 := ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace W (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k
      (fun _ => ψ)).1 (fun _ => ball (ψ x) ρ') F hd
      (Eventually.of_forall fun _ => ⟨hψ.mono hB, fun y hy =>
        mem_ball.2 (hδψ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)))⟩) hub
  exact ⟨_, hρ, UniformContDiffBound.mono h1 (Nat.le_succ k) (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩

theorem tendstoSmoothLocally_pullback [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {L : RealFourSpace → (W →L[ℝ] W')} {F : ι → RealFourSpace → W} {F' : RealFourSpace → W} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hm : MapsTo ψ U U') (hL : ContDiffOn ℝ ∞ L U)
    (h : TendstoSmoothLocally (l : Filter ι) U' F F') :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => L y (F n (ψ y))) (fun y => L y (F' (ψ y))) :=
  ((tendstoSmoothLocally_const hU hL).bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W'))
    (tendstoSmoothLocally_comp hU hψ hm h)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
end

section
variable {r s : ℕ}

theorem mem_unitary_spinGaugeMonoid_iff {k : SpinGaugeMonoid r s} : k ∈ unitary (SpinGaugeMonoid r s) ↔
    k.1 ∈ unitary ℍ ∧ k.2.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  simp only [Unitary.mem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star,
    Prod.snd_star, Prod.fst_one, Prod.snd_one]
  tauto

theorem commute_of_isIneffectiveCentral {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) (g : GaugeAmbientAlgebra r s) : z.2.2 * g = g * z.2.2 := by
  have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz.2.1 (1, 1, g))
  simpa using this

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem adjointAction_one (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) ξ = ξ := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ofGaugeAlgebra_toGaugeAlgebra]

theorem transitionPotential_one (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (h1 : leftRightMulCLM (1 : ℍ) 1 = 1) :
    transitionPotential e id (fun _ => (1 : SpinGaugeMonoid r s)) A x = A x := by
  have hg : SpinGaugeMonoid.gaugePart (fun _ : RealFourSpace => (1 : SpinGaugeMonoid r s)) = fun _ => (1 : GaugeAmbientAlgebra r s) := funext fun _ => rfl
  have hO : SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => (1 : SpinGaugeMonoid r s)) x = 1 := by simp [SpinGaugeMonoid.frameChange, h1]
  have hp : pullbackPotential A id (SpinGaugeMonoid.frameChange fun _ => (1 : SpinGaugeMonoid r s)) x = A x := by
    ext i α
    simp [pullbackPotential, hO, pullbackTensorMap, piLpCLM, PiLp.single_apply]
  ext i α
  simp only [transitionPotential, gaugeTransform, hg, hp, Frame.directionalDeriv, adjointAction_one]
  rw [fderiv_const_apply]; simp
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 𝒜' : FiniteAtlas X}
  {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}

theorem refines_chart_symm_apply (h : 𝒜'.Refines 𝒜 τ) (j : Fin 𝒜'.numCharts) (x : RealFourSpace) :
    (𝒜'.chart j).symm x = (𝒜.chart (τ j)).symm x := congrFun (h j).2.2 x

theorem refines_chartTarget_subset (h : 𝒜'.Refines 𝒜 τ) (j : Fin 𝒜'.numCharts) : 𝒜'.chartTarget j ⊆ 𝒜.chartTarget (τ j) := by
  intro x hx
  have h1 := (𝒜'.chart j).map_target hx
  have h2 := (𝒜'.chart j).right_inv hx
  have h3 : (𝒜'.chart j) ((𝒜'.chart j).symm x) = 𝒜.chart (τ j) ((𝒜'.chart j).symm x) := by rw [(h j).2.1]
  rw [← h2, h3]; exact (𝒜.chart (τ j)).map_source ((h j).1 h1)

theorem refines_transition_eq (h : 𝒜'.Refines 𝒜 τ) (j m : Fin 𝒜'.numCharts) : 𝒜'.transition j m = 𝒜.transition (τ j) (τ m) := by
  unfold FiniteAtlas.transition; rw [(h m).2.1, (h j).2.2]

theorem refines_overlap_subset (h : 𝒜'.Refines 𝒜 τ) (j m : Fin 𝒜'.numCharts) : 𝒜'.overlap j m ⊆ 𝒜.overlap (τ j) (τ m) := by
  intro x hx
  refine ⟨refines_chartTarget_subset h j hx.1, ?_⟩
  have := hx.2
  simp only [mem_preimage] at this ⊢
  rw [← refines_chart_symm_apply h j x]; exact (h m).1 this
end

end LimitBundleConstruction
end MonopoleEquations
