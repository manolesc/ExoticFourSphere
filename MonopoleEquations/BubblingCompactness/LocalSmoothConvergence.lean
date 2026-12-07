import MonopoleEquations.BubblingCompactness.PartitionAveragedGaugeBasic
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingGaugeInterpolation
open PartitionAveragedGauge

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem eventually_norm_iteratedFDeriv_sub_le_of_tendstoSmoothLocally {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g)
    {x : RealFourSpace} {ρ : ℝ} (hxρ : closedBall x ρ ⊆ U) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧ ∀ j ≤ k, ∀ y ∈ ball x ρ,
      ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε := by
  classical
  have h' : ∀ z ∈ closedBall x ρ, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball z δ) ∧
      ∀ j ≤ k, ∀ y ∈ ball z δ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    fun z hz => h.tendsto_iteratedFDeriv z (hxρ hz) k
  choose! δ hδ hev using h'
  obtain ⟨t, htK, hcov⟩ := (isCompact_closedBall x ρ).elim_nhds_subcover (fun z => ball z (δ z))
    (fun z hz => ball_mem_nhds z (hδ z hz))
  have hall := (Filter.eventually_all_finset t).2 fun z hz => hev z (htK z hz) ε hε
  filter_upwards [hall] with n hn
  refine ⟨contDiffOn_of_locally_contDiffOn fun y hy => ?_, fun j hj y hy => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (ball_subset_closedBall hy))
    exact ⟨ball z (δ z), isOpen_ball, hyz, (hn z hz).1.mono inter_subset_right⟩
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (ball_subset_closedBall hy))
    exact (hn z hz).2 j hj y hyz

theorem tendstoSmoothLocally_of_ultrafilter {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → TendstoSmoothLocally (u : Filter ι) U f g) : TendstoSmoothLocally l U f g := by
  refine ⟨hU, hg, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨ρ / 2, by positivity, fun ε hε => ?_⟩
  have hsub : closedBall x (ρ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hρU
  exact Filter.mem_iff_ultrafilter.2 fun u hu => eventually_norm_iteratedFDeriv_sub_le_of_tendstoSmoothLocally (h u hu) hsub k hε

theorem tendstoSmoothLocally_mono_left {l l' : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g)
    (hl : l' ≤ l) : TendstoSmoothLocally l' U f g :=
  ⟨h.isOpen, h.contDiffOn, fun x hx k => by
    obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
    exact ⟨ρ, hρ, fun ε hε => hl (hc ε hε)⟩⟩
end

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_comp {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hmap : MapsTo ψ U U') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U' f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => f n (ψ y)) (fun y => g (ψ y)) := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun x hx => SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h (ψ x) (hmap hx))
  obtain ⟨ρ1, hρ1, hub⟩ := SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h (ψ x) (hmap hx) (k + 1)
  have hc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨δ1, hδ1, hδψ⟩ := Metric.continuousAt_iff.1 hc ρ1 hρ1
  obtain ⟨δ2, hδ2, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hδpos : 0 < min δ1 (δ2 / 2) := lt_min hδ1 (by positivity)
  have hK : closedBall x (min δ1 (δ2 / 2)) ⊆ U :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hδU
  have hψ' : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU (by simp)
  have hd : UniformContDiffBound (l : Filter ι) (fun _ => ball x (min δ1 (δ2 / 2))) k (fun _ => fderiv ℝ ψ) :=
    ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (l : Filter ι) (fun _ => ball x (min δ1 (δ2 / 2))) k
      (fun _ => ψ)).2.2 U _ (fderiv ℝ ψ) hU (isCompact_closedBall _ _) hK hψ'
      (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
  have h1 := ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace W (l : Filter ι) (fun _ => ball x (min δ1 (δ2 / 2))) k
    (fun _ => ψ)).1 (fun _ => ball (ψ x) ρ1) f hd (Eventually.of_forall fun _ =>
      ⟨hψ.mono (ball_subset_closedBall.trans hK), fun y hy => ?_⟩) hub
  · exact ⟨_, hδpos, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) _).2.1 (k + 1) k _ _ h1
      (by omega) (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩
  · exact mem_ball.2 (hδψ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)))

variable {r s : ℕ}

theorem tendstoSmoothLocally_gaugeTransform {U : Set RealFourSpace} {h : ι → RealFourSpace → GaugeAmbientAlgebra r s} {h' : RealFourSpace → GaugeAmbientAlgebra r s} {A : ι → GaugePotential r s}
    {A' : GaugePotential r s} (hh : TendstoSmoothLocally (l : Filter ι) U h h') (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => gaugeTransform Frame.flat (h n) (A n)) (gaugeTransform Frame.flat h' A') := by
  have hU := hh.isOpen
  refine TendstoSmoothLocally.piLp hU fun i => ?_
  have hAi : TendstoSmoothLocally (l : Filter ι) U (fun n x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (A n x i)) (fun x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i)) :=
    hA.continuousLinearMap (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i)
  have hs := hh.continuousLinearMap (starCLM r s)
  have had := (hh.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hAi).bilinear
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hs
  have hd := ((SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_fderiv hh).continuousLinearMap (ContinuousLinearMap.apply ℝ (GaugeAmbientAlgebra r s)
    (EuclideanSpace.single i (1 : ℝ)))).bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hs
  exact ((had.continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra).sub (hd.continuousLinearMap InfinitesimalGaugeAlgebra.ofGaugeAlgebra)).congr_of_forall_eq (fun n x => rfl) (fun x => rfl)
end

theorem gaugeTransform_one {r s : ℕ} (A : GaugePotential r s) : gaugeTransform Frame.flat (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i
  simp [gaugeTransform, Frame.directionalDeriv, GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]

end ClutchingGaugeInterpolation
end MonopoleEquations
