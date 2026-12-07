import MonopoleEquations.BubblingCompactness.CoupledFieldSystem
import MonopoleEquations.BubblingCompactness.GaugeTransformedSectionConvergence
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.BubblingCompactness.JetNormSqLimitExistence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeLimitCovariantJets
open InducedConnectionSectionLimits SmoothLocalConvergenceGaugeFields LocalBoundsRestriction

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {ι : Type} {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} {ψ : ι → RealFourSpace → W}

theorem norm_iteratedCovariantDerivAlong_le (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (I : List (Fin 4)) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ≤ 1 + iteratedCovariantDerivNormSq e Γ I.length u x := by
  have h1 : ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
    unfold iteratedCovariantDerivNormSq
    have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 =>
      ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ I.get)
    simpa [List.ofFn_get] using h
  nlinarith [sq_nonneg (‖iteratedCovariantDerivAlong e Γ I u x‖ - 1)]

theorem exists_norm_iteratedCovariantDerivAlong_le_of_normSq_le {B : Set RealFourSpace}
    (hb : ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) B ∧
      ∀ y ∈ B, iteratedCovariantDerivNormSq (D n).frame (inducedConnection act (D n).potential) k (ψ n) y ≤ C) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) B ∧
      ∀ I : List (Fin 4), I.length ≤ k → ∀ y ∈ B, ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act (D n).potential) I (ψ n) y‖ ≤ C := by
  choose C hC using hb
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), |C j|, ?_⟩
  have hall : ∀ᶠ n in (l : Filter ι), ∀ j ∈ Finset.range (k + 1), ContDiffOn ℝ ∞ (ψ n) B ∧
      ∀ y ∈ B, iteratedCovariantDerivNormSq (D n).frame (inducedConnection act (D n).potential) j (ψ n) y ≤ C j :=
    (Filter.eventually_all_finset _).2 fun j _ => hC j
  filter_upwards [hall] with n hn
  refine ⟨(hn 0 (by simp)).1, fun I hI y hy => ?_⟩
  have hm : I.length ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have h1 := (hn _ hm).2 y hy
  have h2 : |C I.length| ≤ ∑ j ∈ Finset.range (k + 1), |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) hm
  have h3 := norm_iteratedCovariantDerivAlong_le (D n).frame (inducedConnection act (D n).potential) (ψ n) y I
  linarith [le_abs_self (C I.length)]

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact CovariantCoordinateBounds] [Fact CurvatureGaugeCovariant]

theorem tendstoSmoothLocally_iteratedCovariantDerivNormSq (hG : ConvergesAfterGauge P (l : Filter ι) D g D') {ψ' : RealFourSpace → W}
    (hc : TendstoSmoothLocally (l : Filter ι) D'.domain (gaugeTransformedSection act g ψ) ψ') (k : ℕ) :
    TendstoSmoothLocally (l : Filter ι) D'.domain
      (fun n => iteratedCovariantDerivNormSq (D n).frame (inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) k (gaugeTransformedSection act g ψ n))
      (iteratedCovariantDerivNormSq D'.frame (inducedConnection act D'.potential) k ψ') :=
  TendstoSmoothLocally.sum Finset.univ hc.isOpen fun I _ =>
    (tendstoSmoothLocally_iteratedCovariantDerivAlong (Γ := fun n => inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) (Γ' := inducedConnection act D'.potential) hG.tendsto_frame
      (tendstoSmoothLocally_inducedConnection (act := act) hG.tendsto_potential) (List.ofFn I) hc).norm_sq

theorem exists_uniformContDiffBound_iteratedCovariantDerivNormSq [Fact SmoothLocalCompactness] (h : IsSmoothUnitaryAction act) (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (hψ : LocallyUniformlyBoundedJets l D act ψ D'.domain) {x : RealFourSpace} (hx : x ∈ D'.domain) (k m : ℕ) :
    ∃ ρ > 0, UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) m
      (fun n => iteratedCovariantDerivNormSq (D n).frame (inducedConnection act (D n).potential) k (ψ n)) := by
  obtain ⟨ψ', hc⟩ := exists_tendstoSmoothLocally_gaugeTransformedSection h hG hψ
  obtain ⟨ρ₁, h₁, hu⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally (tendstoSmoothLocally_iteratedCovariantDerivNormSq hG hc k) x hx m
  obtain ⟨ρ₂, h₂, -, hev, hj⟩ := exists_closedBall_uniform_bounds hG hψ hx
  obtain ⟨C, hC⟩ := hj 0
  have hρ : 0 < min ρ₁ ρ₂ := lt_min h₁ h₂
  refine ⟨min ρ₁ ρ₂, hρ, ?_⟩
  refine ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace ℝ ℝ ℝ (l : Filter ι) (fun _ => ball x (min ρ₁ ρ₂))).1 m _ _
    (uniformContDiffBound_ball_mono_fin_four hu (min_le_left _ _)) ?_
  filter_upwards [hev, hC] with n h1 h2 y hy
  have hy' : y ∈ ball x ρ₂ := ball_subset_ball (min_le_right _ _) hy
  unfold iteratedCovariantDerivNormSq
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [norm_iteratedCovariantDerivAlong_gaugeTransformedSection h h1.1 h1.2 h2.1 (List.ofFn I) y hy']

end GaugeLimitCovariantJets

open GaugeLimitCovariantJets LocalBoundsRestriction InducedConnectionSectionLimits in
theorem associatedSectionJetsConverge [Fact StarConvexGaugeLimitExists] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] [Fact CurvatureGaugeCovariant]
    [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] : AssociatedSectionJetsConverge := by
  intro r s V _ _ _ P τ hP ι l D U e' W _ _ _ act ψ he' hok hse hjet hsm h1 hunit hψ
  have h : IsSmoothUnitaryAction act := ⟨hsm, h1, hunit⟩
  have hUo : IsOpen U := hse.isOpen
  have hbd : ∀ k, LocallyUniformContDiffBounded (l : Filter ι) U
      (fun n => iteratedCovariantDerivNormSq (D n).frame (inducedConnection act (D n).potential) k (ψ n)) := by
    intro k x hx m
    obtain ⟨ρ₀, h₀, hb⟩ := hψ x hx
    obtain ⟨ρ₁, h₁, hsub₁⟩ := Metric.isOpen_iff.1 hUo x hx
    have hρ : 0 < min ρ₀ ρ₁ := lt_min h₀ h₁
    have hsub : ball x (min ρ₀ ρ₁) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hsub₁
    have hs0 : ball x (min ρ₀ ρ₁) ⊆ ball x ρ₀ := ball_subset_ball (min_le_left _ _)
    have hs1 : TendstoSmoothLocally (l : Filter ι) (ball x (min ρ₀ ρ₁)) (fun n => (D n).frame) e' :=
      (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U (fun n => (D n).frame) e').1 l hse).2.2.2.2 _ hsub
        isOpen_ball
    obtain ⟨g, A', Φ', hG, -⟩ := (Fact.out : StarConvexGaugeLimitExists) r s V P τ hP ι l D (ball x (min ρ₀ ρ₁)) x e'
      (frame_isSmoothOn_ball he' hsub) ((convex_ball x _).starConvex (mem_ball_self hρ))
      (eventuallySmoothLocally_mono hok hsub) hs1 (eventuallyJetBoundedLocally_mono hjet hsub)
    have hJ : LocallyUniformlyBoundedJets l D act ψ (ball x (min ρ₀ ρ₁)) := by
      intro y hy
      obtain ⟨ε, hε, hyε⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
      refine ⟨ε, hε, exists_norm_iteratedCovariantDerivAlong_le_of_normSq_le fun j => ?_⟩
      obtain ⟨C, hC⟩ := hb j
      exact ⟨C, hC.mono fun n hn => ⟨hn.1.mono (hyε.trans hs0),
        fun z hz => hn.2 z (hs0 (hyε hz))⟩⟩
    exact exists_uniformContDiffBound_iteratedCovariantDerivNormSq (D' := ⟨ball x (min ρ₀ ρ₁), e', A', Φ'⟩) h hG hJ (mem_ball_self hρ) k m
  choose j' hj' using fun k =>
    (Fact.out : SmoothLocalCompactness) ι RealFourSpace ℝ l U (fun n => iteratedCovariantDerivNormSq (D n).frame (inducedConnection act (D n).potential) k (ψ n)) hUo (hbd k)
  exact ⟨j', hj'⟩

instance instFactAssociatedSectionJetsConverge
    [Fact StarConvexGaugeLimitExists] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] [Fact CurvatureGaugeCovariant] [Fact CovariantCoordinateBounds]
    [Fact UniformContDiffBoundClosure] : Fact AssociatedSectionJetsConverge := ⟨associatedSectionJetsConverge⟩

end MonopoleEquations
