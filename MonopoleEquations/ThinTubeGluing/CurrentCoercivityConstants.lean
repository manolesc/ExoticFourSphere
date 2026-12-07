import MonopoleEquations.ThinTubeGluing.MatterCurrentSymmetry
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignFibreAlgebra
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

def CurrentCoercivityWithConstants (n : RepresentationSpace → RankTwoGaugeAlgebra) (θ₀ m K : ℝ) : Prop := ∀ (e : Frame) (U : Set RealFourSpace) (f lam : RealFourSpace → ℝ)
  (N' : RealFourSpace → MatterSpace → EquationSpace) (c₀ z v : RealFourSpace → FieldSpace), e.IsSmoothOn U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ lam U →
  ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N' p.1 p.2) (U ×ˢ univ) →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ w, N' x (bifundamentalDoubletFirstRep.groupAction g w) = equationSymmetryAction (1, 1, g) (N' x w)) →
  ContDiffOn ℝ ∞ c₀ U → ContDiffOn ℝ ∞ v U → LocalConfiguration.IsLocallyGaugeEquivalent ⟨U, e, potentialPart c₀, spinorPart c₀⟩ (seedPotential e f) (fun _ => firstRepBasePointAtOne) →
  (∀ x ∈ U, 1 ≤ lam x ∧ ‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖ ≤ θ₀ * lam x ∧ (∀ w, ‖fderiv ℝ (N' x) w‖ ≤ θ₀) ∧
    IsSlice (c₀ x).snd ((z x).snd - (c₀ x).snd) ∧ ‖z x - c₀ x‖ ≤ θ₀ ∧ IsSlice (c₀ x).snd (v x).snd) →
  SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U z →
  ((SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U (z + v) ∧ ∀ x ∈ U, ‖(z x).snd + (v x).snd - (c₀ x).snd‖ ≤ θ₀) ∨
    ∀ x ∈ U, periodicLinearizedEquations e (equationRhs n e f (fun _ => 1) lam + N') z v x = 0) →
  ContDiffOn ℝ ∞ (fun x => matterCurrent (c₀ x).snd (v x)) U ∧ ∀ x ∈ U,
    ‖matterCurrent (c₀ x).snd (v x)‖ ≤ K * ‖(v x).fst‖ * ‖(v x).snd‖ ∧
    m * ‖v x‖ ^ 2 ≤ -divergence e (0 : Connection ℝ) (fun y => matterCurrent (c₀ y).snd (v y)) x

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem matterCurrent_bounds_on_chart {n : RepresentationSpace → RankTwoGaugeAlgebra} {θ₀ m K : ℝ} (hP : CurrentCoercivityWithConstants n θ₀ m K) (S : ConformalStructureData B) (Ω O : Set X)
    (lam : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (c₀ z : Configuration 𝒜 2 2 RepresentationSpace) (v : 𝒜.LocalFamily FieldSpace)
    (hF : S.PairingHypotheses Ω O lam Xp θ₀) (hS : S.IsLocallySeedEquivalent O c₀) (hz : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) z)
    (hu : IsUnitaryGaugeOver c₀ z O θ₀) (hsm : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ‖z.toFields a x - c₀.toFields a x‖ ≤ θ₀)
    (hv : B.configCocycle.IsSmoothSectionOn O v)
    (hcase : (∃ c, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c ∧ IsUnitaryGaugeOver c₀ c O θ₀ ∧
        ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, v a x = c.toFields a x - z.toFields a x) ∨
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, IsSlice (c₀.matterField a x) (v a x).snd ∧
        periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (v a) x = 0)
    (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun y => matterCurrent (c₀.toFields a y).snd (v a y)) (𝒜.chartTargetOver O a) ∧ ∀ x ∈ 𝒜.chartTargetOver O a,
      ‖matterCurrent (c₀.toFields a x).snd (v a x)‖ ≤ K * ‖(v a x).fst‖ * ‖(v a x).snd‖ ∧
      m * ‖v a x‖ ^ 2 ≤ -divergence (S.metric.frame a) (0 : Connection ℝ) (fun y => matterCurrent (c₀.toFields a y).snd (v a y)) x := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hUo : IsOpen (𝒜.chartTargetOver O a) := hA.isOpen_chartImage O hF.isOpen_and_subset.1 a
  have hUa : 𝒜.chartTargetOver O a ⊆ 𝒜.chartTarget a := inter_subset_left
  have hN : ∀ x ∈ 𝒜.chartTargetOver O a, (S.pinnedPerturbation n 1 lam + Xp) a x =
      (equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun _ => 1) (𝒜.localize lam a) + Xp a) x := by
    intro x hx
    have hρ : 𝒜.localize S.cutoff a x = 1 := (hF.cutoff_eq_one_and_one_le _ hx.2).1
    funext w
    simp only [Pi.add_apply, ConformalStructureData.pinnedPerturbation]
    rw [perturbation_apply_of_cutoff_eq_one _ _ _ _ _ x (by simp [hρ])]
  have hsol : ∀ c : Configuration 𝒜 2 2 RepresentationSpace, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c →
      SolvesOn (S.metric.frame a) (equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun _ => 1) (𝒜.localize lam a) + Xp a)
        (𝒜.chartTargetOver O a) (c.toFields a) := by
    intro c hc
    refine ⟨(contDiffOn_toLp_prod (hc.1.isConnection.smooth a) (hc.1.isSmoothSection.1 a)).mono hUa, fun x hx => ?_⟩
    have h1 := hc.2 a x (hUa hx)
    simp only [Pi.zero_apply, sub_zero] at h1
    rw [← hN x hx]
    exact h1
  obtain ⟨v', hvv, hv'sm, hslc, hdis⟩ : ∃ v' : RealFourSpace → FieldSpace, (∀ x ∈ 𝒜.chartTargetOver O a, v' x = v a x) ∧
      ContDiffOn ℝ ∞ v' (𝒜.chartTargetOver O a) ∧ (∀ x ∈ 𝒜.chartTargetOver O a, IsSlice (c₀.toFields a x).snd (v' x).snd) ∧
      ((SolvesOn (S.metric.frame a) (equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun _ => 1) (𝒜.localize lam a) + Xp a)
          (𝒜.chartTargetOver O a) (z.toFields a + v') ∧
        ∀ x ∈ 𝒜.chartTargetOver O a, ‖(z.toFields a x).snd + (v' x).snd - (c₀.toFields a x).snd‖ ≤ θ₀) ∨
        ∀ x ∈ 𝒜.chartTargetOver O a, periodicLinearizedEquations (S.metric.frame a) (equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun _ => 1) (𝒜.localize lam a) + Xp a)
          (z.toFields a) v' x = 0) := by
    rcases hcase with ⟨c, hc, hcu, hcv⟩ | h2
    · refine ⟨c.toFields a - z.toFields a, fun x hx => (hcv a x hx).symm, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · exact ((contDiffOn_toLp_prod (hc.1.isConnection.smooth a) (hc.1.isSmoothSection.1 a)).sub
          (contDiffOn_toLp_prod (hz.1.isConnection.smooth a) (hz.1.isSmoothSection.1 a))).mono hUa
      · intro x hx ξ
        have h1 := (hcu a x hx).1 ξ
        have h2 := (hu a x hx).1 ξ
        have e1 : ((c.toFields a - z.toFields a) x).snd = (c.matterField a x - c₀.matterField a x) - (z.matterField a x - c₀.matterField a x) := by
          simp [Configuration.toFields]
        have e0 : (c₀.toFields a x).snd = c₀.matterField a x := rfl
        rw [e1, inner_sub_right, e0, h1, h2, sub_zero]
      · have e2 : z.toFields a + (c.toFields a - z.toFields a) = c.toFields a := by abel
        rw [e2]; exact hsol c hc
      · intro x hx
        have e3 : (z.toFields a x).snd + ((c.toFields a - z.toFields a) x).snd - (c₀.toFields a x).snd = c.matterField a x - c₀.matterField a x := by
          simp [Configuration.toFields]
        rw [e3]; exact (hcu a x hx).2
    · refine ⟨v a, fun _ _ => rfl, hv.1 a, fun x hx => (h2 a x hx).1, Or.inr fun x hx => ?_⟩
      have h3 := (h2 a x hx).2
      simp only [periodicLinearizedEquations] at h3 ⊢
      rw [← hN x hx]; exact h3
  have hsmN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => Xp a p.1 p.2) (𝒜.chartTargetOver O a ×ˢ univ) :=
    (hF.admissible_perturbation.isSmoothFibreMapFamily.contDiffOn a).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
      fun p hp => ⟨mem_univ _, hUa hp.1, mem_univ _⟩
  have heqv : ∀ x ∈ 𝒜.chartTargetOver O a, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ w,
      Xp a x (bifundamentalDoubletFirstRep.groupAction g w) = equationSymmetryAction (1, 1, g) (Xp a x w) := by
    intro x hx g hg w
    rw [hF.admissible_perturbation.apply_groupAction_eq 0 a x (hUa hx) g hg w, DeformationOrientationSign.gaugeToFibreAlgebra_actOnEquation_apply bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isValid, equationSymmetryAction_gauge_apply]
  obtain ⟨hJ, hb⟩ := hP (S.metric.frame a) (𝒜.chartTargetOver O a) (𝒜.localize S.conformalFactor a) (𝒜.localize lam a) (Xp a) (c₀.toFields a) (z.toFields a) v'
    ((S.metric.frame_isSmoothOn a).mono hUo hUa) ((hA.isSmooth_localize hF.admissible.contMDiff_conformalFactor a).mono hUa) ((hA.isSmooth_localize hF.contMDiff_and_mem_of_ne_one.1 a).mono hUa)
    hsmN heqv (contDiffOn_toLp_prod (hS.isConfigurationOver.contDiffOn_potential a) (hS.isConfigurationOver.contDiffOn_matterField a)) hv'sm (hS.locallyGaugeEquivalent_seed a)
    (fun x hx => ⟨(hF.cutoff_eq_one_and_one_le _ hx.2).2, (hF.error_le_mul_weight a x hx).1, (hF.error_le_mul_weight a x hx).2, (hu a x hx).1, hsm a x hx,
      hslc x hx⟩)
    (hsol z hz) hdis
  have hev : ∀ x ∈ 𝒜.chartTargetOver O a, (fun y => matterCurrent (c₀.toFields a y).snd (v' y)) =ᶠ[𝓝 x]
      (fun y => matterCurrent (c₀.toFields a y).snd (v a y)) := fun x hx =>
    Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => by simp only [hvv y hy]
  refine ⟨hJ.congr fun y hy => by simp only [hvv y hy], fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hb x hx
  rw [hvv x hx] at h1 h2
  rw [divergence_congr_of_eventuallyEq _ _ (hev x hx)] at h2
  exact ⟨h1, h2⟩

end
end LocalizedCurrentCoercivity
end MonopoleEquations
