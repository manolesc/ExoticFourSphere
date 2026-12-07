import MonopoleEquations.ThinTubeGluing.SolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem compactness_of_admissibleDomainProperties [Fact AdmissibleDomainProperties] : PositiveClassCompactness := by
  intro δ₀ n hT
  obtain ⟨δ₃, hδ₃, Kc, hKc, hD⟩ := (Fact.out : AdmissibleDomainProperties) δ₀ n hT
  refine ⟨δ₃, hδ₃, Kc, hKc, ?_⟩
  intro δ₂ hδ₂ hδ₂₃ δ hδ X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T lam K RN θ₀ θ hE
  obtain ⟨-, hNear, -, hOp, hLim⟩ := hD X 𝒜 B S Ω L ρ T hE.isAdapted
  have hok := hE.isAdapted.admissible
  have hG : {p | 0 ≤ S.depth p} ⊆ Ω := fun p hp => by
    have h1 : S.cutoff p = 1 := hok.cutoff_eq_one_of_neg_one_le_depth p (by have : (0 : ℝ) ≤ S.depth p := hp; linarith)
    exact hok.tsupport_cutoff_subset (subset_tsupport _ (by simp [Function.mem_support, h1]))
  have hclosed : IsClosed {p | 0 ≤ S.depth p} := isClosed_le continuous_const hok.contMDiff_depth.continuous
  have hρ : 2 < ρ := by
    have h1 : 0 < 1 / θ := one_div_pos.mpr hE.theta_pos_mesh_le_and_radius_bounds.1
    have h2 := hE.theta_pos_mesh_le_and_radius_bounds.2.2.1
    linarith
  have hdom : S.metric.IsAdmissibleDomain (S.nearSeedDomain δ) := hNear _ δ hclosed hG
  obtain ⟨hOpD, hMinus, hconj⟩ := hOp δ₂ hδ₂ hδ₂₃ δ hδ hρ (fun p => (hE.depth_nonneg_of_near_end_and_radius_gt p).1) hG
  refine ⟨⟨hdom, hOpD⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨h1, h2, h3⟩ := hconj c hc
    refine ⟨h1, fun hco hcc => h2.1 hco.2 (h3.1 hcc.2), fun hn => ⟨hc, h2.2 fun hm => hn ⟨h1, h3.2 hm⟩⟩⟩
  · intro Xp hPt hX
    have hc := hE.isCompactModuliFamily_of_admissible Xp hPt hX
    refine ⟨fun z hz hs hsol => hc.isIrreducible_of_isPerturbedSolution z ⟨trivial, hz.2.1⟩ hs hsol, fun z hz => ?_⟩
    obtain ⟨φ, g, z₀, hφ, hg, hz₀, hs₀, hsol₀, ht, hconv⟩ :=
      hc.exists_subseq_gauge_tendsto z fun k => ⟨⟨trivial, (hz k).1.2.1⟩, (hz k).2⟩
    refine ⟨φ, g, z₀, hφ, hg, ⟨trivial, hz₀.2, ?_⟩, hs₀, hsol₀, ht, hconv⟩
    by_contra hn
    have hm : T.HasClassOnCircle (-1) (ρ - 1) δ₂ z₀.2 := not_not.mp (mt (hconj z₀.2 hz₀.2).2.1.2 hn)
    have hev := (hLim (fun k => (z (φ k)).2) g z₀.2 (fun k => ⟨(hz (φ k)).1.2.1.1, hg k⟩) hz₀.2.1 hconv).1 _
      hMinus ⟨hz₀.2, hm⟩
    obtain ⟨k, hk⟩ := hev.exists
    exact (hconj _ hk.1).2.1.1 (hz (φ k)).1.2.2 hk.2

instance instFactIsCompactOperator [Fact AdmissibleDomainProperties] : Fact PositiveClassCompactness := ⟨compactness_of_admissibleDomainProperties⟩

end MonopoleEquations
