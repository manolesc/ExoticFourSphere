import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Manifold ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ParametrizationLocalInverse

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}

theorem exists_contMDiffOn_rightInverse_parametrization [IsManifold (𝓡 4) ∞ X] (F : LocalFrameSystem X ι) (i : ι) {u : RealFourSpace} (hu : u ∈ F.domain i) :
    ∃ (S : Set X) (r : X → RealFourSpace), IsOpen S ∧ F.parametrization i u ∈ S ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ r S ∧
      ∀ q ∈ S, r q ∈ F.domain i ∧ F.parametrization i (r q) = q := by
  obtain ⟨Φ, hs, he⟩ := F.isLocalDiffeomorphAt i u hu
  have hcont : ContinuousOn Φ.invFun Φ.target := Φ.contMDiffOn_invFun.continuousOn
  refine ⟨Φ.target ∩ Φ.invFun ⁻¹' F.domain i, Φ.invFun,
    hcont.isOpen_inter_preimage Φ.open_target (F.isOpen_domain i), ?_,
    Φ.contMDiffOn_invFun.mono inter_subset_left, ?_⟩
  · have h1 : F.parametrization i u = Φ.toPartialEquiv u := he hs
    refine ⟨h1 ▸ Φ.toPartialEquiv.map_source hs, ?_⟩
    show Φ.toPartialEquiv.symm (F.parametrization i u) ∈ F.domain i
    rw [h1, Φ.toPartialEquiv.left_inv hs]
    exact hu
  · rintro q ⟨hq, hqU⟩
    refine ⟨hqU, ?_⟩
    have h2 : Φ.toPartialEquiv.symm q ∈ Φ.source := Φ.toPartialEquiv.map_target hq
    exact (he h2).trans (Φ.toPartialEquiv.right_inv hq)

end ParametrizationLocalInverse

open ParametrizationLocalInverse in
theorem exists_gluedFunction : ExistsGluedFunction := by
  intro X _ _ _ ι F g hg
  choose a b hb hab using F.exists_mem_domain_eq
  have key : ∀ s i, ∀ u ∈ F.domain i, g s (a (F.parametrization i u)) (b (F.parametrization i u)) = g s i u := fun s i u hu =>
    hg s _ _ _ (hb _) _ hu (hab _)
  refine ⟨fun s p => g s (a p) (b p), key, ?_, ?_⟩
  · intro s hsm p
    obtain ⟨S, r, hS, hp, hr, hq⟩ := exists_contMDiffOn_rightInverse_parametrization F (a p) (hb p)
    rw [hab p] at hp
    have hpe : (fun p => g s (a p) (b p)) =ᶠ[𝓝 p] g s (a p) ∘ r := by
      filter_upwards [hS.mem_nhds hp] with q hqS
      have := key s (a p) (r q) (hq q hqS).1
      rw [(hq q hqS).2] at this
      exact this
    have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g s (a p)) (r p) :=
      (((hsm (a p)).contDiffAt ((F.isOpen_domain _).mem_nhds (hq p hp).1))).contMDiffAt
    exact (h1.comp p (hr.contMDiffAt (hS.mem_nhds hp))).congr_of_eventuallyEq hpe
  · intro hsm ⟨s, p⟩
    obtain ⟨S, r, hS, hp, hr, hq⟩ := exists_contMDiffOn_rightInverse_parametrization F (a p) (hb p)
    rw [hab p] at hp
    have hN : Prod.snd ⁻¹' S ∈ 𝓝 ((s, p) : ℝ × X) :=
      (hS.preimage continuous_snd).mem_nhds hp
    have hpe : (fun z : ℝ × X => g z.1 (a z.2) (b z.2)) =ᶠ[𝓝 (s, p)]
        (fun w : ℝ × RealFourSpace => g w.1 (a p) w.2) ∘ fun z : ℝ × X => (z.1, r z.2) := by
      filter_upwards [hN] with z hz
      have := key z.1 (a p) (r z.2) (hq z.2 hz).1
      rw [(hq z.2 hz).2] at this
      exact this
    have hU : (univ : Set ℝ) ×ˢ F.domain (a p) ∈ 𝓝 ((s, r p) : ℝ × RealFourSpace) :=
      (isOpen_univ.prod (F.isOpen_domain _)).mem_nhds ⟨mem_univ _, (hq p hp).1⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × RealFourSpace) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × RealFourSpace => g w.1 (a p) w.2) (s, r p) :=
      ((hsm (a p)).contDiffAt hU).contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × RealFourSpace) ∞
        (fun z : ℝ × X => (z.1, r z.2)) (s, p) :=
      ContMDiffAt.prodMk_space contMDiffAt_fst
        ((hr.contMDiffAt (hS.mem_nhds hp)).comp (s, p) contMDiffAt_snd)
    exact (ContMDiffAt.comp (s, p) h1 h2).congr_of_eventuallyEq hpe

instance instFactFunctionGluing : Fact ExistsGluedFunction := ⟨exists_gluedFunction⟩

end MonopoleEquations
