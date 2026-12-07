import FourManifoldQuotient.EtaleQuotientGluing.GluingPieces

open scoped Manifold ContDiff Topology
open Set

noncomputable section
namespace FourManifoldQuotient
namespace QuotientInvolution

theorem exists_contMDiff_quotient_map_of_swap {ι : Type} {U : ι → Set ComplexTwoSpace} {R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] {e : ι → ComplexTwoSpace → Y} (hP : IsQuotientPresentation U R e)
    (hU : ∀ i, IsOpen (U i)) (sw : ι → ι) (hUs : ∀ i, U (sw i) = U i)
    (hR : ∀ i j u v, R (i, u) (j, v) → R (sw i, u) (sw j, v)) :
    ∃ τ : Y → Y, ContMDiff (𝓡 4) (𝓡 4) ∞ τ ∧ ∀ i, ∀ u ∈ U i, τ (e i u) = e (sw i) u := by
  classical
  choose fi fu hfu hfe using hP.exists_eq
  refine ⟨fun y => e (sw (fi y)) (fu y), ?_, ?_⟩
  swap
  · have key : ∀ i, ∀ u ∈ U i, e (sw (fi (e i u))) (fu (e i u)) = e (sw i) u := by
      intro i u hu
      have h1 := hfu (e i u)
      have hR' : R (fi (e i u), fu (e i u)) (i, u) :=
        (hP.eq_iff_rel _ _ _ h1 _ hu).1 (hfe _)
      exact (hP.eq_iff_rel _ _ _ (by rw [hUs]; exact h1) _ (by rw [hUs]; exact hu)).2 (hR _ _ _ _ hR')
    exact key
  · intro y
    obtain ⟨i, u, hu, rfl⟩ := hP.exists_eq y
    have hf := hP.isLocalDiffeomorphAt i u hu
    set g := hf.localInverse
    have hgs : g.source ∈ 𝓝 (e i u) := g.open_source.mem_nhds hf.localInverse_mem_source
    have hgu : g (e i u) = u := hf.localInverse_left_inv hf.localInverse_mem_target
    have hgc : ContinuousAt g (e i u) :=
      (hf.localInverse_contMDiffOn.continuousOn).continuousAt hgs
    have hpre : g ⁻¹' (U i) ∈ 𝓝 (e i u) :=
      hgc.preimage_mem_nhds (by rw [hgu]; exact (hU i).mem_nhds hu)
    have hsm : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (e (sw i) ∘ g) (e i u) := by
      have h2 : ContMDiffAt modelComplexTwoSpace (𝓡 4) ∞ (e (sw i)) (g (e i u)) := by
        rw [hgu]; exact (hP.isLocalDiffeomorphAt (sw i) u (by rw [hUs]; exact hu)).contMDiffAt
      exact h2.comp _ hf.localInverse_contMDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hgs, hpre] with y' hy1 hy2
    have hr : e i (g y') = y' := hf.localInverse_right_inv hy1
    have h1 := hfu y'
    have hR' : R (fi y', fu y') (i, g y') := (hP.eq_iff_rel _ _ _ h1 _ hy2).1 (by rw [hfe, hr])
    exact (hP.eq_iff_rel _ _ _ (by rw [hUs]; exact h1) _ (by rw [hUs]; exact hy2)).2 (hR _ _ _ _ hR')

end QuotientInvolution
end FourManifoldQuotient
