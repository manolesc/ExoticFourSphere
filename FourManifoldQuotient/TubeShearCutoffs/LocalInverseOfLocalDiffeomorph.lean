import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section
namespace FourManifoldQuotient
namespace LocalInverseInOpenSet

lemma exists_localInverse_mem_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt φ p) {W : Set ComplexTwoSpace} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ g : ComplexTwoSpace → ComplexTwoSpace, ContinuousAt g (φ p) ∧ g (φ p) = p ∧ ∀ᶠ v in 𝓝 (φ p), g v ∈ W ∧ φ (g v) = v := by
  have hc : ContinuousAt hf.localInverse (φ p) := hf.localInverse_contMDiffAt.continuousAt
  have hgp : hf.localInverse (φ p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
  refine ⟨hf.localInverse, hc, hgp, ?_⟩
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.eventually_mem (hW.mem_nhds (by rw [hgp]; exact hp))] with v h1 h2
  exact ⟨h2, hf.localInverse_right_inv h1⟩

end LocalInverseInOpenSet
end FourManifoldQuotient
