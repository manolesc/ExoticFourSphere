import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtensionByZeroJetNormBound
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations

theorem extensionByZeroProperties [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] : ExtensionByZeroProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ a L hLc hL
  have hS4 := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.2.2
  have hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) := fun a b => (hS4 a b).2.1
  have hmap : ∀ a b, Set.MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a) :=
    fun a b => (hS4 a b).2.2.1
  have hinv : ∀ a b, ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x :=
    fun a b => (hS4 a b).2.2.2
  refine ⟨fun f hfs hf => ⟨SectionExtensionByZero.extendByZero_mem_smoothSections κ hκ hψ hLc hL hfs hf,
    fun x hx => SectionExtensionByZero.extendByZero_apply_self κ hκ a f hx⟩, fun K k => ?_,
    fun χ hχ u => SectionExtensionByZero.sum_extendByZero_sq_smul_eq κ χ hχ u⟩
  choose C hC0 hC using fun b => SectionExtensionByZero.integralJetNormSq_extendByZero_le (Fact.out : LocalJetEstimates) κ hκ hψ hmap hinv
    (a := a) (b := b) hLc hL (K.isCompact b) (K.subset_chartTarget b) k
  refine ⟨∑ b, C b, fun f hfs hf => ?_⟩
  unfold CompactShrinking.jetNormSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => hC b f hfs hf

instance instFactExtensionByZeroProperties [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] :
    Fact ExtensionByZeroProperties := ⟨extensionByZeroProperties⟩

end MonopoleEquations
