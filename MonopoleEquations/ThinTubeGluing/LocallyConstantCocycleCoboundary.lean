import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CocycleCovering

variable {X Γ ι : Type} [TopologicalSpace X] [Group Γ]

theorem cocycle_self_eq_one (U : ι → Set X) (γ : ι → ι → X → Γ)
    (hcoc : ∀ i j k, ∀ p ∈ U i ∩ U j ∩ U k, γ i j p * γ j k p = γ i k p) (i : ι) (x : X)
    (hx : x ∈ U i) : γ i i x = 1 :=
  mul_left_cancel (a := γ i i x) (by rw [mul_one]; exact hcoc i i i x ⟨⟨hx, hx⟩, hx⟩)

def coveringFiberBundleOfCocycle [TopologicalSpace Γ] [DiscreteTopology Γ] (U : ι → Set X) (γ : ι → ι → X → Γ)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ p, ∃ i, p ∈ U i)
    (hloc : ∀ i j, ∀ p ∈ U i ∩ U j, ∀ᶠ q in 𝓝 p, γ i j q = γ i j p)
    (hcoc : ∀ i j k, ∀ p ∈ U i ∩ U j ∩ U k, γ i j p * γ j k p = γ i k p) :
    FiberBundleCore ι X Γ where
  baseSet := U
  isOpen_baseSet := hU
  indexAt x := Classical.choose (hcov x)
  mem_baseSet_at x := Classical.choose_spec (hcov x)
  coordChange i j x v := γ j i x * v
  coordChange_self i x hx v := by
    show γ i i x * v = v
    rw [cocycle_self_eq_one U γ hcoc i x hx, one_mul]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ hx
    apply ContinuousAt.continuousWithinAt
    have h : ∀ᶠ q : X × Γ in 𝓝 (x, v), γ j i x * q.2 = γ j i q.1 * q.2 :=
      ((continuous_fst.tendsto (x, v)).eventually (hloc j i x ⟨hx.1.2, hx.1.1⟩)).mono
        fun q hq => by rw [hq]
    exact ContinuousAt.congr
      ((continuous_of_discreteTopology (f := fun w : Γ => γ j i x * w)).comp
        continuous_snd).continuousAt h
  coordChange_comp i j k x hx v := by
    show γ k j x * (γ j i x * v) = γ k i x * v
    rw [← mul_assoc, hcoc k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩]

end CocycleCovering

open CocycleCovering in
theorem locallyConstantCocycleIsCoboundary_holds : LocallyConstantCocycleIsCoboundary := by
  intro X Γ ι _ _ _ _ U γ hU hcov hloc hcoc
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  let Z := coveringFiberBundleOfCocycle U γ hU hcov hloc hcoc
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) := FiberBundle.isCoveringMap
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x0
    (⟨x0, (1 : Γ)⟩ : Z.TotalSpace) rfl
  have hq : ∀ p, (F p).1 = p := fun p => congrFun hF p
  refine ⟨fun i p => ((Z.localTriv i) (F p)).2, ?_, ?_⟩
  · intro i p hp
    have hsrc : F p ∈ (Z.localTriv i).source := by
      show (F p).1 ∈ U i
      rw [hq]; exact hp
    have hc : ContinuousAt (fun q => ((Z.localTriv i) (F q)).2) p :=
      continuous_snd.continuousAt.comp
        (((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hsrc).comp F.continuous.continuousAt)
    exact hc.preimage_mem_nhds ((isOpen_discrete {((Z.localTriv i) (F p)).2}).mem_nhds rfl)
  · intro i j p hp
    have aux : ∀ (q : X) (w : Γ), q = p →
        γ i j p * Z.coordChange (Z.indexAt q) j q w = Z.coordChange (Z.indexAt q) i q w := by
      rintro q w rfl
      show γ i j q * (γ j (Z.indexAt q) q * w) = γ i (Z.indexAt q) q * w
      rw [← mul_assoc, hcoc i j (Z.indexAt q) q ⟨hp, Z.mem_baseSet_at q⟩]
    exact aux (F p).1 (F p).2 (hq p)

instance instFactLocallyConstantCocycleIsCoboundary : Fact LocallyConstantCocycleIsCoboundary := ⟨locallyConstantCocycleIsCoboundary_holds⟩

end MonopoleEquations
