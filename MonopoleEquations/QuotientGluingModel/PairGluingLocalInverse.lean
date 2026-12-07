import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace PairGluingFold

lemma isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f u) (hg : IsSmoothLocalDiffeomorphAt g (f u)) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) u :=
  (hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).comp (hg := hg)

lemma exists_local_inverse {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f p) : ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt ψ (f p) ∧
    ψ (f p) = p ∧ ContinuousAt ψ (f p) ∧ ∀ᶠ v in 𝓝 (f p), f (ψ v) = v := by
  have hf' : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f p := hf
  refine ⟨hf'.localInverse, hf'.localInverse_isLocalDiffeomorphAt,
    hf'.localInverse_left_inv hf'.localInverse_mem_target,
    hf'.localInverse_contMDiffAt.continuousAt, ?_⟩
  filter_upwards [hf'.localInverse_eventuallyEq_right] with v hv using hv

def IsFirstFoldFace (D : TubeFace) : Prop := D = .horizontal ∨ D = .horizontalNegDeck ∨ D = .verticalInvDeck ∨ D = .vertical

def MemStrip (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : Prop :=
  u ∈ g.middleDomain ∧ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 < 1

variable {g : GluingData}

lemma mem_tubeStrip_one_of_mem_middleDomain (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

lemma mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

lemma scaledLogNorm_lt_one_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : g.scaledLogNorm p.1 < 1 := hp.2.2.2.2.1

lemma notMem_tube_of_not_exists_chart (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : ¬ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u) :
    u ∉ tube g.params D := fun h' => h (by rw [← hS.image_normalizedTubeChart D] at h'; exact h')

lemma false_of_memStrip_of_ne (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hD : IsFirstFoldFace D) (hD' : IsFirstFoldFace D')
    (hne : D ≠ D') {u : ComplexTwoSpace} (h : MemStrip g D u) (h' : MemStrip g D' u) : False := by
  obtain ⟨hu, p, hp, he, hl⟩ := h
  obtain ⟨-, p', hp', he', hl'⟩ := h'
  have g1 := hu.2.1 D p hp he
  have g2 := hu.2.1 D' p' hp' he'
  have hst := mem_tubeStrip_one_of_mem_middleDomain hM hp (by rw [he]; exact hu) hl
  obtain ⟨j, hj, hr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' (he.trans he'.symm)
  have hk := (hst.2.2.2.2.2 j).2
  unfold IsFirstFoldFace at hD hD'
  rcases hD with rfl|rfl|rfl|rfl <;> rcases hD' with rfl|rfl|rfl|rfl <;> (try exact hne rfl) <;>
    fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius, logCellCoords] at hr hk
  all_goals (rcases hk with hk|hk <;> rcases lt_abs.1 hk with hk|hk <;> linarith)

end PairGluingFold
end MonopoleEquations.BubbleGluing
