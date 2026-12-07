import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionExtensionByZero

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

lemma isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target (𝒜.chart b).open_source

lemma mem_overlap_and_transition_mem_iff {a b : Fin 𝒜.numCharts} {L : Set RealFourSpace} (hL : L ⊆ 𝒜.chartTarget a) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b) :
    (x ∈ 𝒜.overlap b a ∧ 𝒜.transition b a x ∈ L) ↔ (𝒜.chart b).symm x ∈ (𝒜.chart a).symm '' L := by
  constructor
  · rintro ⟨⟨_, hs⟩, hl⟩
    exact ⟨_, hl, (𝒜.chart a).left_inv hs⟩
  · rintro ⟨l, hl, he⟩
    have hla : (𝒜.chart a).symm l ∈ (𝒜.chart a).source := (𝒜.chart a).map_target (hL hl)
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · show (𝒜.chart b).symm x ∈ (𝒜.chart a).source
      rw [← he]; exact hla
    · show 𝒜.chart a ((𝒜.chart b).symm x) ∈ L
      rw [← he, (𝒜.chart a).right_inv (hL hl)]; exact hl

lemma extendByZero_eventuallyEq_of_mem_overlap (κ : TransitionCocycle 𝒜 W) (a b : Fin 𝒜.numCharts) (f : RealFourSpace → W) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b a) :
    κ.extendByZero a f b =ᶠ[𝓝 x] fun y => κ b a y (f (𝒜.transition b a y)) := by
  filter_upwards [(isOpen_overlap b a).mem_nhds hx] with y hy
  simp [TransitionCocycle.extendByZero, hy]

lemma extendByZero_eventuallyEq_zero [T2Space X] (κ : TransitionCocycle 𝒜 W) {a b : Fin 𝒜.numCharts} {L : Set RealFourSpace} (hLc : IsCompact L)
    (hL : L ⊆ 𝒜.chartTarget a) {f : RealFourSpace → W} (hf : tsupport f ⊆ L) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b)
    (hS : (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' L) : κ.extendByZero a f b =ᶠ[𝓝 x] 0 := by
  have hSc : IsCompact ((𝒜.chart a).symm '' L) :=
    hLc.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hL)
  have hN : IsOpen ((𝒜.chart b).target ∩ (𝒜.chart b).symm ⁻¹' ((𝒜.chart a).symm '' L)ᶜ) :=
    (𝒜.chart b).continuousOn_symm.isOpen_inter_preimage (𝒜.chart b).open_target hSc.isClosed.isOpen_compl
  filter_upwards [hN.mem_nhds ⟨hx, hS⟩] with y hy
  simp only [TransitionCocycle.extendByZero, Pi.zero_apply]
  split_ifs with h
  · have : f (𝒜.transition b a y) = 0 := by
      by_contra hne
      exact hy.2 ((mem_overlap_and_transition_mem_iff hL hy.1).1 ⟨h, hf (subset_tsupport _ hne)⟩)
    rw [this, map_zero]
  · rfl

lemma contDiffOn_extendByZero [T2Space X] (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle)
    (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) {a : Fin 𝒜.numCharts} {L : Set RealFourSpace}
    (hLc : IsCompact L) (hL : L ⊆ 𝒜.chartTarget a) {f : RealFourSpace → W} (hfs : ContDiff ℝ ∞ f)
    (hf : tsupport f ⊆ L) (b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (κ.extendByZero a f b) (𝒜.chartTarget b) := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : x ∈ 𝒜.overlap b a
  · have : ContDiffOn ℝ ∞ (fun y => κ b a y (f (𝒜.transition b a y))) (𝒜.overlap b a) :=
      (hκ.contDiffOn b a).clm_apply (hfs.comp_contDiffOn (hψ b a))
    exact (this.contDiffAt ((isOpen_overlap b a).mem_nhds h)).congr_of_eventuallyEq
      (extendByZero_eventuallyEq_of_mem_overlap κ a b f h)
  · have hS : (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' L := fun hm => h ((mem_overlap_and_transition_mem_iff hL hx).2 hm).1
    exact (contDiff_zero_fun.contDiffAt).congr_of_eventuallyEq (extendByZero_eventuallyEq_zero κ hLc hL hf hx hS)

lemma isSection_extendByZero (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) (f : RealFourSpace → W) :
    κ.IsSection (κ.extendByZero a f) := by
  intro b c x hx
  have hxb : x ∈ 𝒜.chartTarget b := hx.1
  have hsc : (𝒜.chart b).symm x ∈ (𝒜.chart c).source := hx.2
  have hy : 𝒜.transition b c x ∈ 𝒜.chartTarget c := (𝒜.chart c).map_source hsc
  have hsy : (𝒜.chart c).symm (𝒜.transition b c x) = (𝒜.chart b).symm x := (𝒜.chart c).left_inv hsc
  by_cases h : x ∈ 𝒜.overlap b a
  · have hya : 𝒜.transition b c x ∈ 𝒜.overlap c a := ⟨hy, by
      show (𝒜.chart c).symm (𝒜.transition b c x) ∈ (𝒜.chart a).source; rw [hsy]; exact h.2⟩
    have hψ : 𝒜.transition c a (𝒜.transition b c x) = 𝒜.transition b a x := by
      show 𝒜.chart a ((𝒜.chart c).symm (𝒜.transition b c x)) = 𝒜.chart a ((𝒜.chart b).symm x); rw [hsy]
    simp only [TransitionCocycle.extendByZero, if_pos h, if_pos hya, hψ]
    rw [← hκ.mul_comp_eq b c a x ⟨hx, h⟩]; rfl
  · have hya : 𝒜.transition b c x ∉ 𝒜.overlap c a := fun hm => h ⟨hxb, by
      have := hm.2; simp only [Set.mem_preimage, hsy] at this; exact this⟩
    simp [TransitionCocycle.extendByZero, h, hya]

lemma extendByZero_mem_smoothSections [T2Space X] (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle)
    (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) {a : Fin 𝒜.numCharts} {L : Set RealFourSpace}
    (hLc : IsCompact L) (hL : L ⊆ 𝒜.chartTarget a) {f : RealFourSpace → W} (hfs : ContDiff ℝ ∞ f)
    (hf : tsupport f ⊆ L) : κ.extendByZero a f ∈ κ.smoothSections := by
  refine ⟨⟨fun b => contDiffOn_extendByZero κ hκ hψ hLc hL hfs hf b, isSection_extendByZero κ hκ a f⟩, fun b x hx => ?_⟩
  have : x ∉ 𝒜.overlap b a := fun h => hx h.1
  simp [TransitionCocycle.extendByZero, this]

lemma extendByZero_apply_self (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) (f : RealFourSpace → W) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : κ.extendByZero a f a x = f x := by
  have h : x ∈ 𝒜.overlap a a := ⟨hx, (𝒜.chart a).map_target hx⟩
  have h2 : 𝒜.transition a a x = x := (𝒜.chart a).right_inv hx
  simp only [TransitionCocycle.extendByZero, if_pos h, hκ.apply_self_eq_one a x hx, h2, ContinuousLinearMap.one_apply]

lemma sum_extendByZero_sq_smul_eq (κ : TransitionCocycle 𝒜 W) (χ : 𝒜.LocalFamily ℝ) (hχ : IsSquarePartitionOfUnity 𝒜 χ) (u : κ.smoothSections) :
    ∑ b, κ.extendByZero b (fun x => (χ b x) ^ 2 • u.1 b x) = u.1 := by
  have hu : κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 := u.2
  funext a x
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have key : ∀ b, κ.extendByZero b (fun x => (χ b x) ^ 2 • u.1 b x) a x =
        ((TransitionCocycle.trivial 𝒜 ℝ).extendByZero b (χ b) a x) ^ 2 • u.1 a x := by
      intro b
      by_cases h : x ∈ 𝒜.overlap a b
      · simp only [TransitionCocycle.extendByZero, if_pos h, TransitionCocycle.trivial, ContinuousLinearMap.one_apply, map_smul]
        rw [← hu.1.2 a b x h]
      · simp [TransitionCocycle.extendByZero, h]
    simp only [key, ← Finset.sum_smul, hχ.sum_sq_eq_one a x hx, one_smul]
  · have : ∀ b, κ.extendByZero b (fun x => (χ b x) ^ 2 • u.1 b x) a x = 0 := fun b => by
      have h : x ∉ 𝒜.overlap a b := fun h => hx h.1
      simp [TransitionCocycle.extendByZero, h]
    simp [this, hu.2 a x hx]

end SectionExtensionByZero
end MonopoleEquations
