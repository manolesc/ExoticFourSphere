import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient.FillingConstruction

section
variable {E₁ E₂ E₃ E₄ H₁ H₂ H₃ H₄ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [TopologicalSpace H₄]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃} {I₄ : ModelWithCorners ℝ E₄ H₄}
  {P₁ P₂ P₃ P₄ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
  [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [TopologicalSpace P₃] [ChartedSpace H₃ P₃]
  [TopologicalSpace P₄] [ChartedSpace H₄ P₄] {Z : Type}

theorem isLocalDiffeomorphAt_of_invOn {f : P₁ → P₂} {g : P₂ → P₁} {S : Set P₁} {T : Set P₂} (hS : IsOpen S)
    (hT : IsOpen T) (hf : MapsTo f S T) (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (sf : ContMDiffOn I₁ I₂ ∞ f S) (sg : ContMDiffOn I₂ I₁ ∞ g T)
    {x : P₁} (hx : x ∈ S) : IsLocalDiffeomorphAt I₁ I₂ ∞ f x :=
  ⟨{ toFun := f, invFun := g, source := S, target := T, map_source' := hf, map_target' := hg,
     left_inv' := hgf, right_inv' := hfg, open_source := hS, open_target := hT,
     contMDiffOn_toFun := sf, contMDiffOn_invFun := sg }, hx, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_of_eventuallyEq {f g : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I₁ I₂ ∞ g x := by
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 h
  obtain ⟨Φ, hx, he⟩ := hf
  let Ψ : PartialDiffeomorph I₁ I₁ P₁ P₁ ∞ :=
    { toFun := id, invFun := id, source := W, target := W, map_source' := fun _ h => h,
      map_target' := fun _ h => h, left_inv' := fun _ _ => rfl, right_inv' := fun _ _ => rfl,
      open_source := hWo, open_target := hWo,
      contMDiffOn_toFun := contMDiffOn_id, contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨Ψ.trans Φ, ⟨hxW, hx⟩, fun y hy => ?_⟩
  exact (hW hy.1).trans (he hy.2)

theorem isLocalDiffeomorphAt_id (x : P₁) : IsLocalDiffeomorphAt I₁ I₁ ∞ (id : P₁ → P₁) x :=
  isLocalDiffeomorphAt_of_invOn (g := id) isOpen_univ isOpen_univ (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => rfl) contMDiffOn_id contMDiffOn_id (mem_univ x)

theorem exists_localInverse_of_isLocalDiffeomorphAt {f : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    ∃ g : P₂ → P₁, IsLocalDiffeomorphAt I₂ I₁ ∞ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y :=
  ⟨hf.localInverse, hf.localInverse_isLocalDiffeomorphAt,
    hf.localInverse_left_inv hf.localInverse_mem_target, hf.localInverse_eventuallyEq_right,
    hf.localInverse_eventuallyEq_left⟩

theorem continuousAt_of_isLocalDiffeomorphAt {f : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) :
    ContinuousAt f x := hf.contMDiffAt.continuousAt

theorem isLocalDiffeomorphAt_comp {f : P₁ → P₂} {g : P₂ → P₃} {x : P₁} {y : P₂}
    (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g y) (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : f x = y) : IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x := by
  subst h; exact hf.comp _ _ hg

theorem image_mem_nhds_of_isLocalDiffeomorphAt {f : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x) {W : Set P₁}
    (hW : W ∈ 𝓝 x) : f '' W ∈ 𝓝 (f x) := by
  obtain ⟨g, hg, h0, h1, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt hf
  have : g ⁻¹' W ∈ 𝓝 (f x) := continuousAt_of_isLocalDiffeomorphAt hg (by rwa [h0])
  filter_upwards [this, h1] with y hy hy1 using ⟨g y, hy, hy1⟩

theorem isLocalDiffeomorphAt_of_comp_eventuallyEq {g : P₁ → P₂} {f : P₂ → P₃} {e : P₁ → P₃} {x : P₁}
    (hg : IsLocalDiffeomorphAt I₁ I₂ ∞ g x) (he : IsLocalDiffeomorphAt I₁ I₃ ∞ e x)
    (h : ∀ᶠ u in 𝓝 x, f (g u) = e u) : IsLocalDiffeomorphAt I₂ I₃ ∞ f (g x) := by
  obtain ⟨k, hk, h0, h1, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt hg
  refine isLocalDiffeomorphAt_of_eventuallyEq (isLocalDiffeomorphAt_comp he hk h0) ?_
  have : ∀ᶠ y in 𝓝 (g x), f (g (k y)) = e (k y) := (continuousAt_of_isLocalDiffeomorphAt hk).eventually (by rwa [h0])
  filter_upwards [this, h1] with y hy hy1
  rw [Function.comp, ← hy, hy1]

variable (I₁ I₂) in
def IsLocallyDiffeomorphicCoincidence (O₁ : Set P₁) (O₂ : Set P₂) (F₁ : P₁ → Z) (F₂ : P₂ → Z) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, F₁ x = F₂ y → ∃ φ : P₁ → P₂, IsLocalDiffeomorphAt I₁ I₂ ∞ φ x ∧ φ x = y ∧
    ∀ᶠ x' in 𝓝 x, F₂ (φ x') = F₁ x'

def IsClosedCoincidence (O₁ : Set P₁) (O₂ : Set P₂) (F₁ : P₁ → Z) (F₂ : P₂ → Z) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, F₁ x ≠ F₂ y → ∀ᶠ p in 𝓝 (x, y), F₁ p.1 ≠ F₂ p.2

def LocallyInjectiveOn (O₁ : Set P₁) (F₁ : P₁ → Z) : Prop := ∀ x ∈ O₁, ∃ W ∈ 𝓝 x, InjOn F₁ W

variable {O₁ : Set P₁} {O₂ : Set P₂} {O₃ : Set P₃} {O₄ : Set P₄} {F₁ : P₁ → Z} {F₂ : P₂ → Z}

theorem IsLocallyDiffeomorphicCoincidence.swap (h : IsLocallyDiffeomorphicCoincidence I₁ I₂ O₁ O₂ F₁ F₂) : IsLocallyDiffeomorphicCoincidence I₂ I₁ O₂ O₁ F₂ F₁ := by
  intro y hy x hx e
  obtain ⟨φ, h1, h2, h3⟩ := h x hx y hy e.symm
  subst h2
  obtain ⟨g, hg, h0, h4, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt h1
  refine ⟨g, hg, h0, ?_⟩
  have : ∀ᶠ y in 𝓝 (φ x), F₂ (φ (g y)) = F₁ (g y) := (continuousAt_of_isLocalDiffeomorphAt hg).eventually (by rwa [h0])
  filter_upwards [this, h4] with y hy hy1
  rw [← hy, hy1]

theorem IsClosedCoincidence.symm_swap (h : IsClosedCoincidence O₁ O₂ F₁ F₂) : IsClosedCoincidence O₂ O₁ F₂ F₁ := by
  intro y hy x hx e
  have := h x hx y hy e.symm
  have h2 : Tendsto (Prod.swap : P₂ × P₁ → P₁ × P₂) (𝓝 (y, x)) (𝓝 (x, y)) :=
    continuous_swap.continuousAt
  filter_upwards [h2.eventually this] with p hp using hp.symm

theorem IsLocallyDiffeomorphicCoincidence.comp (h : IsLocallyDiffeomorphicCoincidence I₁ I₂ O₁ O₂ F₁ F₂) {g : P₃ → P₁} {g' : P₄ → P₂}
    (hm : MapsTo g O₃ O₁) (hm' : MapsTo g' O₄ O₂)
    (hg : ∀ u ∈ O₃, IsLocalDiffeomorphAt I₃ I₁ ∞ g u)
    (hg' : ∀ u ∈ O₄, IsLocalDiffeomorphAt I₄ I₂ ∞ g' u) :
    IsLocallyDiffeomorphicCoincidence I₃ I₄ O₃ O₄ (F₁ ∘ g) (F₂ ∘ g') := by
  intro u hu v hv e
  obtain ⟨φ, h1, h2, h3⟩ := h _ (hm hu) _ (hm' hv) e
  obtain ⟨k, hk, h0, h4, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt (hg' v hv)
  have h5 : IsLocalDiffeomorphAt I₃ I₂ ∞ (φ ∘ g) u := isLocalDiffeomorphAt_comp h1 (hg u hu) rfl
  refine ⟨k ∘ φ ∘ g, isLocalDiffeomorphAt_comp hk h5 h2, by simp [h2, h0], ?_⟩
  have a1 := (continuousAt_of_isLocalDiffeomorphAt (hg u hu)).eventually h3
  have a2 : ∀ᶠ w in 𝓝 u, g' (k ((φ ∘ g) w)) = (φ ∘ g) w :=
    (continuousAt_of_isLocalDiffeomorphAt h5).eventually (by rwa [show (φ ∘ g) u = g' v from h2])
  filter_upwards [a1, a2] with w hw1 hw2
  simp only [Function.comp] at *
  rw [hw2, hw1]

theorem IsClosedCoincidence.comp (h : IsClosedCoincidence O₁ O₂ F₁ F₂) {g : P₃ → P₁} {g' : P₄ → P₂}
    (hm : MapsTo g O₃ O₁) (hm' : MapsTo g' O₄ O₂)
    (hg : ∀ u ∈ O₃, ContinuousAt g u) (hg' : ∀ u ∈ O₄, ContinuousAt g' u) :
    IsClosedCoincidence O₃ O₄ (F₁ ∘ g) (F₂ ∘ g') := by
  intro u hu v hv e
  exact ((hg u hu).prodMap' (hg' v hv)).eventually (h _ (hm hu) _ (hm' hv) e)

theorem LocallyInjectiveOn.comp (h : LocallyInjectiveOn O₁ F₁) {g : P₃ → P₁} (hm : MapsTo g O₃ O₁)
    (hg : ∀ u ∈ O₃, IsLocalDiffeomorphAt I₃ I₁ ∞ g u) : LocallyInjectiveOn O₃ (F₁ ∘ g) := by
  intro u hu
  obtain ⟨W, hW, hi⟩ := h _ (hm hu)
  obtain ⟨k, -, -, -, h4⟩ := exists_localInverse_of_isLocalDiffeomorphAt (hg u hu)
  refine ⟨g ⁻¹' W ∩ {y | k (g y) = y}, inter_mem (continuousAt_of_isLocalDiffeomorphAt (hg u hu) hW) h4, ?_⟩
  intro a ha b hb e
  have : g a = g b := hi ha.1 hb.1 e
  rw [← ha.2, this, hb.2]

variable (I₁) in
structure IsLocalDiffeomorphCover (O : Set P₁) {ι : Type} (U : ι → Set ComplexTwoSpace) (g : ι → ComplexTwoSpace → P₁) : Prop where
  isOpen_domain : ∀ i, IsOpen (U i)
  mapsTo : ∀ i, MapsTo (g i) (U i) O
  isLocalDiffeomorphAt : ∀ i, ∀ u ∈ U i, IsLocalDiffeomorphAt modelComplexTwoSpace I₁ ∞ (g i) u
  exists_apply_eq : ∀ x ∈ O, ∃ i, ∃ u ∈ U i, g i u = x

theorem IsLocalDiffeomorphCover.exists_compact_subcover {O : Set P₁} {ι : Type} {U : ι → Set ComplexTwoSpace} {g : ι → ComplexTwoSpace → P₁}
    (h : IsLocalDiffeomorphCover I₁ O U g) {K : Set P₁} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ι → Set ComplexTwoSpace, (∀ i, IsCompact (C i) ∧ C i ⊆ U i) ∧ ∀ x ∈ K, ∃ i, ∃ u ∈ C i, g i u = x := by
  classical
  refine hK.induction_on (p := fun S => ∃ C : ι → Set ComplexTwoSpace, (∀ i, IsCompact (C i) ∧ C i ⊆ U i) ∧
    ∀ x ∈ S, ∃ i, ∃ u ∈ C i, g i u = x) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => ∅, fun i => ⟨isCompact_empty, empty_subset _⟩, by simp⟩
  · rintro s t hst ⟨C, h1, h2⟩
    exact ⟨C, h1, fun x hx => h2 x (hst hx)⟩
  · rintro s t ⟨C, h1, h2⟩ ⟨C', h1', h2'⟩
    refine ⟨fun i => C i ∪ C' i, fun i => ⟨(h1 i).1.union (h1' i).1,
      union_subset (h1 i).2 (h1' i).2⟩, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨i, u, hu, e⟩ := h2 x hx
      exact ⟨i, u, Or.inl hu, e⟩
    · obtain ⟨i, u, hu, e⟩ := h2' x hx
      exact ⟨i, u, Or.inr hu, e⟩
  · intro x hx
    obtain ⟨i, u, hu, rfl⟩ := h.exists_apply_eq x (hKO hx)
    obtain ⟨N, hN, hNU, hNc⟩ := local_compact_nhds ((h.isOpen_domain i).mem_nhds hu)
    refine ⟨g i '' N, mem_nhdsWithin_of_mem_nhds (image_mem_nhds_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt i u hu) hN),
      fun j => if j = i then N else ∅, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [hNc, hNU]
      · simp [hj]
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨i, v, by simpa using hv, rfl⟩

theorem exists_isLocalDiffeomorphCover [I₁.Boundaryless] [IsManifold I₁ ∞ P₁] (L : E₁ ≃L[ℝ] ComplexTwoSpace) {O K : Set P₁}
    (hO : IsOpen O) (hK : IsCompact K) (hO_sub : O ⊆ K) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set ComplexTwoSpace) (g : ι → ComplexTwoSpace → P₁), IsLocalDiffeomorphCover I₁ O U g := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : P₁ => (chartAt H₁ x).source)
    (fun x => (chartAt H₁ x).open_source) (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H₁ x⟩)
  have key : ∀ (x : P₁) (u : ComplexTwoSpace), L.symm u ∈ (extChartAt I₁ x).target →
      IsLocalDiffeomorphAt modelComplexTwoSpace I₁ ∞ ((extChartAt I₁ x).symm ∘ L.symm) u := by
    intro x u hu
    refine isLocalDiffeomorphAt_comp (I₂ := 𝓘(ℝ, E₁)) ?_ (L.symm.toDiffeomorph.isLocalDiffeomorph u) rfl
    exact isLocalDiffeomorphAt_of_invOn (g := extChartAt I₁ x) (isOpen_extChartAt_target x)
      (isOpen_extChartAt_source x) (fun _ h => (extChartAt I₁ x).map_target h)
      (fun _ h => (extChartAt I₁ x).map_source h) (fun _ h => (extChartAt I₁ x).right_inv h)
      (fun _ h => (extChartAt I₁ x).left_inv h) (contMDiffOn_extChartAt_symm x)
      (by rw [extChartAt_source]; exact contMDiffOn_extChartAt) hu
  refine ⟨s, inferInstance, fun x => {u | L.symm u ∈ (extChartAt I₁ x.1).target ∧
    (extChartAt I₁ x.1).symm (L.symm u) ∈ O}, fun x => (extChartAt I₁ x.1).symm ∘ L.symm,
    fun x => ?_, fun x u hu => hu.2, fun x u hu => key _ _ hu.1, fun y hy => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro u hu
    exact inter_mem (L.symm.continuous.continuousAt ((isOpen_extChartAt_target x.1).mem_nhds hu.1))
      (continuousAt_of_isLocalDiffeomorphAt (key _ _ hu.1) (hO.mem_nhds hu.2))
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs (hO_sub hy))
    have hyx' : y ∈ (extChartAt I₁ x).source := by rwa [extChartAt_source]
    refine ⟨⟨x, hx⟩, L (extChartAt I₁ x y), ⟨?_, ?_⟩, ?_⟩
    · rw [L.symm_apply_apply]; exact (extChartAt I₁ x).map_source hyx'
    · rw [L.symm_apply_apply, (extChartAt I₁ x).left_inv hyx']; exact hy
    · rw [Function.comp, L.symm_apply_apply, (extChartAt I₁ x).left_inv hyx']

end

end FourManifoldQuotient.FillingConstruction
