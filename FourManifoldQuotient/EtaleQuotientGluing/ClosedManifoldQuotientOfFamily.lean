import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCover

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient.FillingConstruction

theorem exists_closedFourManifold_quotient_of_family [Fact ExistsClosedManifoldQuotient] {ι Z : Type} [Finite ι] (U : ι → Set ComplexTwoSpace) (G : ι → ComplexTwoSpace → Z)
    (ho : ∀ i, IsOpen (U i)) (hl : ∀ i k, IsLocallyDiffeomorphicCoincidence modelComplexTwoSpace modelComplexTwoSpace (U i) (U k) (G i) (G k))
    (hs : ∀ i k, IsClosedCoincidence (U i) (U k) (G i) (G k)) (hi : ∀ i, LocallyInjectiveOn (U i) (G i))
    (hne : ∃ i, (U i).Nonempty)
    (hc : ∃ C : ι → Set ComplexTwoSpace, (∀ i, IsCompact (C i) ∧ C i ⊆ U i) ∧
      ∀ i, ∀ u ∈ U i, ∃ k, ∃ v ∈ C k, G i u = G k v) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace RealFourSpace Y) (_ : ClosedFourManifold Y)
      (_ : SecondCountableTopology Y) (j : Z → Y),
      (∀ i, ∀ u ∈ U i, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ (j ∘ G i) u) ∧
      (∀ i k, ∀ u ∈ U i, ∀ v ∈ U k, j (G i u) = j (G k v) → G i u = G k v) ∧
      ∀ y, ∃ i, ∃ u ∈ U i, j (G i u) = y := by
  classical
  let R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop := fun a b => a.2 ∈ U a.1 ∧ b.2 ∈ U b.1 ∧ G a.1 a.2 = G b.1 b.2
  have hE : IsEtaleEquivalence U R := by
    refine ⟨ho, fun a b h => ⟨h.1, h.2.1⟩, fun i u hu => ⟨hu, hu, rfl⟩,
      fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a b c h h' => ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩,
      ?_, ?_, ?_⟩
    · rintro ⟨i, u⟩ ⟨k, v⟩ ⟨hu, hv, e⟩
      obtain ⟨φ, h1, h2, h3⟩ := hl i k u hu v hv e
      refine ⟨φ, h1, h2, ?_⟩
      have h4 : ∀ᶠ w in 𝓝 u, φ w ∈ U k := continuousAt_of_isLocalDiffeomorphAt h1 ((ho k).mem_nhds (by rw [h2]; exact hv))
      filter_upwards [h3, h4, (ho i).mem_nhds hu] with w a1 a2 a3 using ⟨a3, a2, a1.symm⟩
    · intro i u hu
      obtain ⟨W, hW, h⟩ := hi i u hu
      exact ⟨W, hW, fun v hv v' hv' r => h hv hv' r.2.2⟩
    · intro i k u hu v hv hn
      have := hs i k u hu v hv (fun e => hn ⟨hu, hv, e⟩)
      rw [nhds_prod_eq] at this
      obtain ⟨W, hW, W', hW', h⟩ := mem_prod_iff.1 this
      exact ⟨W, hW, W', hW', fun u' hu' v' hv' r => h (mk_mem_prod hu' hv') r.2.2⟩
  obtain ⟨C, hC, hC'⟩ := hc
  obtain ⟨Y, t, ch, cl, sc, e, he⟩ := (Fact.out : ExistsClosedManifoldQuotient) ι U R hE hne ⟨C, hC, fun i u hu => by
    obtain ⟨k, v, hv, h⟩ := hC' i u hu
    exact ⟨k, v, hv, hu, (hC k).2 hv, h⟩⟩
  obtain ⟨i₀, u₀, -⟩ := hne
  let j : Z → Y := fun z =>
    if h : ∃ a : ι × ComplexTwoSpace, a.2 ∈ U a.1 ∧ G a.1 a.2 = z then e h.choose.1 h.choose.2 else e i₀ u₀
  have hj : ∀ i, ∀ u ∈ U i, j (G i u) = e i u := by
    intro i u hu
    have h : ∃ a : ι × ComplexTwoSpace, a.2 ∈ U a.1 ∧ G a.1 a.2 = G i u := ⟨(i, u), hu, rfl⟩
    simp only [j, dif_pos h]
    exact (he.eq_iff_rel _ _ _ h.choose_spec.1 _ hu).2 ⟨h.choose_spec.1, hu, h.choose_spec.2⟩
  refine ⟨Y, t, ch, cl, sc, j, fun i u hu => isLocalDiffeomorphAt_of_eventuallyEq (he.isLocalDiffeomorphAt i u hu) ?_, ?_, fun y => ?_⟩
  · filter_upwards [(ho i).mem_nhds hu] with w hw using hj i w hw
  · intro i k u hu v hv h
    rw [hj i u hu, hj k v hv] at h
    exact ((he.eq_iff_rel _ _ _ hu _ hv).1 h).2.2
  · obtain ⟨i, u, hu, h⟩ := he.exists_eq y
    exact ⟨i, u, hu, (hj i u hu).trans h⟩

variable {E₁ E₂ H₁ H₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {P₁ P₂ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
  [TopologicalSpace P₂] [ChartedSpace H₂ P₂] {Z : Type}

theorem exists_closedFourManifold_quotient_of_union [Fact ExistsClosedManifoldQuotient] [I₁.Boundaryless] [IsManifold I₁ ∞ P₁] [I₂.Boundaryless]
    [IsManifold I₂ ∞ P₂] (L₁ : E₁ ≃L[ℝ] ComplexTwoSpace) (L₂ : E₂ ≃L[ℝ] ComplexTwoSpace) {O₁ B₁ K₁ : Set P₁}
    {O₂ B₂ K₂ : Set P₂} (F₁ : P₁ → Z) (F₂ : P₂ → Z) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hB₁ : IsCompact B₁) (hB₂ : IsCompact B₂) (hOB₁ : O₁ ⊆ B₁) (hOB₂ : O₂ ⊆ B₂)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hKO₁ : K₁ ⊆ O₁) (hKO₂ : K₂ ⊆ O₂)
    (hne : O₂.Nonempty)
    (l11 : IsLocallyDiffeomorphicCoincidence I₁ I₁ O₁ O₁ F₁ F₁) (l21 : IsLocallyDiffeomorphicCoincidence I₂ I₁ O₂ O₁ F₂ F₁) (l22 : IsLocallyDiffeomorphicCoincidence I₂ I₂ O₂ O₂ F₂ F₂)
    (s11 : IsClosedCoincidence O₁ O₁ F₁ F₁) (s21 : IsClosedCoincidence O₂ O₁ F₂ F₁) (s22 : IsClosedCoincidence O₂ O₂ F₂ F₂)
    (i1 : LocallyInjectiveOn O₁ F₁) (i2 : LocallyInjectiveOn O₂ F₂)
    (c1 : ∀ x ∈ O₁, (∃ y ∈ K₁, F₁ x = F₁ y) ∨ ∃ y ∈ K₂, F₁ x = F₂ y)
    (c2 : ∀ x ∈ O₂, (∃ y ∈ K₁, F₂ x = F₁ y) ∨ ∃ y ∈ K₂, F₂ x = F₂ y) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace RealFourSpace Y) (_ : ClosedFourManifold Y)
      (_ : SecondCountableTopology Y) (j : Z → Y),
      (∀ x ∈ O₁, IsLocalDiffeomorphAt I₁ (𝓡 4) ∞ (j ∘ F₁) x) ∧
      (∀ x ∈ O₂, IsLocalDiffeomorphAt I₂ (𝓡 4) ∞ (j ∘ F₂) x) ∧
      InjOn j (F₁ '' O₁ ∪ F₂ '' O₂) ∧
      ∀ y, (∃ x ∈ O₁, j (F₁ x) = y) ∨ ∃ x ∈ O₂, j (F₂ x) = y := by
  obtain ⟨ι₁, _, U₁, g₁, p₁⟩ := exists_isLocalDiffeomorphCover (I₁ := I₁) L₁ hO₁ hB₁ hOB₁
  obtain ⟨ι₂, _, U₂, g₂, p₂⟩ := exists_isLocalDiffeomorphCover (I₁ := I₂) L₂ hO₂ hB₂ hOB₂
  obtain ⟨C₁, hC₁, hC₁'⟩ := p₁.exists_compact_subcover hK₁ hKO₁
  obtain ⟨C₂, hC₂, hC₂'⟩ := p₂.exists_compact_subcover hK₂ hKO₂
  have k1 := fun i u hu => continuousAt_of_isLocalDiffeomorphAt (p₁.isLocalDiffeomorphAt i u hu)
  have k2 := fun i u hu => continuousAt_of_isLocalDiffeomorphAt (p₂.isLocalDiffeomorphAt i u hu)
  let U : ι₁ ⊕ ι₂ → Set ComplexTwoSpace := Sum.elim U₁ U₂
  let G : ι₁ ⊕ ι₂ → ComplexTwoSpace → Z := Sum.elim (fun i => F₁ ∘ g₁ i) (fun i => F₂ ∘ g₂ i)
  have cov : ∀ z, ((∃ y ∈ K₁, z = F₁ y) ∨ ∃ y ∈ K₂, z = F₂ y) →
      ∃ k, ∃ v ∈ Sum.elim C₁ C₂ k, z = G k v := by
    rintro z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨k, v, hv, rfl⟩ := hC₁' y hy
      exact ⟨.inl k, v, hv, rfl⟩
    · obtain ⟨k, v, hv, rfl⟩ := hC₂' y hy
      exact ⟨.inr k, v, hv, rfl⟩
  obtain ⟨Y, t, ch, cl, sc, j, h1, h2, h3⟩ := exists_closedFourManifold_quotient_of_family U G
    (by rintro (i | i); exacts [p₁.isOpen_domain i, p₂.isOpen_domain i])
    (by
      rintro (i | i) (k | k)
      · exact l11.comp (p₁.mapsTo i) (p₁.mapsTo k) (p₁.isLocalDiffeomorphAt i) (p₁.isLocalDiffeomorphAt k)
      · exact l21.swap.comp (p₁.mapsTo i) (p₂.mapsTo k) (p₁.isLocalDiffeomorphAt i) (p₂.isLocalDiffeomorphAt k)
      · exact l21.comp (p₂.mapsTo i) (p₁.mapsTo k) (p₂.isLocalDiffeomorphAt i) (p₁.isLocalDiffeomorphAt k)
      · exact l22.comp (p₂.mapsTo i) (p₂.mapsTo k) (p₂.isLocalDiffeomorphAt i) (p₂.isLocalDiffeomorphAt k))
    (by
      rintro (i | i) (k | k)
      · exact s11.comp (p₁.mapsTo i) (p₁.mapsTo k) (k1 i) (k1 k)
      · exact s21.symm_swap.comp (p₁.mapsTo i) (p₂.mapsTo k) (k1 i) (k2 k)
      · exact s21.comp (p₂.mapsTo i) (p₁.mapsTo k) (k2 i) (k1 k)
      · exact s22.comp (p₂.mapsTo i) (p₂.mapsTo k) (k2 i) (k2 k))
    (by
      rintro (i | i)
      · exact i1.comp (p₁.mapsTo i) (p₁.isLocalDiffeomorphAt i)
      · exact i2.comp (p₂.mapsTo i) (p₂.isLocalDiffeomorphAt i))
    (by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, u, hu, -⟩ := p₂.exists_apply_eq x hx
      exact ⟨.inr i, u, hu⟩)
    ⟨Sum.elim C₁ C₂, by rintro (i | i); exacts [hC₁ i, hC₂ i], by
      rintro (i | i) u hu
      · exact cov _ (c1 _ (p₁.mapsTo i hu))
      · exact cov _ (c2 _ (p₂.mapsTo i hu))⟩
  have rep : ∀ z ∈ F₁ '' O₁ ∪ F₂ '' O₂, ∃ i, ∃ u ∈ U i, G i u = z := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨i, u, hu, rfl⟩ := p₁.exists_apply_eq x hx
      exact ⟨.inl i, u, hu, rfl⟩
    · obtain ⟨i, u, hu, rfl⟩ := p₂.exists_apply_eq x hx
      exact ⟨.inr i, u, hu, rfl⟩
  refine ⟨Y, t, ch, cl, sc, j, fun x hx => ?_, fun x hx => ?_, fun z hz z' hz' e => ?_, fun y => ?_⟩
  · obtain ⟨i, u, hu, rfl⟩ := p₁.exists_apply_eq x hx
    exact isLocalDiffeomorphAt_of_comp_eventuallyEq (p₁.isLocalDiffeomorphAt i u hu) (h1 (.inl i) u hu) (Eventually.of_forall fun _ => rfl)
  · obtain ⟨i, u, hu, rfl⟩ := p₂.exists_apply_eq x hx
    exact isLocalDiffeomorphAt_of_comp_eventuallyEq (p₂.isLocalDiffeomorphAt i u hu) (h1 (.inr i) u hu) (Eventually.of_forall fun _ => rfl)
  · obtain ⟨i, u, hu, rfl⟩ := rep z hz
    obtain ⟨k, v, hv, rfl⟩ := rep z' hz'
    exact h2 i k u hu v hv e
  · obtain ⟨i | i, u, hu, h⟩ := h3 y
    · exact Or.inl ⟨_, p₁.mapsTo i hu, h⟩
    · exact Or.inr ⟨_, p₂.mapsTo i hu, h⟩

end FourManifoldQuotient.FillingConstruction
