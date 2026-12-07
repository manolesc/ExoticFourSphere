import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient

namespace FoldedRelation

lemma isSmoothLocalDiffeomorphAt_id (u : ComplexTwoSpace) : IsSmoothLocalDiffeomorphAt id u := by
  have := (Diffeomorph.refl modelComplexTwoSpace ComplexTwoSpace ∞).isLocalDiffeomorph u
  unfold IsSmoothLocalDiffeomorphAt
  simpa using this

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContinuousAt φ u :=
  IsLocalDiffeomorphAt.contMDiffAt h |>.continuousAt

theorem isEtaleEquivalence_identityRel (ι : Type) (U : ι → Set ComplexTwoSpace) (hU : ∀ i, IsOpen (U i)) : IsEtaleEquivalence U (IdentityRel U) where
  isOpen := hU
  mem_of_rel := by
    rintro a b ⟨ha, rfl⟩; exact ⟨ha, ha⟩
  refl_of_mem := fun i u hu => ⟨hu, rfl⟩
  symm := by rintro a b ⟨ha, rfl⟩; exact ⟨ha, rfl⟩
  trans := by rintro a b c ⟨ha, rfl⟩ ⟨-, rfl⟩; exact ⟨ha, rfl⟩
  isLocallyDiffeomorphGraph := by
    rintro a b ⟨ha, rfl⟩
    refine ⟨id, isSmoothLocalDiffeomorphAt_id _, rfl, ?_⟩
    filter_upwards [(hU a.1).mem_nhds ha] with u hu
    exact ⟨hu, rfl⟩
  locally_free := by
    intro i u hu
    refine ⟨univ, univ_mem, ?_⟩
    rintro v - v' - ⟨-, h⟩
    exact congrArg Prod.snd h
  eventually_not_rel_of_not_rel := by
    intro i j u hu v hv hn
    by_cases huv : u = v
    · refine ⟨univ, univ_mem, univ, univ_mem, ?_⟩
      rintro u' - v' - ⟨-, h⟩
      apply hn
      subst huv
      have hij : i = j := congrArg Prod.fst h
      subst hij
      exact ⟨hu, rfl⟩
    · obtain ⟨W, W', hW, hW', huW, hvW', hd⟩ := t2_separation huv
      refine ⟨W, hW.mem_nhds huW, W', hW'.mem_nhds hvW', ?_⟩
      rintro u' hu' v' hv' ⟨-, h⟩
      have e : u' = v' := congrArg Prod.snd h
      subst e
      exact Set.disjoint_left.1 hd hu' hv'

variable {ι : Type} {U : ι → Set ComplexTwoSpace} {R Φ : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop} {h : ι × ComplexTwoSpace → ℝ}

lemma height_add_eq_zero_of_rel_fold_rel (hF : IsFoldingInvolution U R Φ h) {a b : ι × ComplexTwoSpace}
    (hs : ∃ a' b', R a a' ∧ Φ a' b' ∧ R b' b) : h a + h b = 0 := by
  obtain ⟨a', b', h1, h2, h3⟩ := hs
  have e1 := hF.height_eq_of_rel _ _ h1
  have e3 := hF.height_eq_of_rel _ _ h3
  have e2 := (hF.mem_height_of_fold _ _ h2).2.2.2
  linarith

lemma exists_nhds_height_add_pos_of_pos (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) {i j : ι} {u v : ComplexTwoSpace} (hu : u ∈ U i)
    (hv : v ∈ U j) (hs : 0 < h (i, u) + h (j, v)) :
    ∃ W ∈ 𝓝 u, ∃ W' ∈ 𝓝 v, ∀ u' ∈ W, ∀ v' ∈ W', 0 < h (i, u') + h (j, v') := by
  have cu : ContinuousAt (fun w => h (i, w)) u := (hF.continuousOn_height i).continuousAt ((hR.isOpen i).mem_nhds hu)
  have cv : ContinuousAt (fun w => h (j, w)) v := (hF.continuousOn_height j).continuousAt ((hR.isOpen j).mem_nhds hv)
  set s := h (i, u) + h (j, v) with hsdef
  refine ⟨_, cu.preimage_mem_nhds (Ioi_mem_nhds (show h (i, u) - s / 2 < h (i, u) by linarith)),
    _, cv.preimage_mem_nhds (Ioi_mem_nhds (show h (j, v) - s / 2 < h (j, v) by linarith)), ?_⟩
  intro u' hu' v' hv'
  simp only [mem_preimage, mem_Ioi] at hu' hv'
  linarith

lemma exists_continuous_partner_of_height_lt_one (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) {i : ι} {u : ComplexTwoSpace} (hu : u ∈ U i)
    (hl : h (i, u) < 1) :
    ∃ (phi : ComplexTwoSpace → ComplexTwoSpace) (a0 b0 : ι × ComplexTwoSpace), R (i, u) a0 ∧ Φ a0 b0 ∧ ContinuousAt phi u ∧
      phi u = b0.2 ∧ ∀ᶠ v in 𝓝 u, ∀ c, (∃ a' b', R (i, v) a' ∧ Φ a' b' ∧ R b' c) →
        R c (b0.1, phi v) := by
  obtain ⟨a0, b0, hra, hΦ⟩ := hF.exists_fold_of_height_lt_one i u hu hl
  obtain ⟨ψ, hψ, hψu, hψev⟩ := hR.isLocallyDiffeomorphGraph _ _ hra
  obtain ⟨χ, hχ, hχa, hχev⟩ := hF.isLocallyDiffeomorphGraph _ _ hΦ
  have hψu' : ψ u = a0.2 := hψu
  have hT : Tendsto ψ (𝓝 u) (𝓝 a0.2) := by
    have := (continuousAt_of_isSmoothLocalDiffeomorphAt hψ).tendsto
    rwa [hψu'] at this
  refine ⟨χ ∘ ψ, a0, b0, hra, hΦ, ?_, ?_, ?_⟩
  · exact ContinuousAt.comp_of_eq (continuousAt_of_isSmoothLocalDiffeomorphAt hχ) (continuousAt_of_isSmoothLocalDiffeomorphAt hψ) hψu'
  · simp only [Function.comp_apply, hψu', hχa]
  · filter_upwards [hψev, hT.eventually hχev] with v hv1 hv2
    rintro c ⟨a', b', h1, h2, h3⟩
    have e1 : R a' (a0.1, ψ v) := hR.trans _ _ _ (hR.symm _ _ h1) hv1
    have e2 : R b' (b0.1, χ (ψ v)) := hF.rel_of_fold_of_rel _ _ _ _ h2 hv2 e1
    exact hR.trans _ _ _ (hR.symm _ _ h3) e2

lemma foldedRel_symm (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) (a b : ι × ComplexTwoSpace) :
    FoldedRel R Φ a b → FoldedRel R Φ b a := by
  rintro (hr | ⟨a', b', h1, h2, h3⟩)
  · exact Or.inl (hR.symm _ _ hr)
  · obtain ⟨b'', a'', g1, g2, g3⟩ := hF.exists_fold_symm _ _ h2
    exact Or.inr ⟨b'', a'', hR.trans _ _ _ (hR.symm _ _ h3) g1, g2,
      hR.trans _ _ _ g3 (hR.symm _ _ h1)⟩

lemma foldedRel_trans (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) (a b c : ι × ComplexTwoSpace) :
    FoldedRel R Φ a b → FoldedRel R Φ b c → FoldedRel R Φ a c := by
  rintro (hr | ⟨a1, b1, h1, h2, h3⟩) (hr' | ⟨a2, b2, g1, g2, g3⟩)
  · exact Or.inl (hR.trans _ _ _ hr hr')
  · exact Or.inr ⟨a2, b2, hR.trans _ _ _ hr g1, g2, g3⟩
  · exact Or.inr ⟨a1, b1, h1, h2, hR.trans _ _ _ h3 hr'⟩
  · obtain ⟨b1', a1', k1, k2, k3⟩ := hF.exists_fold_symm _ _ h2
    have e : R b1' a2 := hR.trans _ _ _ (hR.symm _ _ k1) (hR.trans _ _ _ h3 g1)
    have f : R a1' b2 := hF.rel_of_fold_of_rel _ _ _ _ k2 g2 e
    exact Or.inl (hR.trans _ _ _ h1 (hR.trans _ _ _ (hR.symm _ _ k3) (hR.trans _ _ _ f g3)))

lemma isLocallyDiffeomorphGraph_foldedRel (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) : IsLocallyDiffeomorphGraph (FoldedRel R Φ) := by
  rintro a b (hr | ⟨a', b', h1, h2, h3⟩)
  · obtain ⟨φ, hφ, hφa, hev⟩ := hR.isLocallyDiffeomorphGraph a b hr
    exact ⟨φ, hφ, hφa, hev.mono fun u hu => Or.inl hu⟩
  · obtain ⟨φ1, d1, e1, ev1⟩ := hR.isLocallyDiffeomorphGraph _ _ h1
    obtain ⟨φ2, d2, e2, ev2⟩ := hF.isLocallyDiffeomorphGraph _ _ h2
    obtain ⟨φ3, d3, e3, ev3⟩ := hR.isLocallyDiffeomorphGraph _ _ h3
    have t1 : Tendsto φ1 (𝓝 a.2) (𝓝 a'.2) := by
      have := (continuousAt_of_isSmoothLocalDiffeomorphAt d1).tendsto
      rwa [e1] at this
    have t2 : Tendsto φ2 (𝓝 a'.2) (𝓝 b'.2) := by
      have := (continuousAt_of_isSmoothLocalDiffeomorphAt d2).tendsto
      rwa [e2] at this
    refine ⟨φ3 ∘ φ2 ∘ φ1, ?_, ?_, ?_⟩
    · have d2' : IsSmoothLocalDiffeomorphAt φ2 (φ1 a.2) := by rw [e1]; exact d2
      have d12 : IsSmoothLocalDiffeomorphAt (φ2 ∘ φ1) a.2 := (d1 : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ φ1 a.2).comp (hg := d2')
      have d3' : IsSmoothLocalDiffeomorphAt φ3 ((φ2 ∘ φ1) a.2) := by
        simp only [Function.comp_apply, e1, e2]; exact d3
      exact (d12 : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ (φ2 ∘ φ1) a.2).comp (hg := d3')
    · simp only [Function.comp_apply, e1, e2, e3]
    · filter_upwards [ev1, t1.eventually ev2, t1.eventually (t2.eventually ev3)]
        with u hu1 hu2 hu3
      exact Or.inr ⟨(a'.1, φ1 u), (b'.1, φ2 (φ1 u)), hu1, hu2, hu3⟩

lemma exists_nhds_eq_of_foldedRel_self (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) : ∀ i, ∀ u ∈ U i,
    ∃ W ∈ 𝓝 u, ∀ v ∈ W, ∀ v' ∈ W, FoldedRel R Φ (i, v) (i, v') → v = v' := by
  intro i u hu
  obtain ⟨W0, hW0, hfree⟩ := hR.locally_free i u hu
  by_cases hl : h (i, u) < 1
  · obtain ⟨phi, a0, b0, hra, hΦ, hc, hpu, hev⟩ := exists_continuous_partner_of_height_lt_one hR hF hu hl
    have hnr : ¬ R (i, u) b0 := fun hr => hF.not_rel_of_fold _ _ hΦ (hR.trans _ _ _ (hR.symm _ _ hra) hr)
    have hb0 := (hF.mem_height_of_fold _ _ hΦ).2.1
    obtain ⟨W, hW, W', hW', hcl⟩ := hR.eventually_not_rel_of_not_rel i b0.1 u hu b0.2 hb0 hnr
    have hW'' : phi ⁻¹' W' ∈ 𝓝 u := hc.preimage_mem_nhds (by rw [hpu]; exact hW')
    refine ⟨W0 ∩ W ∩ phi ⁻¹' W' ∩ _, inter_mem (inter_mem (inter_mem hW0 hW) hW'') hev, ?_⟩
    rintro v ⟨⟨⟨hv0, -⟩, hvW'⟩, hvP⟩ v' ⟨⟨⟨hv0', hvW2⟩, -⟩, -⟩ (hr | hs)
    · exact hfree v hv0 v' hv0' hr
    · exact absurd (hvP _ hs) (hcl v' hvW2 (phi v) hvW')
  · replace hl := not_lt.mp hl
    obtain ⟨W, hW, W', hW', hpos⟩ := exists_nhds_height_add_pos_of_pos hR hF hu hu (by linarith)
    refine ⟨W0 ∩ W ∩ W', inter_mem (inter_mem hW0 hW) hW', ?_⟩
    rintro v ⟨⟨hv0, hvW⟩, -⟩ v' ⟨⟨hv0', -⟩, hv'W'⟩ (hr | hs)
    · exact hfree v hv0 v' hv0' hr
    · have := height_add_eq_zero_of_rel_fold_rel hF hs
      have := hpos v hvW v' hv'W'
      linarith

lemma exists_nhds_not_foldedRel_of_not (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) : ∀ i j, ∀ u ∈ U i, ∀ v ∈ U j,
    ¬ FoldedRel R Φ (i, u) (j, v) →
    ∃ W ∈ 𝓝 u, ∃ W' ∈ 𝓝 v, ∀ u' ∈ W, ∀ v' ∈ W', ¬ FoldedRel R Φ (i, u') (j, v') := by
  intro i j u hu v hv hn
  have hnR : ¬ R (i, u) (j, v) := fun hr => hn (Or.inl hr)
  obtain ⟨W1, hW1, W1', hW1', hc1⟩ := hR.eventually_not_rel_of_not_rel i j u hu v hv hnR
  by_cases hl : h (i, u) < 1
  · obtain ⟨phi, a0, b0, hra, hΦ, hc, hpu, hev⟩ := exists_continuous_partner_of_height_lt_one hR hF hu hl
    have hnr : ¬ R (j, v) b0 := fun hr => hn (Or.inr ⟨a0, b0, hra, hΦ, hR.symm _ _ hr⟩)
    have hb0 := (hF.mem_height_of_fold _ _ hΦ).2.1
    obtain ⟨W2, hW2, W2', hW2', hc2⟩ := hR.eventually_not_rel_of_not_rel j b0.1 v hv b0.2 hb0 hnr
    have hW'' : phi ⁻¹' W2' ∈ 𝓝 u := hc.preimage_mem_nhds (by rw [hpu]; exact hW2')
    refine ⟨W1 ∩ phi ⁻¹' W2' ∩ _, inter_mem (inter_mem hW1 hW'') hev, W1' ∩ W2,
      inter_mem hW1' hW2, ?_⟩
    rintro u' ⟨⟨hu1, hu2⟩, hP⟩ v' ⟨hv1, hv2⟩ (hr | hs)
    · exact hc1 u' hu1 v' hv1 hr
    · exact hc2 v' hv2 (phi u') hu2 (hP _ hs)
  · replace hl := not_lt.mp hl
    have hg := hF.neg_one_lt_height j v hv
    obtain ⟨W, hW, W', hW', hpos⟩ := exists_nhds_height_add_pos_of_pos hR hF hu hv (by linarith)
    refine ⟨W1 ∩ W, inter_mem hW1 hW, W1' ∩ W', inter_mem hW1' hW', ?_⟩
    rintro u' ⟨hu1, hu2⟩ v' ⟨hv1, hv2⟩ (hr | hs)
    · exact hc1 u' hu1 v' hv1 hr
    · have := height_add_eq_zero_of_rel_fold_rel hF hs
      have := hpos u' hu2 v' hv2
      linarith

theorem isEtaleEquivalence_foldedRel (hR : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) : IsEtaleEquivalence U (FoldedRel R Φ) where
  isOpen := hR.isOpen
  mem_of_rel := by
    rintro a b (hr | ⟨a', b', h1, -, h3⟩)
    · exact hR.mem_of_rel _ _ hr
    · exact ⟨(hR.mem_of_rel _ _ h1).1, (hR.mem_of_rel _ _ h3).2⟩
  refl_of_mem := fun i u hu => Or.inl (hR.refl_of_mem i u hu)
  symm := foldedRel_symm hR hF
  trans := foldedRel_trans hR hF
  isLocallyDiffeomorphGraph := isLocallyDiffeomorphGraph_foldedRel hR hF
  locally_free := exists_nhds_eq_of_foldedRel_self hR hF
  eventually_not_rel_of_not_rel := exists_nhds_not_foldedRel_of_not hR hF

end FoldedRelation

theorem etalePreservedByFolding : EtalePreservedByFolding :=
  ⟨fun ι U hU => FoldedRelation.isEtaleEquivalence_identityRel ι U hU,
    fun _ _ _ _ _ hR hF => FoldedRelation.isEtaleEquivalence_foldedRel hR hF⟩

instance instFactEtalePreservedByFolding : Fact EtalePreservedByFolding := ⟨etalePreservedByFolding⟩

end FourManifoldQuotient
