import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorInclusionDeriv
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HeightFunctionNearBoundary
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DistinctCriticalValues
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff InnerProductSpace
open Set Function Filter MeasureTheory

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma hasFDerivAt_add_mul_inner {A B : E → ℝ} {C : E → F} {A' B' : E →L[ℝ] ℝ} {C' : E →L[ℝ] F}
    {u : E} (hA : HasFDerivAt A A' u) (hB : HasFDerivAt B B' u) (hC : HasFDerivAt C C' u) (a : F) :
    HasFDerivAt (fun u => A u + B u * ⟪a, C u⟫_ℝ)
      (A' + (⟪a, C u⟫_ℝ • B' + B u • ((innerSL ℝ a).comp C'))) u := by
  have hi : HasFDerivAt (fun u => ⟪a, C u⟫_ℝ) ((innerSL ℝ a).comp C') u :=
    (innerSL ℝ a).hasFDerivAt.comp u hC
  have hm := hB.mul hi
  refine (hA.add hm).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp', comp_apply, innerSL_apply_apply]
  ring

theorem continuousOn_fderiv_writtenInChart_add_mul_inner {A B : M → ℝ} {C : M → F}
    (hA : ContMDiff I 𝓘(ℝ, ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ, ℝ) ∞ B) (hC : ContMDiff I 𝓘(ℝ, F) ∞ C)
    (q : M) :
    ContinuousOn (fun z : F × E => fderiv ℝ (writtenInChart I (fun x => A x + B x * ⟪z.1, C x⟫_ℝ) q) z.2)
      (univ ×ˢ (extChartAt I q).target) := by
  set T := (extChartAt I q).target
  have hT : IsOpen T := isOpen_extChartAt_target q
  have hA' := contDiffOn_comp_extChartAt_symm hA q
  have hB' := contDiffOn_comp_extChartAt_symm hB q
  have hC' := contDiffOn_comp_extChartAt_symm hC q
  let L : F × E → E →L[ℝ] ℝ := fun z =>
    fderiv ℝ (A ∘ (extChartAt I q).symm) z.2 +
      (⟪z.1, (C ∘ (extChartAt I q).symm) z.2⟫_ℝ • fderiv ℝ (B ∘ (extChartAt I q).symm) z.2 +
        (B ∘ (extChartAt I q).symm) z.2 • ((innerSL ℝ z.1).comp (fderiv ℝ (C ∘ (extChartAt I q).symm) z.2)))
  have hL : ∀ z ∈ univ ×ˢ T,
      fderiv ℝ (writtenInChart I (fun x => A x + B x * ⟪z.1, C x⟫_ℝ) q) z.2 = L z := by
    rintro ⟨a, u⟩ ⟨-, hu⟩
    have hdA := (hA'.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hu)
    have hdB := (hB'.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hu)
    have hdC := (hC'.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hu)
    exact (hasFDerivAt_add_mul_inner hdA.hasFDerivAt hdB.hasFDerivAt hdC.hasFDerivAt a).fderiv
  refine ContinuousOn.congr ?_ hL
  have cA : ContinuousOn (fun z : F × E => fderiv ℝ (A ∘ (extChartAt I q).symm) z.2) (univ ×ˢ T) :=
    (hA'.continuousOn_fderiv_of_isOpen hT (by simp)).comp continuousOn_snd fun z hz => hz.2
  have cB : ContinuousOn (fun z : F × E => fderiv ℝ (B ∘ (extChartAt I q).symm) z.2) (univ ×ˢ T) :=
    (hB'.continuousOn_fderiv_of_isOpen hT (by simp)).comp continuousOn_snd fun z hz => hz.2
  have cC : ContinuousOn (fun z : F × E => fderiv ℝ (C ∘ (extChartAt I q).symm) z.2) (univ ×ˢ T) :=
    (hC'.continuousOn_fderiv_of_isOpen hT (by simp)).comp continuousOn_snd fun z hz => hz.2
  have cB0 : ContinuousOn (fun z : F × E => (B ∘ (extChartAt I q).symm) z.2) (univ ×ˢ T) :=
    hB'.continuousOn.comp continuousOn_snd fun z hz => hz.2
  have cC0 : ContinuousOn (fun z : F × E => (C ∘ (extChartAt I q).symm) z.2) (univ ×ˢ T) :=
    hC'.continuousOn.comp continuousOn_snd fun z hz => hz.2
  have cinner : ContinuousOn (fun z : F × E => ⟪z.1, (C ∘ (extChartAt I q).symm) z.2⟫_ℝ) (univ ×ˢ T) :=
    (continuous_fst.continuousOn).inner cC0
  have ccomp : ContinuousOn (fun z : F × E =>
      (innerSL ℝ z.1).comp (fderiv ℝ (C ∘ (extChartAt I q).symm) z.2)) (univ ×ˢ T) :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).continuous₂.comp_continuousOn
      (((innerSL ℝ).continuous.comp continuous_fst).continuousOn.prodMk cC) :)
  exact cA.add ((cinner.smul cB).add (cB0.smul ccomp))

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f f₁ : M → ℝ} {x : M}

lemma writtenInChart_congr_eventuallyEq (h : f₁ =ᶠ[𝓝 x] f) :
    writtenInChart I f₁ x =ᶠ[𝓝 (extChartAt I x x)] writtenInChart I f x := by
  have : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)), f₁ y = f y := by
    rwa [extChartAt_to_inv]
  exact (continuousAt_extChartAt_symm x).eventually this

theorem isCriticalPoint_congr_eventuallyEq (h : f₁ =ᶠ[𝓝 x] f) :
    IsCriticalPoint I f₁ x ↔ IsCriticalPoint I f x := by
  rw [IsCriticalPoint, IsCriticalPoint, h.mfderiv_eq]

theorem secondDeriv_congr_eventuallyEq (h : f₁ =ᶠ[𝓝 x] f) : secondDeriv I f₁ x = secondDeriv I f x := by
  have h1 := (writtenInChart_congr_eventuallyEq (I := I) h).fderiv (𝕜 := ℝ)
  rw [secondDeriv_def, secondDeriv_def]
  change secondDerivInChart I f₁ x x = secondDerivInChart I f x x
  exact h1.fderiv_eq

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

universe u

variable {n : ℕ} (C : ManifoldTriad.{u} n)

theorem exists_nondegenerate_heightFunction :
    ∃ f : C.total → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      f ⁻¹' {0} = range C.incomingInclusion ∧ f ⁻¹' {1} = range C.outgoingInclusion ∧
      (∀ z ∈ range C.incomingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → 0 < directionalDeriv f z v) ∧
      (∀ z ∈ range C.outgoingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → directionalDeriv f z v < 0) ∧
      (∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0) ∧
      (∀ x, mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f x = 0 → x ∈ (𝓡∂ (n + 1)).interior C.total) ∧
      HasNondegenerateCriticalPoints (𝓡 (n + 1)) (f ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) := by
  classical
  obtain ⟨f₀, hf₀s, hf₀I, hf₀0, hf₀1, hdir0, hdir1, -, hnhds⟩ := C.exists_heightFunction_regular_nhds_boundary
  have hf₀d : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f₀ x :=
    fun x => (hf₀s x).mdifferentiableAt (by simp)
  obtain ⟨O, hO, hbO, hOcrit⟩ := mem_nhdsSet_iff_exists.1 hnhds
  set Bd := (𝓡∂ (n + 1)).boundary C.total with hBd
  have hBdc : IsClosed Bd := (𝓡∂ (n + 1)).isClosed_boundary (M := C.total) (n := ∞) (by simp)
  have hint : ∀ {x : C.total}, x ∉ Bd ↔ x ∈ (𝓡∂ (n + 1)).interior C.total := fun {x} => by
    rw [← ModelWithCorners.compl_boundary]; rfl
  set K := Oᶜ with hK
  have hKc : IsCompact K := hO.isClosed_compl.isCompact
  have hKBd : Disjoint Bd K := disjoint_compl_right.mono_left hbO
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1))
    (n := (⊤ : ℕ∞)) hBdc hKc.isClosed hKBd
  obtain ⟨V, hV, hBdV, hχV⟩ := mem_nhdsSet_iff_exists.1 hχ0
  obtain ⟨U, hU, hKU, hχU⟩ := mem_nhdsSet_iff_exists.1 hχ1
  set V' := V ∩ O with hV'
  have hV'o : IsOpen V' := hV.inter hO
  have hBdV' : Bd ⊆ V' := subset_inter hBdV hbO
  obtain ⟨N, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (n + 1)) (M := C.total)
  let g : EuclideanSpace ℝ (Fin N) → C.total → ℝ := fun a x => f₀ x + χ x * ⟪a, e x⟫_ℝ
  have hχs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  have hes : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e := he
  have hgs : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (g a) := fun a =>
    hf₀s.add (hχs.mul (contMDiff_inner_comp hes a))
  have hgd : ∀ a x, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (g a) x :=
    fun a x => (hgs a x).mdifferentiableAt (by simp)
  have hg0 : g 0 = f₀ := by funext x; simp [g]
  have hgV : ∀ a, ∀ z ∈ V, g a =ᶠ[𝓝 z] f₀ := fun a z hz => by
    filter_upwards [hV.mem_nhds hz] with x hx
    simp [g, show χ x = 0 from hχV hx]
  have hgV_mf : ∀ a, ∀ z ∈ V, mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (g a) z =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f₀ z := fun a z hz => (hgV a z hz).mfderiv_eq
  let h : EuclideanSpace ℝ (Fin N) → C.total → ℝ := fun a x => f₀ x + ⟪a, e x⟫_ℝ
  have hhs : ∀ a, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (h a) := fun a =>
    hf₀s.add (contMDiff_inner_comp hes a)
  have hgU : ∀ a, ∀ z ∈ U, g a =ᶠ[𝓝 z] h a := fun a z hz => by
    filter_upwards [hU.mem_nhds hz] with x hx
    simp [g, h, show χ x = 1 from hχU hx]
  have hι₀ : range C.incomingInclusion ⊆ Bd := fun x hx => by rw [hBd, ← C.range_union_range_eq_boundary]; exact Or.inl hx
  have hι₁ : range C.outgoingInclusion ⊆ Bd := fun x hx => by rw [hBd, ← C.range_union_range_eq_boundary]; exact Or.inr hx
  obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x, ‖e x‖ ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_univ.image he.continuous).isBounded.exists_norm_le
    exact ⟨max R 1, by positivity, fun x => (hR _ ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)⟩
  have hTs : tsupport χ ⊆ Vᶜ :=
    closure_minimal (fun x hx hxV => hx (hχV hxV)) hV.isClosed_compl
  have hnot_mem : ∀ x ∈ tsupport χ, x ∉ Bd := fun x hx hb => hTs hx (hBdV hb)
  have hf₀pos : ∀ x, x ∉ Bd → 0 < f₀ x ∧ f₀ x < 1 := by
    intro x hx
    have h0 : f₀ x ≠ 0 := fun h => hx (hι₀ (by rw [← hf₀0]; exact h))
    have h1 : f₀ x ≠ 1 := fun h => hx (hι₁ (by rw [← hf₀1]; exact h))
    exact ⟨lt_of_le_of_ne (hf₀I x).1 (Ne.symm h0), lt_of_le_of_ne (hf₀I x).2 h1⟩
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport χ, δ ≤ f₀ x ∧ f₀ x ≤ 1 - δ := by
    by_cases hT : (tsupport χ).Nonempty
    · have hc : ContinuousOn (fun x => min (f₀ x) (1 - f₀ x)) (tsupport χ) :=
        (hf₀s.continuous.min (continuous_const.sub hf₀s.continuous)).continuousOn
      obtain ⟨x₀, hx₀, hmin⟩ := (isClosed_tsupport χ).isCompact.exists_isMinOn hT hc
      have hp := hf₀pos x₀ (hnot_mem x₀ hx₀)
      refine ⟨min (f₀ x₀) (1 - f₀ x₀), lt_min hp.1 (by linarith [hp.2]), fun x hx => ?_⟩
      have hle : min (f₀ x₀) (1 - f₀ x₀) ≤ min (f₀ x) (1 - f₀ x) := hmin hx
      exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, fun x hx => (hT ⟨x, hx⟩).elim⟩
  have hpert : ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ < δ / R → ∀ x,
      |χ x * ⟪a, e x⟫_ℝ| < δ ∧ (x ∉ tsupport χ → χ x * ⟪a, e x⟫_ℝ = 0) := by
    intro a ha x
    refine ⟨?_, fun hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]⟩
    have hχx := hχ01 x
    calc |χ x * ⟪a, e x⟫_ℝ| = |χ x| * |⟪a, e x⟫_ℝ| := abs_mul _ _
      _ ≤ 1 * (‖a‖ * ‖e x‖) := mul_le_mul (by rw [abs_of_nonneg hχx.1]; exact hχx.2)
          (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ ‖a‖ * R := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _)
      _ < δ := by rwa [lt_div_iff₀ hRpos] at ha
  have hvals : ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ < δ / R →
      (∀ x, g a x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, g a x = 0 ↔ f₀ x = 0) ∧ (∀ x, g a x = 1 ↔ f₀ x = 1) := by
    intro a ha
    have key : ∀ x, (x ∈ tsupport χ → 0 < g a x ∧ g a x < 1) ∧ (x ∉ tsupport χ → g a x = f₀ x) := by
      intro x
      obtain ⟨h1, h2⟩ := hpert a ha x
      refine ⟨fun hx => ?_, fun hx => by simp only [g, h2 hx, add_zero]⟩
      obtain ⟨hl, hu⟩ := hδf x hx
      rw [abs_lt] at h1
      exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ tsupport χ
    · exact ⟨((key x).1 hx).1.le, ((key x).1 hx).2.le⟩
    · rw [(key x).2 hx]; exact hf₀I x
    · have h' := (key x).1 hx
      exact ⟨fun h => by linarith [h'.1], fun h => by linarith [(hδf x hx).1]⟩
    · rw [(key x).2 hx]
    · have h' := (key x).1 hx
      exact ⟨fun h => by linarith [h'.2], fun h => by linarith [(hδf x hx).2]⟩
    · rw [(key x).2 hx]
  set S : Set C.total := (U ∪ V')ᶜ with hS
  have hSc : IsCompact S := (hU.union hV'o).isClosed_compl.isCompact
  have hSO : S ⊆ O := fun x hx => by_contra fun hxO => hx (Or.inl (hKU hxO))
  have hSint : S ⊆ (𝓡∂ (n + 1)).interior C.total := fun x hx => hint.1 fun hb => hx (Or.inr (hBdV' hb))
  have hcompact_pre : ∀ T : Set C.total, IsCompact T → T ⊆ (𝓡∂ (n + 1)).interior C.total →
      IsCompact (Subtype.val ⁻¹' T : Set (ManifoldInterior n C.total)) := by
    intro T hT hTi
    rw [isOpenEmbedding_interior_val.isInducing.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hTi]
    exact hT
  have hSMc : IsCompact (Subtype.val ⁻¹' S : Set (ManifoldInterior n C.total)) := hcompact_pre S hSc hSint
  have hZ : IsClosed {z : EuclideanSpace ℝ (Fin N) × ManifoldInterior n C.total |
      IsCriticalPoint (𝓡 (n + 1)) (g z.1 ∘ Subtype.val) z.2} := by
    refine isClosed_setOf_isCriticalPoint_family (I := 𝓡 (n + 1)) (F := fun a => g a ∘ Subtype.val)
      (fun a => (contMDiff_comp_interior_val (hgs a)).of_le (by simp)) fun q => ?_
    exact continuousOn_fderiv_writtenInChart_add_mul_inner (I := 𝓡 (n + 1))
      (contMDiff_comp_interior_val hf₀s) (contMDiff_comp_interior_val hχs)
      (contMDiff_comp_interior_val hes) q
  have hZ0 : ({(0 : EuclideanSpace ℝ (Fin N))} : Set _) ×ˢ (Subtype.val ⁻¹' S : Set (ManifoldInterior n C.total)) ⊆
      {z : EuclideanSpace ℝ (Fin N) × ManifoldInterior n C.total |
        IsCriticalPoint (𝓡 (n + 1)) (g z.1 ∘ Subtype.val) z.2}ᶜ := by
    rintro ⟨a, x⟩ ⟨ha, hx⟩
    rw [mem_singleton_iff] at ha
    subst ha
    change ¬ IsCriticalPoint (𝓡 (n + 1)) (g 0 ∘ Subtype.val) x
    rw [hg0, isCriticalPoint_comp_interior_val_iff x (hf₀d _)]
    exact hOcrit (hSO hx)
  obtain ⟨A, B, hA, -, h0A, hSMB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hSMc hZ.isOpen_compl hZ0
  have h0A' : (0 : EuclideanSpace ℝ (Fin N)) ∈ A := h0A rfl
  have hnoS : ∀ a ∈ A, ∀ x : ManifoldInterior n C.total, (x : C.total) ∈ S →
      ¬ IsCriticalPoint (𝓡 (n + 1)) (g a ∘ Subtype.val) x :=
    fun a ha x hx hc => hAB (mk_mem_prod ha (hSMB hx)) hc
  have hT₂c : IsCompact (Subtype.val ⁻¹' V'ᶜ : Set (ManifoldInterior n C.total)) :=
    hcompact_pre _ hV'o.isClosed_compl.isCompact fun x hx => hint.1 fun hb => hx (hBdV' hb)
  obtain ⟨t, hT₂t⟩ := hT₂c.elim_finite_subcover (fun q : ManifoldInterior n C.total => (extChartAt (𝓡 (n + 1)) q).source)
    (fun q => isOpen_extChartAt_source q) fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hae : ∀ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), ∀ q ∈ t,
      ∀ u ∈ (extChartAt (𝓡 (n + 1)) q).target,
        fderiv ℝ (fun u => ((f₀ ∘ Subtype.val) ∘ (extChartAt (𝓡 (n + 1)) q).symm) u +
          ⟪a, ((e ∘ Subtype.val) ∘ (extChartAt (𝓡 (n + 1)) q).symm) u⟫_ℝ) u = 0 →
        IsNondegenerate (fderiv ℝ (fderiv ℝ (fun u =>
          ((f₀ ∘ Subtype.val) ∘ (extChartAt (𝓡 (n + 1)) q).symm) u +
            ⟪a, ((e ∘ Subtype.val) ∘ (extChartAt (𝓡 (n + 1)) q).symm) u⟫_ℝ)) u) := by
    refine (t.eventually_all).2 fun q _ => ?_
    refine ae_forall_isNondegenerate_add_inner_comp (isOpen_extChartAt_target q)
      ((contDiffOn_comp_extChartAt_symm (contMDiff_comp_interior_val hf₀s) q).of_le h2)
      ((contDiffOn_comp_extChartAt_symm (contMDiff_comp_interior_val hes) q).of_le h2)
      fun u hu => ?_
    have hx : (extChartAt (𝓡 (n + 1)) q).symm u ∈ (extChartAt (𝓡 (n + 1)) q).source :=
      (extChartAt _ q).map_target hu
    have hinj' : Injective (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (e ∘ Subtype.val)
        ((extChartAt (𝓡 (n + 1)) q).symm u)) := by
      rw [mfderiv_comp_interior_val _ ((hes _).mdifferentiableAt (by simp))]; exact hinj _
    have := injective_fderiv_comp_extChartAt_symm (I := 𝓡 (n + 1)) (p := q)
      (((contMDiff_comp_interior_val hes) _).of_le (by simp)) hinj' hx
    rwa [(extChartAt _ q).right_inv hu] at this
  set Good : Set (EuclideanSpace ℝ (Fin N)) := A ∩ Metric.ball 0 (δ / R) with hGood_def
  have hGood : IsOpen Good := hA.inter Metric.isOpen_ball
  have h0Good : (0 : EuclideanSpace ℝ (Fin N)) ∈ Good := ⟨h0A', Metric.mem_ball_self (div_pos hδ hRpos)⟩
  have hfreq : ∃ᵐ a ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), a ∈ Good :=
    frequently_ae_mem_iff.2 (hGood.measure_pos volume ⟨0, h0Good⟩).ne'
  obtain ⟨a, ⟨haA, haball⟩, haP⟩ := (hfreq.and_eventually hae).exists
  have ha : ‖a‖ < δ / R := mem_ball_zero_iff.1 haball
  obtain ⟨hIcc, h0iff, h1iff⟩ := hvals a ha
  refine ⟨g a, hgs a, hIcc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; rw [mem_preimage, mem_singleton_iff, h0iff, ← hf₀0]; rfl
  · ext x; rw [mem_preimage, mem_singleton_iff, h1iff, ← hf₀1]; rfl
  · intro z hz v hv
    rw [directionalDeriv_congr_of_eventuallyEq (hgV a z (hBdV (hι₀ hz)))]; exact hdir0 z hz v hv
  · intro z hz v hv
    rw [directionalDeriv_congr_of_eventuallyEq (hgV a z (hBdV (hι₁ hz)))]; exact hdir1 z hz v hv
  · filter_upwards [hV'o.mem_nhdsSet.2 hBdV'] with z hz
    rw [hgV_mf a z hz.1]; exact hOcrit hz.2
  · intro x hx
    refine hint.1 fun hb => ?_
    have hz := hBdV' hb
    exact hOcrit hz.2 (by rwa [hgV_mf a x hz.1] at hx)
  · intro x hcrit
    have hmf : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (g a) x.val = 0 :=
      (isCriticalPoint_comp_interior_val_iff x (hgd a _)).1 hcrit
    have hxV' : (x : C.total) ∉ V' := fun hz => hOcrit hz.2 (by rwa [hgV_mf a x hz.1] at hmf)
    have hxS : (x : C.total) ∉ S := fun hxS => hnoS a haA x hxS hcrit
    have hxU : (x : C.total) ∈ U := by
      by_contra hxU; exact hxS fun h' => h'.elim hxU hxV'
    have hloc : (g a ∘ Subtype.val) =ᶠ[𝓝 x] (h a ∘ Subtype.val) :=
      (hgU a x hxU).comp_tendsto continuous_subtype_val.continuousAt
    rw [secondDeriv_congr_eventuallyEq hloc]
    have hcrit' : IsCriticalPoint (𝓡 (n + 1)) (h a ∘ Subtype.val) x :=
      (isCriticalPoint_congr_eventuallyEq hloc).1 hcrit
    obtain ⟨q, hq, hxq⟩ : ∃ q ∈ t, x ∈ (extChartAt (𝓡 (n + 1)) q).source := by
      have := hT₂t (show x ∈ Subtype.val ⁻¹' V'ᶜ from hxV')
      simpa only [mem_iUnion, exists_prop] using this
    have hhs2 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 (h a ∘ Subtype.val) x :=
      ((contMDiff_comp_interior_val (hhs a)) x).of_le h2
    have hfd : fderiv ℝ (writtenInChart (𝓡 (n + 1)) (h a ∘ Subtype.val) q) (extChartAt (𝓡 (n + 1)) q x) = 0 :=
      (isCriticalPoint_iff_fderiv_writtenInChart_eq_zero (hhs2.of_le one_le_two) hxq).1 hcrit'
    have hnd := haP q hq (extChartAt _ q x) ((extChartAt _ q).map_source hxq) hfd
    exact (isNondegenerate_secondDeriv_iff_of_mem_source hhs2 hcrit' hxq).2 hnd

theorem exists_nondegenerate_heightFunction_injOn_critical :
    ∃ f : C.total → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      f ⁻¹' {0} = range C.incomingInclusion ∧ f ⁻¹' {1} = range C.outgoingInclusion ∧
      (∀ z ∈ range C.incomingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → 0 < directionalDeriv f z v) ∧
      (∀ z ∈ range C.outgoingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → directionalDeriv f z v < 0) ∧
      (∀ z ∈ (𝓡∂ (n + 1)).boundary C.total, mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0) ∧
      (∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0) ∧
      (∀ x, IsCriticalPoint (𝓡∂ (n + 1)) f x → x ∈ (𝓡∂ (n + 1)).interior C.total) ∧
      HasNondegenerateCriticalPoints (𝓡 (n + 1)) (f ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) ∧
      InjOn f {x | IsCriticalPoint (𝓡∂ (n + 1)) f x} := by
  classical
  obtain ⟨f, hfs, hfI, hf0, hf1, hdir0, hdir1, hnhds, -, hcritND⟩ :=
    C.exists_nondegenerate_heightFunction
  have hfd : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f x :=
    fun x => (hfs x).mdifferentiableAt (by simp)
  have hfM : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (f ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    contMDiff_comp_interior_val hfs
  have hfM1 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 1 (f ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    hfM.of_le ENat.LEInfty.out
  have hfC2 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 (f ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    hfM.of_le ENat.LEInfty.out
  set Bd := (𝓡∂ (n + 1)).boundary C.total with hBd
  have hBdc : IsClosed Bd := (𝓡∂ (n + 1)).isClosed_boundary (M := C.total) (n := ∞) (by simp)
  have hint : ∀ {x : C.total}, x ∉ Bd ↔ x ∈ (𝓡∂ (n + 1)).interior C.total := fun {x} => by
    rw [← ModelWithCorners.compl_boundary]; rfl
  have hι₀ : range C.incomingInclusion ⊆ Bd := fun x hx => by rw [hBd, ← C.range_union_range_eq_boundary]; exact Or.inl hx
  have hι₁ : range C.outgoingInclusion ⊆ Bd := fun x hx => by rw [hBd, ← C.range_union_range_eq_boundary]; exact Or.inr hx
  have hfpos : ∀ x, x ∉ Bd → 0 < f x ∧ f x < 1 := by
    intro x hx
    have h0 : f x ≠ 0 := fun h => hx (hι₀ (by rw [← hf0]; exact h))
    have h1 : f x ≠ 1 := fun h => hx (hι₁ (by rw [← hf1]; exact h))
    exact ⟨lt_of_le_of_ne (hfI x).1 (Ne.symm h0), lt_of_le_of_ne (hfI x).2 h1⟩
  have hcompact_pre : ∀ T : Set C.total, IsCompact T → T ⊆ (𝓡∂ (n + 1)).interior C.total →
      IsCompact (Subtype.val ⁻¹' T : Set (ManifoldInterior n C.total)) := by
    intro T hT hTi
    rw [isOpenEmbedding_interior_val.isInducing.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hTi]
    exact hT
  have hcritW : ∀ x : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) x ↔
      IsCriticalPoint (𝓡∂ (n + 1)) f x.val := fun x => isCriticalPoint_comp_interior_val_iff x (hfd _)
  obtain ⟨V', hV'o, hBdV', hV'reg⟩ := mem_nhdsSet_iff_exists.1 hnhds
  obtain ⟨V'', hV''o, hBdV'', hclV''⟩ :=
    hBdc.isCompact.exists_isOpen_closure_subset (hV'o.mem_nhdsSet.2 hBdV')
  set SW : Set C.total := {x | IsCriticalPoint (𝓡∂ (n + 1)) f x} with hSW
  have hSWV' : ∀ x ∈ SW, x ∉ V' := fun x hx hxV => hV'reg hxV hx
  have hSWint : SW ⊆ (𝓡∂ (n + 1)).interior C.total := fun x hx => hint.1 fun hb => hSWV' x hx (hBdV' hb)
  set S : Set (ManifoldInterior n C.total) := {x | IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) x} with hS_def
  have hSval : ∀ x : ManifoldInterior n C.total, x ∈ S ↔ (x : C.total) ∈ SW := hcritW
  have hSc : IsCompact S := by
    refine (hcompact_pre V'ᶜ hV'o.isClosed_compl.isCompact
      (fun x hx => hint.1 fun hb => hx (hBdV' hb))).of_isClosed_subset
      (isClosed_setOf_isCriticalPoint hfM1) fun x hx => hSWV' _ ((hSval x).1 hx)
  have hS : S.Finite := by
    obtain ⟨t, -, ht⟩ := hSc.elim_nhds_subcover (fun x => {y | IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) y → y = x})
      fun x hx => eventually_eq_of_isCriticalPoint_of_isNondegenerate hfC2 hx (hcritND x hx)
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    rw [Finset.mem_coe, hyx hy]; exact hxt
  have hSW : SW.Finite := by
    have : SW = Subtype.val '' S := by
      ext x; constructor
      · intro hx; exact ⟨⟨x, hSWint hx⟩, (hSval _).2 hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact (hSval y).1 hy
    rw [this]; exact hS.image _
  have hρ : ∀ p : C.total, p ∈ SW → ∃ ρ : C^∞⟮𝓡∂ (n + 1), C.total; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ ((SW \ {p}) ∪ closure V''), ρ x = 0) ∧ (∀ᶠ x in 𝓝 p, ρ x = 1) ∧
        ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := by
    intro p hp
    have hdisj : Disjoint ((SW \ {p}) ∪ closure V'') {p} := by
      rw [disjoint_singleton_right]
      rintro (h | h)
      · exact h.2 rfl
      · exact hSWV' p hp (hclV'' h)
    obtain ⟨ρ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1)) (n := ⊤)
      ((hSW.diff).isClosed.union isClosed_closure) isClosed_singleton hdisj
    exact ⟨ρ, h0, by rwa [nhdsSet_singleton] at h1, h01⟩
  have hρ' : ∀ p : C.total, ∃ ρ : C^∞⟮𝓡∂ (n + 1), C.total; 𝓘(ℝ), ℝ⟯, p ∈ SW →
      (∀ᶠ x in 𝓝ˢ ((SW \ {p}) ∪ closure V''), ρ x = 0) ∧ (∀ᶠ x in 𝓝 p, ρ x = 1) ∧
        ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := by
    intro p
    by_cases hp : p ∈ SW
    · obtain ⟨ρ, h⟩ := hρ p hp; exact ⟨ρ, fun _ => h⟩
    · exact ⟨⟨fun _ => 0, contMDiff_const⟩, fun h => (hp h).elim⟩
  choose ρ hρ using hρ'
  obtain ⟨w, hw⟩ : ∃ w : C.total → ℝ, SW.InjOn w := by
    haveI : Finite SW := hSW.to_subtype
    let eq := Finite.equivFin SW
    refine ⟨fun x => if h : x ∈ SW then ((eq ⟨x, h⟩ : ℕ) : ℝ) else 0, fun x hx y hy hxy => ?_⟩
    simp only [dif_pos hx, dif_pos hy, Nat.cast_inj] at hxy
    exact congrArg Subtype.val (eq.injective (Fin.ext hxy))
  set T := hSW.toFinset with hT
  set G : C.total → ℝ := fun x => ∑ p ∈ T, w p • ρ p x with hG_def
  have hG : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ G :=
    ContMDiff.sum fun p _ =>
      (contMDiff_const : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ fun _ : C.total => w p).smul (ρ p).contMDiff
  set F : ℝ → C.total → ℝ := fun c x => f x + c • G x with hF_def
  have hF : ∀ c, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (F c) := fun c =>
    hfs.add ((contMDiff_const : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ fun _ : C.total => c).smul hG)
  have hFd : ∀ c x, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (F c) x :=
    fun c x => (hF c x).mdifferentiableAt (by simp)
  have hFM : ∀ c, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (F c ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    fun c => contMDiff_comp_interior_val (hF c)
  have hFM1 : ∀ c, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 1 (F c ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    fun c => (hFM c).of_le ENat.LEInfty.out
  have hGM1 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 1 (G ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    (contMDiff_comp_interior_val hG).of_le ENat.LEInfty.out
  have hF0 : F 0 = f := by funext x; simp [hF_def]
  have hcritWF : ∀ c (x : ManifoldInterior n C.total), IsCriticalPoint (𝓡 (n + 1)) (F c ∘ Subtype.val) x ↔
      IsCriticalPoint (𝓡∂ (n + 1)) (F c) x.val := fun c x => isCriticalPoint_comp_interior_val_iff x (hFd c _)
  have hGV'' : ∀ x ∈ closure V'', G =ᶠ[𝓝 x] 0 := by
    intro x hx
    have : ∀ᶠ y in 𝓝 x, ∀ p ∈ T, ρ p y = 0 := by
      refine (eventually_all_finset T).2 fun p hp => ?_
      have hpS : p ∈ SW := hSW.mem_toFinset.1 hp
      exact ((hρ p hpS).1.filter_mono (nhds_le_nhdsSet (mem_union_right (SW \ {p}) hx)))
    filter_upwards [this] with y hy
    simp only [hG_def, Pi.zero_apply]
    exact Finset.sum_eq_zero fun p hp => by rw [hy p hp, smul_zero]
  have hFV'' : ∀ c, ∀ x ∈ closure V'', F c =ᶠ[𝓝 x] f := by
    intro c x hx
    filter_upwards [hGV'' x hx] with y hy
    simp [hF_def, hy]
  have hC : IsClosed {z : ℝ × ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (F z.1 ∘ Subtype.val) z.2} := by
    refine isClosed_setOf_isCriticalPoint_family hFM1 fun q => ?_
    have heq : ∀ z ∈ univ ×ˢ (extChartAt (𝓡 (n + 1)) q).target,
        fderiv ℝ (writtenInChart (𝓡 (n + 1)) (f ∘ Subtype.val) q) z.2 +
          z.1 • fderiv ℝ (writtenInChart (𝓡 (n + 1)) (G ∘ Subtype.val) q) z.2 =
        fderiv ℝ (writtenInChart (𝓡 (n + 1)) (F z.1 ∘ Subtype.val) q) z.2 := by
      rintro ⟨c, u⟩ ⟨-, hu⟩
      have hGu : DifferentiableAt ℝ (fun u => c • writtenInChart (𝓡 (n + 1)) (G ∘ Subtype.val) q u) u :=
        (differentiableAt_writtenInChart hGM1 hu).const_smul c
      change _ = fderiv ℝ (fun u => writtenInChart (𝓡 (n + 1)) (f ∘ Subtype.val) q u +
        c • writtenInChart (𝓡 (n + 1)) (G ∘ Subtype.val) q u) u
      rw [fderiv_fun_add (differentiableAt_writtenInChart hfM1 hu) hGu,
        fderiv_fun_const_smul (differentiableAt_writtenInChart hGM1 hu)]
    refine ContinuousOn.congr ?_ fun z hz => (heq z hz).symm
    exact ((continuousOn_fderiv_writtenInChart hfM1 q).comp continuousOn_snd fun z hz => hz.2).add
      (continuousOn_fst.smul ((continuousOn_fderiv_writtenInChart hGM1 q).comp continuousOn_snd
        fun z hz => hz.2))
  set A : C.total → Set C.total := fun p => {x | ρ p x = 1 ∧ ∀ p' ∈ T, p' ≠ p → ρ p' x = 0} with hA_def
  have hA : ∀ p ∈ SW, A p ∈ 𝓝 p := by
    intro p hp
    have h2 : ∀ᶠ x in 𝓝 p, ∀ p' ∈ T, p' ≠ p → ρ p' x = 0 := by
      refine (eventually_all_finset T).2 fun p' hp' => ?_
      by_cases hne : p' = p
      · exact Eventually.of_forall fun x h => absurd hne h
      · have hp'S : p' ∈ SW := hSW.mem_toFinset.1 hp'
        have hmem : p ∈ (SW \ {p'}) ∪ closure V'' := Or.inl ⟨hp, fun h => hne (mem_singleton_iff.1 h).symm⟩
        exact (((hρ p' hp'S).1).filter_mono (nhds_le_nhdsSet hmem)).mono fun x hx _ => hx
    exact (hρ p hp).2.1.and h2
  have hGA : ∀ p ∈ SW, ∀ x ∈ A p, G x = w p := by
    intro p hp x hx
    rw [hG_def]
    dsimp only
    rw [Finset.sum_eq_single p (fun p' hp' hne => by rw [hx.2 p' hp' hne, smul_zero])
      (fun h => (h (hSW.mem_toFinset.2 hp)).elim), hx.1, smul_eq_mul, mul_one]
  set N : Set C.total := ⋃ p ∈ SW, interior (A p) with hN_def
  have hNo : IsOpen N := isOpen_biUnion fun _ _ => isOpen_interior
  have hSN : SW ⊆ N := fun p hp => mem_biUnion hp (mem_interior_iff_mem_nhds.2 (hA p hp))
  have hFN : ∀ c, ∀ x ∈ N, ∃ p ∈ SW, F c =ᶠ[𝓝 x] fun y => f y + c • w p := by
    intro c x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    refine ⟨p, hp, ?_⟩
    filter_upwards [mem_of_superset (isOpen_interior.mem_nhds hxp) interior_subset] with y hy
    simp only [hF_def, hGA p hp y hy]
  set K₃ : Set C.total := (V'' ∪ N)ᶜ with hK₃
  have hK₃c : IsCompact (Subtype.val ⁻¹' K₃ : Set (ManifoldInterior n C.total)) :=
    hcompact_pre K₃ (hV''o.union hNo).isClosed_compl.isCompact
      fun x hx => hint.1 fun hb => hx (Or.inl (hBdV'' hb))
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ (Subtype.val ⁻¹' K₃ : Set (ManifoldInterior n C.total)),
      ¬ IsCriticalPoint (𝓡 (n + 1)) (F c ∘ Subtype.val) x := by
    refine hK₃c.eventually_forall_of_forall_eventually fun x hx => ?_
    have h0x : ((0 : ℝ), x) ∈
        {z : ℝ × ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (F z.1 ∘ Subtype.val) z.2}ᶜ := by
      intro h
      simp only [mem_setOf_eq, hF0] at h
      exact hx (Or.inr (hSN ((hSval x).1 h)))
    exact hC.isOpen_compl.mem_nhds h0x
  set Wsum : ℝ := ∑ p ∈ T, |w p| with hWsum
  have hWsum0 : 0 ≤ Wsum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGbound : ∀ x, |G x| ≤ Wsum := by
    intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hpS : p ∈ SW := hSW.mem_toFinset.1 hp
    have h01 := (hρ p hpS).2.2 x
    rw [smul_eq_mul, abs_mul, abs_of_nonneg h01.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h01.2
  set Tsupp : Set C.total := ⋃ p ∈ T, tsupport (ρ p) with hTsupp
  have hTsuppc : IsCompact Tsupp := T.isCompact_biUnion fun p _ => (isClosed_tsupport _).isCompact
  have hTsuppBd : ∀ x ∈ Tsupp, x ∉ Bd := by
    intro x hx hb
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    have hpS : p ∈ SW := hSW.mem_toFinset.1 (Finset.mem_coe.1 hp)
    obtain ⟨O, hO, hsubO, hO0⟩ := mem_nhdsSet_iff_exists.1 (hρ p hpS).1
    have : tsupport (ρ p) ⊆ Oᶜ :=
      closure_minimal (fun y hy hyO => hy (hO0 hyO)) hO.isClosed_compl
    exact this hxp (hsubO (Or.inr (subset_closure (hBdV'' hb))))
  have hGoff : ∀ x, x ∉ Tsupp → G x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun p hp => ?_
    have : x ∉ tsupport (ρ p) := fun h => hx (mem_iUnion₂.2 ⟨p, Finset.mem_coe.2 hp, h⟩)
    rw [image_eq_zero_of_notMem_tsupport this, smul_zero]
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Tsupp, δ ≤ f x ∧ f x ≤ 1 - δ := by
    by_cases hTn : Tsupp.Nonempty
    · have hc : ContinuousOn (fun x => min (f x) (1 - f x)) Tsupp :=
        (hfs.continuous.min (continuous_const.sub hfs.continuous)).continuousOn
      obtain ⟨x₀, hx₀, hmin⟩ := hTsuppc.exists_isMinOn hTn hc
      have hp := hfpos x₀ (hTsuppBd x₀ hx₀)
      refine ⟨min (f x₀) (1 - f x₀), lt_min hp.1 (by linarith [hp.2]), fun x hx => ?_⟩
      have hle : min (f x₀) (1 - f x₀) ≤ min (f x) (1 - f x) := hmin hx
      exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, fun x hx => (hTn ⟨x, hx⟩).elim⟩
  have hvals : ∀ c : ℝ, |c| * Wsum < δ →
      (∀ x, F c x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, F c x = 0 ↔ f x = 0) ∧ (∀ x, F c x = 1 ↔ f x = 1) := by
    intro c hc
    have hsmall' : ∀ x, |c • G x| < δ := fun x => by
      rw [smul_eq_mul, abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hGbound x) (abs_nonneg c)) hc
    have key : ∀ x, (x ∈ Tsupp → 0 < F c x ∧ F c x < 1) ∧ (x ∉ Tsupp → F c x = f x) := by
      intro x
      refine ⟨fun hx => ?_, fun hx => by simp only [hF_def, hGoff x hx, smul_zero, add_zero]⟩
      obtain ⟨hl, hu⟩ := hδf x hx
      have h1 := hsmall' x
      rw [abs_lt] at h1
      exact ⟨by simp only [hF_def]; linarith, by simp only [hF_def]; linarith⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ Tsupp
    · exact ⟨((key x).1 hx).1.le, ((key x).1 hx).2.le⟩
    · rw [(key x).2 hx]; exact hfI x
    · have h' := (key x).1 hx
      exact ⟨fun h => by linarith [h'.1], fun h => by linarith [(hδf x hx).1]⟩
    · rw [(key x).2 hx]
    · have h' := (key x).1 hx
      exact ⟨fun h => by linarith [h'.2], fun h => by linarith [(hδf x hx).2]⟩
    · rw [(key x).2 hx]
  set B : Set ℝ := {c | ∃ p ∈ SW, ∃ p' ∈ SW, p ≠ p' ∧ f p + c * w p = f p' + c * w p'} with hB_def
  have hB : B.Finite := by
    refine Set.Finite.subset
      (s := ⋃ p ∈ SW, ⋃ p' ∈ SW, {c : ℝ | p ≠ p' ∧ f p + c * w p = f p' + c * w p'})
      (hSW.biUnion fun p hp => hSW.biUnion fun p' hp' => Set.Subsingleton.finite ?_) ?_
    · rintro c₁ ⟨hne, h₁⟩ c₂ ⟨-, h₂⟩
      have hw' : w p - w p' ≠ 0 := sub_ne_zero.2 fun h => hne (hw hp hp' h)
      apply mul_right_cancel₀ hw'
      linear_combination h₁ - h₂
    · rintro c ⟨p, hp, p', hp', hc⟩
      exact mem_biUnion hp (mem_biUnion hp' hc)
  obtain ⟨c, hcK, hcδ, hcB⟩ : ∃ c : ℝ, (∀ x ∈ (Subtype.val ⁻¹' K₃ : Set (ManifoldInterior n C.total)),
      ¬ IsCriticalPoint (𝓡 (n + 1)) (F c ∘ Subtype.val) x) ∧ |c| * Wsum < δ ∧ c ∉ B := by
    have hδ' : ∀ᶠ c in 𝓝 (0 : ℝ), |c| * Wsum < δ := by
      have : Tendsto (fun c : ℝ => |c| * Wsum) (𝓝 0) (𝓝 (|0| * Wsum)) :=
        (continuous_abs.mul continuous_const).continuousAt
      rw [abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds hδ)
    have hinf : {c : ℝ | (∀ x ∈ (Subtype.val ⁻¹' K₃ : Set (ManifoldInterior n C.total)),
        ¬ IsCriticalPoint (𝓡 (n + 1)) (F c ∘ Subtype.val) x) ∧ |c| * Wsum < δ}.Infinite := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hsmall.and hδ')
      refine Set.Infinite.mono hball ?_
      rw [Real.ball_eq_Ioo]
      exact Ioo_infinite (by linarith)
    obtain ⟨c, hc⟩ := (hinf.diff hB).nonempty
    exact ⟨c, hc.1.1, hc.1.2, hc.2⟩
  obtain ⟨hIcc, h0iff, h1iff⟩ := hvals c hcδ
  have hcritM : ∀ x : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) (F c ∘ Subtype.val) x ↔
      IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) x := by
    intro x
    by_cases hxN : (x : C.total) ∈ N
    · obtain ⟨p, -, hFp⟩ := hFN c x hxN
      have hloc : (F c ∘ Subtype.val) =ᶠ[𝓝 x] fun y => (f ∘ Subtype.val) y + c • w p :=
        hFp.comp_tendsto continuous_subtype_val.continuousAt
      exact isCriticalPoint_congr_add_const ((hFM c x).mdifferentiableAt (by simp))
        ((hfM x).mdifferentiableAt (by simp)) hloc
    · by_cases hxV : (x : C.total) ∈ V''
      · have hloc : (F c ∘ Subtype.val) =ᶠ[𝓝 x] (f ∘ Subtype.val) :=
          (hFV'' c x (subset_closure hxV)).comp_tendsto continuous_subtype_val.continuousAt
        exact isCriticalPoint_congr_eventuallyEq hloc
      · have hxK : (x : C.total) ∈ K₃ := fun h => h.elim hxV hxN
        exact iff_of_false (hcK x hxK) fun h => hxN (hSN ((hSval x).1 h))
  have hhess : ∀ x : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) x →
      secondDeriv (𝓡 (n + 1)) (F c ∘ Subtype.val) x = secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) x := by
    intro x hx
    obtain ⟨p, -, hFp⟩ := hFN c x (hSN ((hSval x).1 hx))
    exact secondDeriv_congr_add_const (hFp.comp_tendsto continuous_subtype_val.continuousAt)
  have hFV''mf : ∀ z ∈ V'', mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (F c) z = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z :=
    fun z hz => (hFV'' c z (subset_closure hz)).mfderiv_eq
  have hcritint : ∀ x, IsCriticalPoint (𝓡∂ (n + 1)) (F c) x → x ∈ (𝓡∂ (n + 1)).interior C.total := by
    intro x hx
    refine hint.1 fun hb => ?_
    have hz := hBdV'' hb
    exact hV'reg (hclV'' (subset_closure hz)) (by rw [← hFV''mf x hz]; exact hx)
  have hcritSW : ∀ x, IsCriticalPoint (𝓡∂ (n + 1)) (F c) x → x ∈ SW := by
    intro x hx
    have hxi := hcritint x hx
    have := (hcritWF c ⟨x, hxi⟩).2 hx
    exact (hSval ⟨x, hxi⟩).1 ((hcritM _).1 this)
  refine ⟨F c, hF c, hIcc, ?_, ?_, ?_, ?_, ?_, ?_, hcritint, ?_, ?_⟩
  · ext x; rw [mem_preimage, mem_singleton_iff, h0iff, ← hf0]; rfl
  · ext x; rw [mem_preimage, mem_singleton_iff, h1iff, ← hf1]; rfl
  · intro z hz v hv
    rw [directionalDeriv_congr_of_eventuallyEq (hFV'' c z (subset_closure (hBdV'' (hι₀ hz))))]
    exact hdir0 z hz v hv
  · intro z hz v hv
    rw [directionalDeriv_congr_of_eventuallyEq (hFV'' c z (subset_closure (hBdV'' (hι₁ hz))))]
    exact hdir1 z hz v hv
  · intro z hz
    rw [hFV''mf z (hBdV'' hz)]; exact hV'reg (hBdV' hz)
  · filter_upwards [hV''o.mem_nhdsSet.2 hBdV''] with z hz
    rw [hFV''mf z hz]; exact hV'reg (hclV'' (subset_closure hz))
  · intro x hx
    rw [hhess x ((hcritM x).1 hx)]
    exact hcritND x ((hcritM x).1 hx)
  · intro p hp p' hp' hval
    have hpS : p ∈ SW := hcritSW p hp
    have hp'S : p' ∈ SW := hcritSW p' hp'
    by_contra hne
    refine hcB ⟨p, hpS, p', hp'S, hne, ?_⟩
    have hGp : G p = w p := hGA p hpS p (mem_of_mem_nhds (hA p hpS))
    have hGp' : G p' = w p' := hGA p' hp'S p' (mem_of_mem_nhds (hA p' hp'S))
    simpa [hF_def, hGp, hGp', smul_eq_mul] using hval

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
