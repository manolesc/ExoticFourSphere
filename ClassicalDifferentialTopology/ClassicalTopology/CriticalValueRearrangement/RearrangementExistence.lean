import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.Rearrangement
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldExistence
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorInclusionSmoothness
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

universe u

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

theorem exists_rearrangement_eq_strictMono_comp (ξ : C.GradientLikeInteriorVectorField T.toFun) {p q : C.total} (hp : p ∈ T.criticalSet)
    (hq : q ∈ T.criticalSet) (hpq : p ≠ q) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < 1)
    (hpv : T.toFun p ∈ Ioo a₀ b₀) (hqv : T.toFun q ∈ Ioo a₀ b₀)
    (honly : ∀ z ∈ T.criticalSet, T.toFun z ∈ Ioo a₀ b₀ → z = p ∨ z = q)
    (hKpq : NoConnectingTrajectory ξ.vectorField ⟨p, T.criticalSet_subset_interior hp⟩ ⟨q, T.criticalSet_subset_interior hq⟩)
    (hKqp : NoConnectingTrajectory ξ.vectorField ⟨q, T.criticalSet_subset_interior hq⟩ ⟨p, T.criticalSet_subset_interior hp⟩)
    {a a' : ℝ} (ha : a ∈ Ioo a₀ b₀) (ha' : a' ∈ Ioo a₀ b₀) (haa' : a ≠ a') :
    ∃ T' : C.NondegenerateHeightFunction, T'.criticalSet = T.criticalSet ∧ T'.toFun p = a ∧ T'.toFun q = a' ∧
      (∀ z ∈ T.criticalSet, z ≠ p → z ≠ q → T'.toFun z = T.toFun z) ∧
      (∀ x, T.toFun x ∉ Ioo a₀ b₀ → T'.toFun x = T.toFun x) ∧
      (∀ z ∈ T.criticalSet, ∃ c : ℝ, T'.toFun =ᶠ[𝓝 z] fun x => T.toFun x + c) ∧
      (∀ z (hz : z ∈ T.criticalSet) (hz' : z ∈ T'.criticalSet), T'.index z hz' = T.index z hz) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) (T'.toFun ∘ Subtype.val) ξ.vectorField ∧
      (∀ x c, c ≤ a₀ → (T.toFun x ≤ c ↔ T'.toFun x ≤ c)) ∧
      (∀ x : C.total, ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ s, s ≤ a₀ → g s = s) ∧ (∀ s, b₀ ≤ s → g s = s) ∧ T'.toFun x = g (T.toFun x)) := by
  set M := ManifoldInterior n C.total
  set F : M → ℝ := T.toFun ∘ Subtype.val with hF_def
  have hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F := T.contMDiff_comp_val
  let p' : M := ⟨p, T.criticalSet_subset_interior hp⟩
  let q' : M := ⟨q, T.criticalSet_subset_interior hq⟩
  have hp' : IsCriticalPoint (𝓡 (n + 1)) F p' := (T.isCriticalPoint_comp_val_iff_mem_criticalSet p').2 hp
  have hq' : IsCriticalPoint (𝓡 (n + 1)) F q' := (T.isCriticalPoint_comp_val_iff_mem_criticalSet q').2 hq
  have hne : F p' ≠ F q' := fun h => hpq (T.injOn_criticalPoints hp hq h)
  have hK : IsCompact (F ⁻¹' Icc a₀ b₀) :=
    isCompact_preimage_comp_interior_val_Icc T.contMDiff.continuous T.toFun_eq_zero_or_eq_one_of_mem_boundary ha₀ hb₀
  have honly' : ∀ z : M, IsCriticalPoint (𝓡 (n + 1)) F z → F z ∈ Ioo a₀ b₀ → z = p' ∨ z = q' := by
    intro z hz hzv
    rcases honly z ((T.isCriticalPoint_comp_val_iff_mem_criticalSet z).1 hz) hzv with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  obtain ⟨G, hGs, hGp, hGq, ⟨η, hη, hGg⟩, hGcrit, hGloc, hGgl⟩ :=
    CriticalValueRearrangement.exists_rearrangement hF ξ.contMDiff_vectorField ξ.isGradientLike hK hp' hq' hpv hqv hne honly'
      hKpq hKqp ha ha'
  have hL : 0 < a₀ + η := by linarith
  have hR : b₀ - η < 1 := by linarith
  classical
  let f' : C.total → ℝ := fun x => if hx : x ∈ (𝓡∂ (n + 1)).interior C.total then G ⟨x, hx⟩ else T.toFun x
  have hf'val : f' ∘ Subtype.val = G := by
    ext x; simp only [f', comp_apply, dif_pos x.2]
  have hf'G : ∀ x : M, f' x = G x := fun x => congr_fun hf'val x
  have hdescr : ∀ x : C.total, ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ s, s ≤ a₀ + η → g s = s) ∧
      (∀ s, b₀ - η ≤ s → g s = s) ∧ f' x = g (T.toFun x) := by
    intro x
    by_cases hx : x ∈ (𝓡∂ (n + 1)).interior C.total
    · obtain ⟨g, hg, hgL, hgR, hGx⟩ := hGg ⟨x, hx⟩
      exact ⟨g, hg, hgL, hgR, by rw [hf'G ⟨x, hx⟩, hGx]; rfl⟩
    · exact ⟨id, strictMono_id, fun _ _ => rfl, fun _ _ => rfl, by simp only [f', dif_neg hx]; rfl⟩
  have hf'eq : ∀ x, T.toFun x ∉ Ioo (a₀ + η) (b₀ - η) → f' x = T.toFun x := by
    intro x hx
    obtain ⟨g, -, hgL, hgR, hx'⟩ := hdescr x
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h | h
    · rw [hx', hgL _ h]
    · rw [hx', hgR _ h]
  have hUopen : IsOpen {x : C.total | T.toFun x < a₀ + η ∨ b₀ - η < T.toFun x} :=
    (isOpen_lt T.contMDiff.continuous continuous_const).union (isOpen_lt continuous_const T.contMDiff.continuous)
  have hf'eqU : ∀ x ∈ {x : C.total | T.toFun x < a₀ + η ∨ b₀ - η < T.toFun x}, f' x = T.toFun x := fun x hx =>
    hf'eq x (fun h => by rcases hx with hx | hx <;> [exact (not_lt.2 h.1.le) hx; exact (not_lt.2 h.2.le) hx])
  have hbdU : (𝓡∂ (n + 1)).boundary C.total ⊆ {x : C.total | T.toFun x < a₀ + η ∨ b₀ - η < T.toFun x} := by
    intro x hx
    rcases T.toFun_eq_zero_or_eq_one_of_mem_boundary x hx with h | h
    · left; rw [h]; exact hL
    · right; rw [h]; exact hR
  have hf'nhds : f' =ᶠ[𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total)] T.toFun :=
    Filter.mem_of_superset (hUopen.mem_nhdsSet.2 hbdU) hf'eqU
  have hf'loc : ∀ x ∈ {x : C.total | T.toFun x < a₀ + η ∨ b₀ - η < T.toFun x}, f' =ᶠ[𝓝 x] T.toFun := fun x hx =>
    Filter.mem_of_superset (hUopen.mem_nhds hx) hf'eqU
  have hf's : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f' :=
    contMDiff_of_comp_interiorVal_of_eventuallyEq T.contMDiff hf'nhds (by rw [hf'val]; exact hGs)
  have hcritW : ∀ x : C.total, IsCriticalPoint (𝓡∂ (n + 1)) f' x ↔ IsCriticalPoint (𝓡∂ (n + 1)) T.toFun x := by
    intro x
    by_cases hx : x ∈ (𝓡∂ (n + 1)).interior C.total
    · have h1 := isCriticalPoint_comp_interior_val_iff (g := f') ⟨x, hx⟩ ((hf's x).mdifferentiableAt (by simp))
      have h2 := T.isCriticalPoint_comp_val_iff_mem_criticalSet ⟨x, hx⟩
      rw [hf'val] at h1
      rw [IsCriticalPoint, IsCriticalPoint]
      exact h1.symm.trans ((hGcrit ⟨x, hx⟩).trans h2)
    · have hxb : x ∈ (𝓡∂ (n + 1)).boundary C.total := by
        rw [← ModelWithCorners.compl_interior]; exact hx
      unfold IsCriticalPoint
      rw [(hf'loc x (hbdU hxb)).mfderiv_eq]
  refine ⟨⟨f', hf's, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg, hgL, hgR, hx⟩ := hdescr x
    rw [hx]; exact apply_mem_unitInterval_of_eqOn hL hR hgL hgR hg (T.mem_Icc x)
  · ext x
    obtain ⟨g, hg, hgL, -, hx⟩ := hdescr x
    rw [mem_preimage, mem_singleton_iff, hx, apply_eq_zero_iff_of_eqOn_Iic hL hgL hg, ← mem_singleton_iff, ← mem_preimage,
      T.preimage_zero]
  · ext x
    obtain ⟨g, hg, -, hgR, hx⟩ := hdescr x
    rw [mem_preimage, mem_singleton_iff, hx, apply_eq_one_iff_of_eqOn_Ici hR hgR hg, ← mem_singleton_iff, ← mem_preimage,
      T.preimage_one]
  · intro z hz v hv
    have hzb : z ∈ (𝓡∂ (n + 1)).boundary C.total := C.range_union_range_eq_boundary ▸ Or.inl hz
    rw [directionalDeriv_congr_of_eventuallyEq (hf'loc z (hbdU hzb))]
    exact T.directionalDeriv_pos_of_normalCoord_pos z hz v hv
  · intro z hz v hv
    have hzb : z ∈ (𝓡∂ (n + 1)).boundary C.total := C.range_union_range_eq_boundary ▸ Or.inr hz
    rw [directionalDeriv_congr_of_eventuallyEq (hf'loc z (hbdU hzb))]
    exact T.directionalDeriv_neg_of_normalCoord_pos z hz v hv
  · have h1 : ∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), z ∈ {x : C.total | T.toFun x < a₀ + η ∨ b₀ - η < T.toFun x} :=
      hUopen.mem_nhdsSet.2 hbdU
    filter_upwards [T.eventually_mfderiv_ne_zero_nhdsSet_boundary, h1] with z hz hzU
    rwa [(hf'loc z hzU).mfderiv_eq]
  · intro x hx
    exact T.mem_interior_of_isCriticalPoint x ((hcritW x).1 hx)
  · intro x hx
    rw [hf'val] at hx ⊢
    have hxF : IsCriticalPoint (𝓡 (n + 1)) F x := (hGcrit x).1 hx
    obtain ⟨c, hc⟩ := hGloc x hxF
    rw [secondDeriv_congr_add_const hc]
    exact T.hasNondegenerateCriticalPoints x hxF
  · intro x hx y hy hxy
    simp only [mem_setOf_eq] at hx hy
    rw [hcritW] at hx hy
    have hval : ∀ z, IsCriticalPoint (𝓡∂ (n + 1)) T.toFun z →
        (z = p ∧ f' z = a) ∨ (z = q ∧ f' z = a') ∨ (z ≠ p ∧ z ≠ q ∧ f' z = T.toFun z ∧ T.toFun z ∉ Ioo a₀ b₀) := by
      intro z hz
      by_cases hzp : z = p
      · left; refine ⟨hzp, ?_⟩; subst hzp; rw [hf'G p']; exact hGp
      by_cases hzq : z = q
      · right; left; refine ⟨hzq, ?_⟩; subst hzq; rw [hf'G q']; exact hGq
      right; right
      have hzv : T.toFun z ∉ Ioo a₀ b₀ := fun h => by
        rcases honly z hz h with h' | h'
        · exact hzp h'
        · exact hzq h'
      refine ⟨hzp, hzq, hf'eq z (fun h => hzv ⟨by linarith [h.1], by linarith [h.2]⟩), hzv⟩
    rcases hval x hx with ⟨rfl, hxa⟩ | ⟨rfl, hxa⟩ | ⟨hxp, hxq, hxe, hxv⟩ <;>
      rcases hval y hy with ⟨rfl, hya⟩ | ⟨rfl, hya⟩ | ⟨hyp, hyq, hye, hyv⟩
    · rfl
    · exact absurd (hxa.symm.trans (hxy.trans hya)) haa'
    · exact absurd (show T.toFun y ∈ Ioo a₀ b₀ by rw [← hye, ← hxy, hxa]; exact ha) hyv
    · exact absurd (hya.symm.trans (hxy.symm.trans hxa)) haa'
    · rfl
    · exact absurd (show T.toFun y ∈ Ioo a₀ b₀ by rw [← hye, ← hxy, hxa]; exact ha') hyv
    · exact absurd (show T.toFun x ∈ Ioo a₀ b₀ by rw [← hxe, hxy, hya]; exact ha) hxv
    · exact absurd (show T.toFun x ∈ Ioo a₀ b₀ by rw [← hxe, hxy, hya]; exact ha') hxv
    · exact T.injOn_criticalPoints hx hy (by rw [← hxe, ← hye]; exact hxy)
  · ext x; exact hcritW x
  · show f' p = a
    rw [hf'G p']; exact hGp
  · show f' q = a'
    rw [hf'G q']; exact hGq
  · intro z hz hzp hzq
    refine hf'eq z fun h => ?_
    rcases honly z hz ⟨by linarith [h.1], by linarith [h.2]⟩ with h' | h'
    · exact hzp h'
    · exact hzq h'
  · intro x hx
    exact hf'eq x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro z hz
    have hz' : IsCriticalPoint (𝓡 (n + 1)) F ⟨z, T.criticalSet_subset_interior hz⟩ :=
      (T.isCriticalPoint_comp_val_iff_mem_criticalSet _).2 hz
    obtain ⟨c, hc⟩ := hGloc _ hz'
    refine ⟨c, ?_⟩
    have h1 : ∀ᶠ y : M in 𝓝 ⟨z, T.criticalSet_subset_interior hz⟩, f' y = T.toFun y + c := by
      filter_upwards [hc] with y hy; rw [hf'G y, hy]; rfl
    have h2 := (isOpenEmbedding_interior_val (n := n) (W := C.total)).map_nhds_eq ⟨z, T.criticalSet_subset_interior hz⟩
    rw [Filter.EventuallyEq, ← show (⟨z, T.criticalSet_subset_interior hz⟩ : M).val = z from rfl, ← h2,
      Filter.eventually_map]
    exact h1
  · intro z hz hz'
    have hzF : IsCriticalPoint (𝓡 (n + 1)) F ⟨z, T.criticalSet_subset_interior hz⟩ :=
      (T.isCriticalPoint_comp_val_iff_mem_criticalSet _).2 hz
    obtain ⟨c, hc⟩ := hGloc _ hzF
    have hc' : (f' ∘ Subtype.val) =ᶠ[𝓝 (⟨z, T.criticalSet_subset_interior hz⟩ : M)] fun x => F x + c := by
      rw [hf'val]; exact hc
    exact congrArg negativeIndex (secondDeriv_congr_add_const hc')
  · show IsGradientAdaptedField (𝓡 (n + 1)) (f' ∘ Subtype.val) ξ.vectorField
    rw [hf'val]; exact hGgl
  · intro x c hc
    obtain ⟨g, hg, hgL, -, hx⟩ := hdescr x
    show T.toFun x ≤ c ↔ f' x ≤ c
    rw [hx]
    by_cases h : T.toFun x ≤ a₀ + η
    · rw [hgL _ h]
    · push Not at h
      have h1 : a₀ + η < g (T.toFun x) := by rw [← hgL (a₀ + η) le_rfl]; exact hg h
      constructor
      · intro h2; linarith
      · intro h2; linarith
  · intro x
    obtain ⟨g, hg, hgL, hgR, hx⟩ := hdescr x
    exact ⟨g, hg, fun s hs => hgL s (by linarith), fun s hs => hgR s (by linarith), hx⟩

theorem exists_rearrangement (ξ : C.GradientLikeInteriorVectorField T.toFun) {p q : C.total} (hp : p ∈ T.criticalSet)
    (hq : q ∈ T.criticalSet) (hpq : p ≠ q) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < 1)
    (hpv : T.toFun p ∈ Ioo a₀ b₀) (hqv : T.toFun q ∈ Ioo a₀ b₀)
    (honly : ∀ z ∈ T.criticalSet, T.toFun z ∈ Ioo a₀ b₀ → z = p ∨ z = q)
    (hKpq : NoConnectingTrajectory ξ.vectorField ⟨p, T.criticalSet_subset_interior hp⟩ ⟨q, T.criticalSet_subset_interior hq⟩)
    (hKqp : NoConnectingTrajectory ξ.vectorField ⟨q, T.criticalSet_subset_interior hq⟩ ⟨p, T.criticalSet_subset_interior hp⟩)
    {a a' : ℝ} (ha : a ∈ Ioo a₀ b₀) (ha' : a' ∈ Ioo a₀ b₀) (haa' : a ≠ a') :
    ∃ T' : C.NondegenerateHeightFunction, T'.criticalSet = T.criticalSet ∧ T'.toFun p = a ∧ T'.toFun q = a' ∧
      (∀ z ∈ T.criticalSet, z ≠ p → z ≠ q → T'.toFun z = T.toFun z) ∧
      (∀ x, T.toFun x ∉ Ioo a₀ b₀ → T'.toFun x = T.toFun x) ∧
      (∀ z ∈ T.criticalSet, ∃ c : ℝ, T'.toFun =ᶠ[𝓝 z] fun x => T.toFun x + c) ∧
      (∀ z (hz : z ∈ T.criticalSet) (hz' : z ∈ T'.criticalSet), T'.index z hz' = T.index z hz) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) (T'.toFun ∘ Subtype.val) ξ.vectorField ∧
      (∀ x c, c ≤ a₀ → (T.toFun x ≤ c ↔ T'.toFun x ≤ c)) := by
  obtain ⟨T', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
    T.exists_rearrangement_eq_strictMono_comp ξ hp hq hpq ha₀ hb₀ hpv hqv honly hKpq hKqp ha ha' haa'
  exact ⟨T', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
