import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NondegenerateHeightFunction
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.RelativeHomologyHomotopyInvariance
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentCompactPreimage

noncomputable section

open Set Function Metric CategoryTheory
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar CategoryTheory.Limits

universe v u

variable (Cat : Type u) [Category.{v} Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat)
  {n : ℕ} {C : ManifoldTriad.{0} n} (T : C.NondegenerateHeightFunction)

namespace NondegenerateHeightFunction

theorem exists_extend_deformation_bounded {u l : ℝ} (hl : 0 < l) (hu : u < 1) {eM : Set (ManifoldInterior n C.total)}
    (Hd : C(unitInterval × ↥(sublevelSet (T.toFun ∘ Subtype.val) u), ManifoldInterior n C.total))
    (hHd0 : ∀ y, Hd (0, y) = y.1) (hHdle : ∀ t y, T.toFun (Hd (t, y)) ≤ u)
    (hHd1 : ∀ y, Hd (1, y) ∈ sublevelSet (T.toFun ∘ Subtype.val) l ∪ eM)
    (hHdfix : ∀ t y, y.1 ∈ sublevelSet (T.toFun ∘ Subtype.val) l ∪ eM → Hd (t, y) = y.1) :
    ∃ K₂ : C(unitInterval × ↥(T.toFun ⁻¹' Iic u), C.total), (∀ y, K₂ (0, y) = y) ∧ (∀ t y, T.toFun (K₂ (t, y)) ≤ u) ∧
      (∀ y, K₂ (1, y) ∈ T.toFun ⁻¹' Iic l ∪ Subtype.val '' eM) ∧
      ∀ t, ∀ y : ↥(T.toFun ⁻¹' Iic u), (y : C.total) ∈ T.toFun ⁻¹' Iic l ∪ Subtype.val '' eM → K₂ (t, y) = y := by
  have hQle : ∀ y : ↥(T.toFun ⁻¹' Iic u), T.toFun y ≤ u := fun y => y.2
  have hdom : ∀ y : ↥(T.toFun ⁻¹' Iic u), ∀ hy : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total,
      (⟨y, hy⟩ : ManifoldInterior n C.total) ∈ sublevelSet (T.toFun ∘ Subtype.val) u := fun y hy => hQle y
  obtain ⟨K₂f, hK₂f_pos, hK₂f_neg⟩ : ∃ K₂f : unitInterval × ↥(T.toFun ⁻¹' Iic u) → C.total,
      (∀ (t : unitInterval) (y : ↥(T.toFun ⁻¹' Iic u)) (hq : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total),
        K₂f (t, y) = ((Hd (t, ⟨⟨y, hq⟩, hdom y hq⟩) : ManifoldInterior n C.total) : C.total)) ∧
      (∀ (t : unitInterval) (y : ↥(T.toFun ⁻¹' Iic u)), (y : C.total) ∉ (𝓡∂ (n + 1)).interior C.total →
        K₂f (t, y) = y) := by
    classical
    exact ⟨fun q => if hq : (q.2 : C.total) ∈ (𝓡∂ (n + 1)).interior C.total then
        ((Hd (q.1, ⟨⟨(q.2 : C.total), hq⟩, hdom q.2 hq⟩) : ManifoldInterior n C.total) : C.total) else (q.2 : C.total),
      fun t y hq => dif_pos hq, fun t y hq => dif_neg hq⟩
  have hbd0 : ∀ y : ↥(T.toFun ⁻¹' Iic u), (y : C.total) ∉ (𝓡∂ (n + 1)).interior C.total → T.toFun y = 0 := by
    intro y hq
    rcases T.toFun_eq_zero_or_eq_one_of_mem_boundary y (by rw [← ModelWithCorners.compl_interior, mem_compl_iff]; exact hq)
      with h0 | h1
    · exact h0
    · exfalso; linarith only [hQle y, h1, hu]
  have hK₂idS : ∀ (t : unitInterval) (y : ↥(T.toFun ⁻¹' Iic u)),
      (y : C.total) ∈ T.toFun ⁻¹' Iic l ∪ Subtype.val '' eM → K₂f (t, y) = y := by
    intro t y hy
    by_cases hq : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total
    · rw [hK₂f_pos t y hq]
      have hmem : (⟨(y : C.total), hq⟩ : ManifoldInterior n C.total) ∈ sublevelSet (T.toFun ∘ Subtype.val) l ∪ eM := by
        rcases hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨x, hx, hxy⟩ := hy
          have : (⟨(y : C.total), hq⟩ : ManifoldInterior n C.total) = x := Subtype.ext hxy.symm
          exact Or.inr (this ▸ hx)
      rw [hHdfix t _ hmem]
    · exact hK₂f_neg t y hq
  have hK₂c : Continuous K₂f := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, y₀⟩
    by_cases hq : (y₀ : C.total) ∈ (𝓡∂ (n + 1)).interior C.total
    · set O : Set (unitInterval × ↥(T.toFun ⁻¹' Iic u)) := {q | (q.2 : C.total) ∈ (𝓡∂ (n + 1)).interior C.total}
      have hOo : IsOpen O :=
        ((ManifoldBoundaryCollar.isOpen_manifoldInterior (W := C.total)).preimage continuous_subtype_val).preimage continuous_snd
      have hcont : ContinuousOn K₂f O := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hG : Continuous fun q : ↥O =>
            ((Hd (q.1.1, ⟨⟨q.1.2, q.2⟩, hdom q.1.2 q.2⟩) : ManifoldInterior n C.total) : C.total) := by
          refine continuous_subtype_val.comp (Hd.continuous.comp ?_)
          refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
          refine Continuous.subtype_mk ?_ _
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact hG.congr fun q => (hK₂f_pos q.1.1 q.1.2 q.2).symm
      exact hcont.continuousAt (hOo.mem_nhds hq)
    · set O : Set (unitInterval × ↥(T.toFun ⁻¹' Iic u)) := {q | T.toFun q.2 < l}
      have hOo : IsOpen O :=
        (isOpen_Iio.preimage (T.contMDiff.continuous.comp continuous_subtype_val)).preimage continuous_snd
      have hmem : (t₀, y₀) ∈ O := by show T.toFun y₀ < l; rw [hbd0 y₀ hq]; exact hl
      have hcont : ContinuousOn K₂f O :=
        (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq' =>
          hK₂idS q.1 q.2 (Or.inl (show T.toFun q.2 ≤ l from le_of_lt hq'))
      exact hcont.continuousAt (hOo.mem_nhds hmem)
  refine ⟨⟨K₂f, hK₂c⟩, fun y => ?_, fun t y => ?_, fun y => ?_, fun t y hy => hK₂idS t y hy⟩
  pick_goal 2
  · show T.toFun (K₂f (t, y)) ≤ u
    by_cases hq : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total
    · rw [hK₂f_pos t y hq]; exact hHdle t _
    · rw [hK₂f_neg t y hq]; exact hQle y
  · show K₂f (0, y) = y
    by_cases hq : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total
    · rw [hK₂f_pos 0 y hq, hHd0]
    · exact hK₂f_neg 0 y hq
  · show K₂f (1, y) ∈ _
    by_cases hq : (y : C.total) ∈ (𝓡∂ (n + 1)).interior C.total
    · rw [hK₂f_pos 1 y hq]
      rcases hHd1 ⟨⟨y, hq⟩, hdom y hq⟩ with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mem_image_of_mem _ h1)
    · rw [hK₂f_neg 1 y hq]
      left; show T.toFun y ≤ l; rw [hbd0 y hq]; exact hl.le

section

variable {X : Type} [TopologicalSpace X]

omit T in
def homotopyEquivOfStrongDeformationRetract {Z X' : Set X} (hZ : Z ⊆ X') (K : C(unitInterval × ↥X', X))
    (hK0 : ∀ y, K (0, y) = y) (hKX : ∀ t y, K (t, y) ∈ X') (hK1 : ∀ y, K (1, y) ∈ Z)
    (hKfix : ∀ t (y : ↥X'), (y : X) ∈ Z → K (t, y) = y) :
    { G : ContinuousMap.HomotopyEquiv ↥Z ↥X' // ∀ z, (G.toFun z : X) = z } := by
  refine ⟨{ toFun := ⟨Set.inclusion hZ, continuous_inclusion hZ⟩
            invFun := ⟨fun y => ⟨K (1, y), hK1 y⟩, (K.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
            left_inv := ?_
            right_inv := ?_ }, fun z => rfl⟩
  · refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
    ext z; exact (hKfix 1 ⟨z, hZ z.2⟩ z.2).symm
  · refine ⟨{ toFun := fun q => ⟨K (unitInterval.symm q.1, q.2), hKX _ _⟩
              continuous_toFun := (K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
                continuous_snd)).subtype_mk _
              map_zero_left := fun y => by ext; simp
              map_one_left := fun y => by ext; simp [hK0] }⟩

theorem relativeSingularHomology_crossing_criticalPoint {p : C.total} (hp : p ∈ T.criticalSet) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ x ∈ T.criticalSet, T.toFun x ∈ Icc (T.toFun p - ε) (T.toFun p + ε) → x = p) →
      ∀ k : ℕ, Nonempty (relativeSingularHomology Cat R
          (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (T.toFun p + ε))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (T.toFun p - ε)))) k ≅
        relativeSingularHomologyDisk Cat R (T.index p hp) k) := by
  classical
  set pM : ManifoldInterior n C.total := ⟨p, T.criticalSet_subset_interior hp⟩ with hpM
  have hpcrit : IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) pM := (T.isCriticalPoint_comp_val_iff_mem_criticalSet pM).2 hp
  have hH := T.hasNondegenerateCriticalPoints pM hpcrit
  have hc0 : 0 < T.toFun p := T.toFun_pos_of_mem_criticalSet hp
  have hc1 : T.toFun p < 1 := T.toFun_lt_one_of_mem_criticalSet hp
  obtain ⟨ε₀, hε₀, hcell⟩ := C.exists_cell_deformation_of_interior_isCriticalPoint T.contMDiff
    T.toFun_eq_zero_or_eq_one_of_mem_boundary (p := pM) hpcrit hH hc0 hc1
  refine ⟨min ε₀ (min (T.toFun p) (1 - T.toFun p) / 2), lt_min hε₀ (by
    have := lt_min hc0 (by linarith : 0 < 1 - T.toFun p); linarith), fun ε hε hle honly k => ?_⟩
  have hle₀ : ε ≤ ε₀ := hle.trans (min_le_left _ _)
  have hε2 : ε ≤ min (T.toFun p) (1 - T.toFun p) / 2 := hle.trans (min_le_right _ _)
  have hl : 0 < T.toFun p - ε := by have := min_le_left (T.toFun p) (1 - T.toFun p); linarith
  have hu : T.toFun p + ε < 1 := by have := min_le_right (T.toFun p) (1 - T.toFun p); linarith
  have honly' : ∀ x : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x →
      T.toFun x ∈ Icc (T.toFun pM - ε) (T.toFun pM + ε) → x = pM := fun x hx hfx =>
    Subtype.ext (honly x ((T.isCriticalPoint_comp_val_iff_mem_criticalSet x).1 hx) hfx)
  obtain ⟨eM, -, heMsub, ⟨χM, hχM⟩, Hd, hHd0, hHdle, hHd1, hHdfix⟩ := hcell ε hε hle₀ honly'
  have : CompactSpace ↥eM := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin (T.index p hp))) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact χM.symm.compactSpace
  have heM_cpt : IsCompact eM := isCompact_iff_compactSpace.2 inferInstance
  set e : Set C.total := Subtype.val '' eM with he
  have he_closed : IsClosed e := (heM_cpt.image continuous_subtype_val).isClosed
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ↥eM → ↥e, ∀ x, (ψ x : C.total) = x.1.1 :=
    ⟨fun x => ⟨x.1.1, mem_image_of_mem _ x.2⟩, fun _ => rfl⟩
  have hψbij : Bijective ψ := by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.ext ?_), fun y => ?_⟩
    · rw [← hψ x, ← hψ y, hxy]
    · obtain ⟨x, hx, hxy⟩ := y.2
      exact ⟨⟨x, hx⟩, Subtype.ext (by rw [hψ]; exact hxy)⟩
  have hψc : Continuous ψ := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ ψ) = fun x => x.1.1 := funext hψ
    rw [this]
    exact continuous_subtype_val.comp continuous_subtype_val
  set ψH : ↥eM ≃ₜ ↥e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψbij) hψc with hψH
  have hψH' : ∀ x : ↥e, ((ψH.symm x : ↥eM) : ManifoldInterior n C.total).1 = x := fun x => by
    have h1 : ((ψH (ψH.symm x) : ↥e) : C.total) = ((ψH.symm x : ↥eM) : ManifoldInterior n C.total).1 := hψ (ψH.symm x)
    rw [ψH.apply_symm_apply] at h1
    exact h1.symm
  have hχ' : ∀ x : ↥e, (x : C.total) ∈ T.toFun ⁻¹' Iic (T.toFun p - ε) ↔
      ((ψH.symm.trans χM) x).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (T.index p hp))) 1 := by
    intro x
    have h1 := hχM (ψH.symm x)
    rw [← hψH' x]
    exact h1
  obtain ⟨K₂, hK₂0, hK₂le, hK₂1, hK₂id⟩ := T.exists_extend_deformation_bounded (eM := eM) (u := T.toFun pM + ε) (l := T.toFun pM - ε)
    hl hu Hd hHd0 hHdle hHd1 hHdfix
  have hZsub : T.toFun ⁻¹' Iic (T.toFun p - ε) ∪ e ⊆ T.toFun ⁻¹' Iic (T.toFun p + ε) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · show T.toFun x ≤ T.toFun p + ε
      exact le_trans hx (by linarith)
    · exact heMsub hy
  have hK₂X : ∀ t y, K₂ (t, y) ∈ T.toFun ⁻¹' Iic (T.toFun p + ε) := fun t y => hK₂le t y
  have hA₀T : T.toFun ⁻¹' Iic (T.toFun p - ε) ⊆ T.toFun ⁻¹' Iic (T.toFun p + ε) := fun x hx => hZsub (Or.inl hx)
  obtain ⟨G, hG⟩ := homotopyEquivOfStrongDeformationRetract hZsub K₂ hK₂0 hK₂X hK₂1 hK₂id
  have hA₀c : IsClosed (T.toFun ⁻¹' Iic (T.toFun p - ε)) := isClosed_le T.contMDiff.continuous continuous_const
  let h : ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.ClosedCellAttachment ↥(T.toFun ⁻¹' Iic (T.toFun p - ε) ∪ e)
      (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (T.toFun p - ε))) (Subtype.val ⁻¹' e) (T.index p hp) :=
    (CWComplex.cellAttachmentOfUnion hA₀c he_closed (ψH.symm.trans χM) hχ').toHomotopyTheory
  exact ⟨(relativeSingularHomologyIsoOfInclusionHomotopyEquiv Cat R subset_union_left hA₀T G hG k).symm ≪≫ (h.relativeHomologyDiskIso Cat R k).symm⟩

theorem exists_deformation_of_no_critical_value {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hreg : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc a b) :
    ∃ K : C(unitInterval × ↥(T.toFun ⁻¹' Iic b), C.total), (∀ y, K (0, y) = y) ∧ (∀ t y, T.toFun (K (t, y)) ≤ b) ∧
      (∀ y, K (1, y) ∈ T.toFun ⁻¹' Iic a) ∧ ∀ t, ∀ y : ↥(T.toFun ⁻¹' Iic b), (y : C.total) ∈ T.toFun ⁻¹' Iic a → K (t, y) = y := by
  have hfI : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    contMDiff_comp_interior_val T.contMDiff
  have hK : IsCompact ((T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) ⁻¹' Icc a b) :=
    isCompact_preimage_comp_interior_val_Icc T.contMDiff.continuous T.toFun_eq_zero_or_eq_one_of_mem_boundary ha hb
  have hcrit : ∀ x : ManifoldInterior n C.total, (T.toFun ∘ Subtype.val) x ∈ Icc a b → ¬ IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x :=
    fun x hx hc => hreg x ((T.isCriticalPoint_comp_val_iff_mem_criticalSet x).1 hc) hx
  obtain ⟨Φ⟩ := RegularIntervalFlowData.nonempty_of_isCompact_preimage_Icc hfI hK hcrit
  let H := Φ.retractionHomotopy hfI hab
  let Hd : C(unitInterval × ↥(sublevelSet (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) b), ManifoldInterior n C.total) :=
    ⟨fun q => (H q : ↥(sublevelSet (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) b)).1,
      continuous_subtype_val.comp H.continuous⟩
  have hHd0 : ∀ y, Hd (0, y) = y.1 := fun y => by
    show ((H (0, y)) : ↥(sublevelSet _ b)).1 = y.1; rw [H.apply_zero]; rfl
  have hHdle : ∀ t y, T.toFun (Hd (t, y)) ≤ b := fun t y => (H (t, y)).2
  have hHd1 : ∀ y, Hd (1, y) ∈ sublevelSet (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) a ∪ (∅ : Set (ManifoldInterior n C.total)) := fun y => by
    left
    show ((H (1, y)) : ↥(sublevelSet _ b)).1 ∈ sublevelSet _ a
    rw [H.apply_one]
    exact (Φ.sublevelSetRetraction hfI hab y).2
  have hHdfix : ∀ t y, y.1 ∈ sublevelSet (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) a ∪ (∅ : Set (ManifoldInterior n C.total)) →
      Hd (t, y) = y.1 := by
    rintro t y (hy | hy)
    · exact Φ.retractionHomotopy_apply_of_le hfI hab t y hy
    · exact absurd hy (notMem_empty _)
  obtain ⟨K, hK0, hKle, hK1, hKfix⟩ := T.exists_extend_deformation_bounded (eM := ∅) ha hb Hd hHd0 hHdle hHd1 hHdfix
  refine ⟨K, hK0, hKle, fun y => ?_, fun t y hy => hKfix t y (Or.inl hy)⟩
  simpa using hK1 y

omit T in
theorem isZero_relativeSingularHomology_of_isIso_singularHomologyMap {A X : TopCat.{0}} (i : A ⟶ X) (hi : Function.Injective i)
    (h : ∀ j, IsIso (inclusionHomologyMap Cat R i j)) (k : ℕ) : IsZero (relativeSingularHomology Cat R i k) := by
  have hg : toRelativeSingularHomology Cat R i k = 0 := (exact_singularHomologyMap_toRelativeSingularHomology Cat R i hi k).epi_f_iff.1 inferInstance
  rcases k with _ | m
  · have := epi_toRelativeSingularHomology_zero Cat R i
    exact IsZero.of_epi_eq_zero _ hg
  · have hδ : pairConnectingHom Cat R i hi (m + 1) m rfl = 0 := (exact_pairConnectingHom_singularHomologyMap Cat R i hi (m + 1) m rfl).mono_g_iff.1 inferInstance
    exact ((exact_toRelativeSingularHomology_pairConnectingHom Cat R i hi (m + 1) m rfl).isZero_X₂_iff).2 ⟨hg, hδ⟩

omit T in
theorem isZero_relativeSingularHomology_self {Y : Type} [TopologicalSpace Y] (S : Set Y) (k : ℕ) :
    IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥S) (Subtype.val ⁻¹' S)) k) := by
  have huniv : (Subtype.val ⁻¹' S : Set ↥S) = univ := eq_univ_of_forall fun x => x.2
  let φ : ↥(Subtype.val ⁻¹' S : Set ↥S) ≃ₜ ↥S := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ ↥S)
  have hι : subspaceInclusion (TopCat.of ↥S) (Subtype.val ⁻¹' S) = (TopCat.isoOfHomeo φ).hom := by
    apply TopCat.ext; intro x; rfl
  have hiso : ∀ j, IsIso (inclusionHomologyMap Cat R (subspaceInclusion (TopCat.of ↥S) (Subtype.val ⁻¹' S)) j) := fun j => by
    rw [hι]; exact isIso_singularHomologyMap_of_isIso Cat R _ j
  exact isZero_relativeSingularHomology_of_isIso_singularHomologyMap Cat R _ (subspaceInclusion_injective _ _) hiso k

theorem isZero_relativeSingularHomology_of_no_critical_value {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hreg : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc a b) (k : ℕ) :
    IsZero (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic b)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k) := by
  obtain ⟨K, hK0, hKle, hK1, hKfix⟩ := T.exists_deformation_of_no_critical_value ha hab hb hreg
  have hsub : T.toFun ⁻¹' Iic a ⊆ T.toFun ⁻¹' Iic b := fun x hx => le_trans (mem_Iic.1 hx) hab
  obtain ⟨G, hG⟩ := homotopyEquivOfStrongDeformationRetract hsub K hK0 (fun t y => hKle t y) hK1 hKfix
  have iso := relativeSingularHomologyIsoOfInclusionHomotopyEquiv Cat R (A₀ := T.toFun ⁻¹' Iic a) subset_rfl hsub G hG k
  exact IsZero.of_iso (isZero_relativeSingularHomology_self Cat R (T.toFun ⁻¹' Iic a) k) iso.symm

theorem nonempty_relativeSingularHomology_iso_of_no_critical_value {a₀ a b : ℝ} (h₀ : a₀ ≤ a) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hreg : ∀ x ∈ T.criticalSet, T.toFun x ∉ Icc a b) (k : ℕ) :
    Nonempty (relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic a)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a₀))) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic b)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a₀))) k) := by
  obtain ⟨K, hK0, hKle, hK1, hKfix⟩ := T.exists_deformation_of_no_critical_value ha hab hb hreg
  have hsub : T.toFun ⁻¹' Iic a ⊆ T.toFun ⁻¹' Iic b := fun x hx => le_trans (mem_Iic.1 hx) hab
  obtain ⟨G, hG⟩ := homotopyEquivOfStrongDeformationRetract hsub K hK0 (fun t y => hKle t y) hK1 hKfix
  have h₀a : T.toFun ⁻¹' Iic a₀ ⊆ T.toFun ⁻¹' Iic a := fun x hx => le_trans (mem_Iic.1 hx) h₀
  exact ⟨relativeSingularHomologyIsoOfInclusionHomotopyEquiv Cat R h₀a (h₀a.trans hsub) G hG k⟩

end

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
