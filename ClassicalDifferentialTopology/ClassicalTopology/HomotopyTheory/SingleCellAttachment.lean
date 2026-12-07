import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.AdjunctionSpace
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SkeletonDeformationRetract

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex AdjunctionSpace

universe u

abbrev SupNormUnitClosedBall (n : ℕ) : Type := (closedBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))

def boundarySphere (n : ℕ) : Set (SupNormUnitClosedBall n) := Subtype.val ⁻¹' sphere (0 : Fin n → ℝ) 1

lemma mem_boundarySphere_iff {n : ℕ} (y : SupNormUnitClosedBall n) : y ∈ boundarySphere n ↔ ‖(y : Fin n → ℝ)‖ = 1 := by
  simp [boundarySphere]

lemma isClosed_boundarySphere (n : ℕ) : IsClosed (boundarySphere n) :=
  isClosed_sphere.preimage continuous_subtype_val

lemma compl_boundarySphere_eq (n : ℕ) : (boundarySphere n)ᶜ = Subtype.val ⁻¹' ball (0 : Fin n → ℝ) 1 := by
  ext y
  simp only [mem_compl_iff, mem_boundarySphere_iff, mem_preimage, mem_ball_zero_iff]
  have := mem_closedBall_zero_iff.mp y.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h; exact ne_of_lt h

section

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CWComplex (univ : Set K)] {n : ℕ}
  (f : C(boundarySphere n, K))

abbrev DiskAdjunctionSpace : Type u := AdjunctionSpace (boundarySphere n) f

instance instT2SpaceCellAttachment [CompactSpace K] : T2Space (DiskAdjunctionSpace f) :=
  AdjunctionSpace.t2Space (boundarySphere n) f (isClosed_boundarySphere n)

def CellAttachmentCell (_f : C(boundarySphere n, K)) (m : ℕ) : Type u := cell (univ : Set K) m ⊕ ULift.{u} (PLift (n = m))

def baseCellMap (m : ℕ) (i : cell (univ : Set K) m) : PartialEquiv (Fin m → ℝ) (DiskAdjunctionSpace f) := by
  classical
  exact
  { toFun := fun y => inl (boundarySphere n) f (map m i y)
    invFun := fun z => if h : ∃ k, inl (boundarySphere n) f k = z then (map m i).symm h.choose else 0
    source := ball 0 1
    target := inl (boundarySphere n) f '' (map m i).target
    map_source' := fun y hy => ⟨map m i y, (map m i).map_source (by rwa [source_eq]), rfl⟩
    map_target' := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      have h : ∃ k', inl (boundarySphere n) f k' = inl (boundarySphere n) f k := ⟨k, rfl⟩
      rw [dif_pos h, (inl_injective _ _ h.choose_spec), ← source_eq (C := (univ : Set K)) m i]
      exact (map m i).map_target hk
    left_inv' := fun y hy => by
      have h : ∃ k', inl (boundarySphere n) f k' = inl (boundarySphere n) f (map m i y) := ⟨_, rfl⟩
      simp only [dif_pos h]
      rw [inl_injective _ _ h.choose_spec]
      exact (map m i).left_inv (by rwa [source_eq])
    right_inv' := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      have h : ∃ k', inl (boundarySphere n) f k' = inl (boundarySphere n) f k := ⟨k, rfl⟩
      simp only [dif_pos h]
      rw [inl_injective _ _ h.choose_spec, (map m i).right_inv hk] }

omit [T2Space K] in
lemma baseCellMap_apply (m : ℕ) (i : cell (univ : Set K) m) (y : Fin m → ℝ) :
    baseCellMap f m i y = inl (boundarySphere n) f (map m i y) := rfl

omit [T2Space K] in
lemma baseCellMap_image (m : ℕ) (i : cell (univ : Set K) m) (s : Set (Fin m → ℝ)) :
    baseCellMap f m i '' s = inl (boundarySphere n) f '' (map m i '' s) := by
  rw [← image_comp]; rfl

def attachedCellMap : PartialEquiv (Fin n → ℝ) (DiskAdjunctionSpace f) := by
  classical
  exact
  { toFun := fun y => if h : y ∈ closedBall (0 : Fin n → ℝ) 1 then inr (boundarySphere n) f ⟨y, h⟩
      else inr (boundarySphere n) f ⟨0, by simp⟩
    invFun := fun z => if h : ∃ d : SupNormUnitClosedBall n, d ∉ boundarySphere n ∧ inr (boundarySphere n) f d = z then h.choose.1 else 0
    source := ball 0 1
    target := inr (boundarySphere n) f '' (boundarySphere n)ᶜ
    map_source' := fun y hy => by
      simp only [dif_pos (ball_subset_closedBall hy)]
      refine ⟨⟨y, ball_subset_closedBall hy⟩, ?_, rfl⟩
      rw [compl_boundarySphere_eq]; exact hy
    map_target' := fun z hz => by
      obtain ⟨d, hd, rfl⟩ := hz
      have h : ∃ d' : SupNormUnitClosedBall n, d' ∉ boundarySphere n ∧ inr (boundarySphere n) f d' = inr (boundarySphere n) f d := ⟨d, hd, rfl⟩
      rw [dif_pos h]
      have := inr_injOn (boundarySphere n) f h.choose_spec.1 hd h.choose_spec.2
      rw [this]
      rw [compl_boundarySphere_eq] at hd; exact hd
    left_inv' := fun y hy => by
      have hyc : y ∈ closedBall (0 : Fin n → ℝ) 1 := ball_subset_closedBall hy
      have hy' : (⟨y, hyc⟩ : SupNormUnitClosedBall n) ∉ boundarySphere n := by
        rw [← mem_compl_iff, compl_boundarySphere_eq]; exact hy
      simp only [dif_pos hyc]
      have h : ∃ d' : SupNormUnitClosedBall n, d' ∉ boundarySphere n ∧ inr (boundarySphere n) f d' = inr (boundarySphere n) f ⟨y, hyc⟩ := ⟨_, hy', rfl⟩
      rw [dif_pos h, inr_injOn (boundarySphere n) f h.choose_spec.1 hy' h.choose_spec.2]
    right_inv' := fun z hz => by
      obtain ⟨d, hd, rfl⟩ := hz
      have h : ∃ d' : SupNormUnitClosedBall n, d' ∉ boundarySphere n ∧ inr (boundarySphere n) f d' = inr (boundarySphere n) f d := ⟨d, hd, rfl⟩
      simp only [dif_pos h, dif_pos h.choose.2]
      have e : h.choose = d := inr_injOn (boundarySphere n) f h.choose_spec.1 hd h.choose_spec.2
      exact congrArg (inr (boundarySphere n) f) ((Subtype.ext rfl).trans e) }

omit [T2Space K] [CWComplex (univ : Set K)] in
lemma attachedCellMap_apply {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    attachedCellMap f y = inr (boundarySphere n) f ⟨y, hy⟩ := by
  classical
  show (if h : y ∈ closedBall (0 : Fin n → ℝ) 1 then inr (boundarySphere n) f ⟨y, h⟩
    else inr (boundarySphere n) f ⟨0, by simp⟩) = _
  rw [dif_pos hy]

omit [T2Space K] [CWComplex (univ : Set K)] in
lemma attachedCellMap_image {s : Set (Fin n → ℝ)} (hs : s ⊆ closedBall 0 1) :
    attachedCellMap f '' s = inr (boundarySphere n) f '' (Subtype.val ⁻¹' s) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hs hy⟩, hy, (attachedCellMap_apply f (hs hy)).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, attachedCellMap_apply f d.2⟩

omit [T2Space K] [CWComplex (univ : Set K)] in
lemma attachedCellMap_image_ball : attachedCellMap f '' ball 0 1 = inr (boundarySphere n) f '' (boundarySphere n)ᶜ := by
  rw [attachedCellMap_image f ball_subset_closedBall, compl_boundarySphere_eq]

omit [T2Space K] [CWComplex (univ : Set K)] in
lemma attachedCellMap_image_sphere : attachedCellMap f '' sphere 0 1 = inl (boundarySphere n) f '' range f := by
  rw [attachedCellMap_image f sphere_subset_closedBall]
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨f ⟨d, hd⟩, ⟨_, rfl⟩, (inr_of_mem _ _ hd).symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, s.2, inr_coe _ _ s⟩

omit [T2Space K] [CWComplex (univ : Set K)] in
lemma attachedCellMap_image_closedBall : attachedCellMap f '' closedBall 0 1 = range (inr (boundarySphere n) f) := by
  rw [attachedCellMap_image f Subset.rfl]
  ext z; constructor
  · rintro ⟨d, -, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, d.2, rfl⟩

def characteristicMap (m : ℕ) : CellAttachmentCell f m → PartialEquiv (Fin m → ℝ) (DiskAdjunctionSpace f)
  | Sum.inl i => baseCellMap f m i
  | Sum.inr ⟨⟨h⟩⟩ => h ▸ attachedCellMap f

omit [T2Space K] in
lemma characteristicMap_inl (m : ℕ) (i : cell (univ : Set K) m) : characteristicMap f m (Sum.inl i) = baseCellMap f m i := rfl

omit [T2Space K] in
lemma characteristicMap_inr : characteristicMap f n (Sum.inr ⟨⟨rfl⟩⟩) = attachedCellMap f := rfl

omit [T2Space K] in
lemma compactSpace_of_finite [RelCWComplex.Finite (univ : Set K)] : CompactSpace K := by
  constructor
  rw [← CWComplex.union (C := (univ : Set K))]
  haveI : Finite (Σ m, cell (univ : Set K) m) := finite_cells_of_finite (C := (univ : Set K))
  have : (⋃ (m : ℕ) (j : cell (univ : Set K) m), closedCell m j) =
      ⋃ c : Σ m, cell (univ : Set K) m, closedCell c.1 c.2 := by
    ext x; simp only [mem_iUnion, Sigma.exists]
  rw [this]
  exact isCompact_iUnion fun c => isCompact_closedCell

variable [RelCWComplex.Finite (univ : Set K)] (hf : range f ⊆ (skeletonLT (univ : Set K) n : Set K))

instance instFiniteCellAttachmentCell : Finite (CellAttachmentCell f m) := by
  unfold CellAttachmentCell; infer_instance

omit [T2Space K] [RelCWComplex.Finite (univ : Set K)] in
lemma continuousOn_baseCellMap_symm (m : ℕ) (i : cell (univ : Set K) m) :
    ContinuousOn (baseCellMap f m i).symm (baseCellMap f m i).target := by
  classical
  have hemb := (isClosedEmbedding_inl (boundarySphere n) f (isClosed_boundarySphere n)).isEmbedding
  let φ := hemb.toHomeomorph
  show ContinuousOn _ (inl (boundarySphere n) f '' (map m i).target)
  rw [continuousOn_iff_continuous_restrict]
  have hsub : inl (boundarySphere n) f '' (map m i).target ⊆ range (inl (boundarySphere n) f) := image_subset_range _ _
  let ι : (inl (boundarySphere n) f '' (map m i).target) → (map m i).target :=
    fun z => ⟨φ.symm ⟨z.1, hsub z.2⟩, by
      obtain ⟨k, hk, hz⟩ := z.2
      have : φ.symm ⟨z.1, hsub z.2⟩ = k := by
        have h2 : (⟨z.1, hsub z.2⟩ : range (inl (boundarySphere n) f)) = ⟨inl (boundarySphere n) f k, ⟨k, rfl⟩⟩ :=
          Subtype.ext hz.symm
        rw [h2]; exact hemb.toHomeomorph_symm_apply k
      rw [this]; exact hk⟩
  have hι : Continuous ι :=
    (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have heq : (inl (boundarySphere n) f '' (map m i).target).domRestrict (baseCellMap f m i).symm =
      fun z => (map m i).symm (ι z) := by
    funext z
    obtain ⟨k, hk, hz⟩ := z.2
    have h : ∃ k', inl (boundarySphere n) f k' = z.1 := ⟨k, hz⟩
    simp only [Set.domRestrict_apply]
    show (if h : ∃ k', inl (boundarySphere n) f k' = z.1 then (map m i).symm h.choose else 0) = _
    rw [dif_pos h]
    congr 1
    have e1 : h.choose = k := inl_injective _ _ (h.choose_spec.trans hz.symm)
    have e2 : (ι z : K) = k := by
      show φ.symm ⟨z.1, hsub z.2⟩ = k
      have h2 : (⟨z.1, hsub z.2⟩ : range (inl (boundarySphere n) f)) = ⟨inl (boundarySphere n) f k, ⟨k, rfl⟩⟩ :=
        Subtype.ext hz.symm
      rw [h2]; exact hemb.toHomeomorph_symm_apply k
    rw [e1, e2]
  rw [heq]
  exact (continuousOn_symm m i).comp_continuous (continuous_subtype_val.comp hι) fun z => (ι z).2

omit [T2Space K] [CWComplex (univ : Set K)] [RelCWComplex.Finite (univ : Set K)] in
lemma continuousOn_attachedCellMap_symm : ContinuousOn (attachedCellMap f).symm (attachedCellMap f).target := by
  show ContinuousOn _ (inr (boundarySphere n) f '' (boundarySphere n)ᶜ)
  rw [← attachedCellMap_image_ball]
  refine IsOpenMap.continuousOn_image_of_leftInvOn ?_ (attachedCellMap f).leftInvOn
  let ι : ball (0 : Fin n → ℝ) 1 → ((boundarySphere n)ᶜ : Set (SupNormUnitClosedBall n)) :=
    fun y => ⟨⟨y, ball_subset_closedBall y.2⟩, by rw [compl_boundarySphere_eq]; exact y.2⟩
  have hι : IsOpenMap ι := by
    let e : ball (0 : Fin n → ℝ) 1 ≃ₜ ((boundarySphere n)ᶜ : Set (SupNormUnitClosedBall n)) :=
      { toFun := ι
        invFun := fun d => ⟨d.1.1, (Set.ext_iff.mp (compl_boundarySphere_eq (n := n)) d.1).mp d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.isOpenMap
  have heq : (ball (0 : Fin n → ℝ) 1).domRestrict (attachedCellMap f) = ((boundarySphere n)ᶜ.domRestrict (inr (boundarySphere n) f)) ∘ ι := by
    funext y; exact attachedCellMap_apply f (ball_subset_closedBall y.2)
  rw [heq]
  exact (isOpenEmbedding_restrict_compl_inr (boundarySphere n) f (isClosed_boundarySphere n)).isOpenMap.comp hι

include hf in
@[reducible] def DiskAdjunctionSpace.cwComplex : CWComplex (univ : Set (DiskAdjunctionSpace f)) :=
  CWComplex.mkFinite (univ : Set (DiskAdjunctionSpace f)) (CellAttachmentCell f) (characteristicMap f)
    (eventually_isEmpty_cell := by
      have hK := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set K)) (D := ∅)
      rw [Filter.eventually_atTop] at hK ⊢
      obtain ⟨a, ha⟩ := hK
      refine ⟨max a (n + 1), fun m hm => ⟨?_⟩⟩
      rintro (i | h)
      · exact (ha m (le_trans (le_max_left _ _) hm)).false i
      · have h1 : n = m := h.down.down
        have : n + 1 ≤ m := le_trans (le_max_right _ _) hm
        omega)
    (finite_cell := fun m => inferInstance)
    (source_eq := fun m c => match m, c with
      | m, Sum.inl i => rfl
      | _, Sum.inr ⟨⟨h⟩⟩ => by subst h; rfl)
    (continuousOn := fun m c => match m, c with
      | m, Sum.inl i => (inl (boundarySphere n) f).continuous.comp_continuousOn (continuousOn m i)
      | _, Sum.inr ⟨⟨h⟩⟩ => by
        subst h
        show ContinuousOn (attachedCellMap f) _
        rw [continuousOn_iff_continuous_restrict]
        have : (closedBall (0 : Fin _ → ℝ) 1).domRestrict (attachedCellMap f) = fun y => inr (boundarySphere _) f y :=
          funext fun y => attachedCellMap_apply f y.2
        rw [this]; fun_prop)
    (continuousOn_symm := fun m c => match m, c with
      | m, Sum.inl i => continuousOn_baseCellMap_symm f m i
      | _, Sum.inr ⟨⟨h⟩⟩ => by subst h; exact continuousOn_attachedCellMap_symm f)
    (pairwiseDisjoint' := by
      rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
      rcases c with i | ⟨⟨⟨h⟩⟩⟩ <;> rcases c' with i' | ⟨⟨⟨h'⟩⟩⟩
      · show Disjoint (baseCellMap f m i '' ball 0 1) (baseCellMap f m' i' '' ball 0 1)
        rw [baseCellMap_image, baseCellMap_image, Set.disjoint_image_iff (inl_injective _ _)]
        exact disjoint_openCell_of_ne (by
          intro h; apply hne
          simp only [Sigma.mk.inj_iff] at h ⊢
          obtain ⟨rfl, h2⟩ := h
          first | exact ⟨rfl, by rw [heq_eq_eq] at h2 ⊢; rw [h2]⟩ | (rw [heq_eq_eq] at h2 ⊢; rw [h2]) | (subst h2; rfl) | rw [h2])
      · subst h'
        show Disjoint (baseCellMap f m i '' ball 0 1) (attachedCellMap f '' ball 0 1)
        rw [baseCellMap_image, attachedCellMap_image_ball, ← AdjunctionSpace.compl_range_inl]
        exact Disjoint.mono_left (image_subset_range _ _) disjoint_compl_right
      · subst h
        show Disjoint (attachedCellMap f '' ball 0 1) (baseCellMap f m' i' '' ball 0 1)
        rw [baseCellMap_image, attachedCellMap_image_ball, ← AdjunctionSpace.compl_range_inl]
        exact Disjoint.mono_right (image_subset_range _ _) disjoint_compl_left
      · subst h; subst h'; exact absurd rfl hne)
    (mapsTo_iff_image_subset := fun m c => match m, c with
      | m, Sum.inl i => by
        intro y hy
        have hfr : map m i y ∈ (skeletonLT (univ : Set K) m : Set K) :=
          cellFrontier_subset_skeletonLT m i ⟨y, hy, rfl⟩
        rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hfr
        simp only [mem_iUnion, exists_prop] at hfr
        obtain ⟨l, hl, j, hj⟩ := hfr
        simp only [mem_iUnion, exists_prop]
        refine ⟨l, by exact_mod_cast hl, Sum.inl j, ?_⟩
        rw [characteristicMap_inl, baseCellMap_image]
        exact ⟨_, openCell_subset_closedCell l j hj, rfl⟩
      | _, Sum.inr ⟨⟨h⟩⟩ => by
        subst h
        intro y hy
        have hz : attachedCellMap f y ∈ inl (boundarySphere n) f '' range f := by
          rw [← attachedCellMap_image_sphere]; exact mem_image_of_mem _ hy
        obtain ⟨k, hk, hkz⟩ := hz
        have hk' := hf hk
        rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hk'
        simp only [mem_iUnion, exists_prop] at hk'
        obtain ⟨l, hl, j, hj⟩ := hk'
        show characteristicMap f n (Sum.inr ⟨⟨rfl⟩⟩) y ∈ _
        simp only [mem_iUnion, exists_prop]
        refine ⟨l, by exact_mod_cast hl, Sum.inl j, ?_⟩
        rw [characteristicMap_inl, baseCellMap_image, characteristicMap_inr, ← hkz]
        exact ⟨_, openCell_subset_closedCell l j hj, rfl⟩)
    (union' := by
      apply eq_univ_of_forall
      intro z
      simp only [mem_iUnion]
      rcases eq_inl_or_eq_inr (boundarySphere n) f z with ⟨k, rfl⟩ | ⟨d, -, rfl⟩
      · have hk : k ∈ (⋃ (m : ℕ) (j : cell (univ : Set K) m), closedCell m j) := by
          rw [CWComplex.union]; exact mem_univ _
        simp only [mem_iUnion] at hk
        obtain ⟨m, j, hj⟩ := hk
        exact ⟨m, Sum.inl j, by rw [characteristicMap_inl, baseCellMap_image]; exact ⟨k, hj, rfl⟩⟩
      · exact ⟨n, Sum.inr ⟨⟨rfl⟩⟩, by rw [characteristicMap_inr, attachedCellMap_image_closedBall]; exact ⟨d, rfl⟩⟩)

include hf in
lemma DiskAdjunctionSpace.finite : letI := DiskAdjunctionSpace.cwComplex f hf; RelCWComplex.Finite (univ : Set (DiskAdjunctionSpace f)) :=
  CWComplex.finite_mkFinite ..

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
