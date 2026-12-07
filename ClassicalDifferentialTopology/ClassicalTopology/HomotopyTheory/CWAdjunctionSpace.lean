import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.SingleCellAttachment

open Set Metric Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open RelCWComplex AdjunctionSpace

universe u v

section

variable {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L] [T2Space K] [T2Space L]
  [CWComplex (univ : Set K)] [CWComplex (univ : Set L)]
  (S : RelCWComplex.Subcomplex (univ : Set L)) (f : C((S : Set L), K))

def IsCellularAttachingMap : Prop :=
  ∀ (m : ℕ) (x : (S : Set L)), (x : L) ∈ (skeletonLT (univ : Set L) m : Set L) →
    f x ∈ (skeletonLT (univ : Set K) m : Set K)

abbrev CWAdjunctionSpace : Type (max u v) := AdjunctionSpace (S : Set L) f

def CWAdjunctionCells (_f : C((S : Set L), K)) (m : ℕ) : Type (max u v) := cell (univ : Set K) m ⊕ {c : cell (univ : Set L) m // c ∉ S.I m}

instance instT2SpaceCWAdjunctionSpace [RelCWComplex.Finite (univ : Set K)] [RelCWComplex.Finite (univ : Set L)] : T2Space (CWAdjunctionSpace S f) := by
  haveI : CompactSpace K := compactSpace_of_finite
  haveI : CompactSpace L := compactSpace_of_finite
  exact AdjunctionSpace.t2Space (S : Set L) f S.closed

def cwAdjunctionBaseCellMap (m : ℕ) (i : cell (univ : Set K) m) : PartialEquiv (Fin m → ℝ) (CWAdjunctionSpace S f) := by
  classical
  exact
  { toFun := fun y => inl _ f (map m i y)
    invFun := fun z => if h : ∃ k, inl (S : Set L) f k = z then (map m i).symm h.choose else 0
    source := ball 0 1
    target := inl _ f '' (map m i).target
    map_source' := fun y hy => ⟨map m i y, (map m i).map_source (by rwa [source_eq]), rfl⟩
    map_target' := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      have h : ∃ k', inl (S : Set L) f k' = inl _ f k := ⟨k, rfl⟩
      rw [dif_pos h, (inl_injective _ _ h.choose_spec), ← source_eq (C := (univ : Set K)) m i]
      exact (map m i).map_target hk
    left_inv' := fun y hy => by
      have h : ∃ k', inl (S : Set L) f k' = inl _ f (map m i y) := ⟨_, rfl⟩
      simp only [dif_pos h]
      rw [inl_injective _ _ h.choose_spec]
      exact (map m i).left_inv (by rwa [source_eq])
    right_inv' := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      have h : ∃ k', inl (S : Set L) f k' = inl _ f k := ⟨k, rfl⟩
      simp only [dif_pos h]
      rw [inl_injective _ _ h.choose_spec, (map m i).right_inv hk] }

lemma cwAdjunctionBaseCellMap_apply (m : ℕ) (i : cell (univ : Set K) m) (y : Fin m → ℝ) :
    cwAdjunctionBaseCellMap S f m i y = inl _ f (map m i y) := rfl

lemma cwAdjunctionBaseCellMap_image (m : ℕ) (i : cell (univ : Set K) m) (s : Set (Fin m → ℝ)) :
    cwAdjunctionBaseCellMap S f m i '' s = inl _ f '' (map m i '' s) := by
  rw [← image_comp]; rfl

lemma openCell_subset_compl {m : ℕ} {c : cell (univ : Set L) m} (hc : c ∉ S.I m) :
    openCell m c ⊆ (S : Set L)ᶜ :=
  fun _ hx hS' => Set.disjoint_left.mp (S.disjoint_openCell_subcomplex_of_not_mem hc) hx hS'

def cwAdjunctionAttachedCellMap (m : ℕ) (c : {c : cell (univ : Set L) m // c ∉ S.I m}) :
    PartialEquiv (Fin m → ℝ) (CWAdjunctionSpace S f) := by
  classical
  exact
  { toFun := fun y => inr _ f (map m c.1 y)
    invFun := fun z => if h : ∃ y ∈ ball (0 : Fin m → ℝ) 1, inr (S : Set L) f (map m c.1 y) = z
      then h.choose else 0
    source := ball 0 1
    target := inr _ f '' openCell m c.1
    map_source' := fun y hy => ⟨map m c.1 y, ⟨y, hy, rfl⟩, rfl⟩
    map_target' := fun z hz => by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      have h : ∃ y' ∈ ball (0 : Fin m → ℝ) 1, inr (S : Set L) f (map m c.1 y') = inr _ f (map m c.1 y) :=
        ⟨y, hy, rfl⟩
      rw [dif_pos h]; exact h.choose_spec.1
    left_inv' := fun y hy => by
      have h : ∃ y' ∈ ball (0 : Fin m → ℝ) 1, inr (S : Set L) f (map m c.1 y') = inr _ f (map m c.1 y) :=
        ⟨y, hy, rfl⟩
      simp only [dif_pos h]
      have e := inr_injOn (S : Set L) f (openCell_subset_compl S c.2 ⟨_, h.choose_spec.1, rfl⟩)
        (openCell_subset_compl S c.2 ⟨_, hy, rfl⟩) h.choose_spec.2
      exact (map m c.1).injOn (by rw [source_eq]; exact h.choose_spec.1) (by rw [source_eq]; exact hy) e
    right_inv' := fun z hz => by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      have h : ∃ y' ∈ ball (0 : Fin m → ℝ) 1, inr (S : Set L) f (map m c.1 y') = inr _ f (map m c.1 y) :=
        ⟨y, hy, rfl⟩
      simp only [dif_pos h]
      exact h.choose_spec.2 }

lemma cwAdjunctionAttachedCellMap_apply (m : ℕ) (c : {c : cell (univ : Set L) m // c ∉ S.I m}) (y : Fin m → ℝ) :
    cwAdjunctionAttachedCellMap S f m c y = inr _ f (map m c.1 y) := rfl

lemma cwAdjunctionAttachedCellMap_image (m : ℕ) (c : {c : cell (univ : Set L) m // c ∉ S.I m}) (s : Set (Fin m → ℝ)) :
    cwAdjunctionAttachedCellMap S f m c '' s = inr _ f '' (map m c.1 '' s) := by
  rw [← image_comp]; rfl

def cwAdjunctionCellMap (m : ℕ) : CWAdjunctionCells S f m → PartialEquiv (Fin m → ℝ) (CWAdjunctionSpace S f)
  | Sum.inl i => cwAdjunctionBaseCellMap S f m i
  | Sum.inr c => cwAdjunctionAttachedCellMap S f m c

@[simp] lemma cwAdjunctionCellMap_inl (m : ℕ) (i) : cwAdjunctionCellMap S f m (Sum.inl i) = cwAdjunctionBaseCellMap S f m i := rfl
@[simp] lemma cwAdjunctionCellMap_inr (m : ℕ) (c) : cwAdjunctionCellMap S f m (Sum.inr c) = cwAdjunctionAttachedCellMap S f m c := rfl

lemma continuousOn_cwAdjunctionBaseCellMap_symm (hS : IsClosed (S : Set L)) (m : ℕ) (i : cell (univ : Set K) m) :
    ContinuousOn (cwAdjunctionBaseCellMap S f m i).symm (cwAdjunctionBaseCellMap S f m i).target := by
  classical
  have hemb := (isClosedEmbedding_inl (S : Set L) f hS).isEmbedding
  let φ := hemb.toHomeomorph
  show ContinuousOn _ (inl _ f '' (map m i).target)
  rw [continuousOn_iff_continuous_restrict]
  have hsub : inl (S : Set L) f '' (map m i).target ⊆ range (inl _ f) := image_subset_range _ _
  let ι : (inl (S : Set L) f '' (map m i).target) → (map m i).target :=
    fun z => ⟨φ.symm ⟨z.1, hsub z.2⟩, by
      obtain ⟨k, hk, hz⟩ := z.2
      have : φ.symm ⟨z.1, hsub z.2⟩ = k := by
        have h2 : (⟨z.1, hsub z.2⟩ : range (inl _ f)) = ⟨inl _ f k, ⟨k, rfl⟩⟩ := Subtype.ext hz.symm
        rw [h2]; exact hemb.toHomeomorph_symm_apply k
      rw [this]; exact hk⟩
  have hι : Continuous ι := (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have heq : (inl (S : Set L) f '' (map m i).target).domRestrict (cwAdjunctionBaseCellMap S f m i).symm =
      fun z => (map m i).symm (ι z) := by
    funext z
    obtain ⟨k, hk, hz⟩ := z.2
    have h : ∃ k', inl (S : Set L) f k' = z.1 := ⟨k, hz⟩
    simp only [Set.domRestrict_apply]
    show (if h : ∃ k', inl (S : Set L) f k' = z.1 then (map m i).symm h.choose else 0) = _
    rw [dif_pos h]
    congr 1
    have e1 : h.choose = k := inl_injective _ _ (h.choose_spec.trans hz.symm)
    have e2 : (ι z : K) = k := by
      show φ.symm ⟨z.1, hsub z.2⟩ = k
      have h2 : (⟨z.1, hsub z.2⟩ : range (inl _ f)) = ⟨inl _ f k, ⟨k, rfl⟩⟩ := Subtype.ext hz.symm
      rw [h2]; exact hemb.toHomeomorph_symm_apply k
    rw [e1, e2]
  rw [heq]
  exact (continuousOn_symm m i).comp_continuous (continuous_subtype_val.comp hι) fun z => (ι z).2

lemma continuousOn_cwAdjunctionAttachedCellMap_symm (hS : IsClosed (S : Set L)) (m : ℕ)
    (c : {c : cell (univ : Set L) m // c ∉ S.I m}) :
    ContinuousOn (cwAdjunctionAttachedCellMap S f m c).symm (cwAdjunctionAttachedCellMap S f m c).target := by
  classical
  let j : CWAdjunctionSpace S f → L := fun z => if h : ∃ d, d ∉ (S : Set L) ∧ inr (S : Set L) f d = z then h.choose else
    (map m c.1 0)
  have hj : ∀ d, d ∉ (S : Set L) → j (inr _ f d) = d := by
    intro d hd
    have h : ∃ d', d' ∉ (S : Set L) ∧ inr (S : Set L) f d' = inr _ f d := ⟨d, hd, rfl⟩
    simp only [j, dif_pos h]
    exact inr_injOn _ f h.choose_spec.1 hd h.choose_spec.2
  have hjc : ContinuousOn j (inr _ f '' (S : Set L)ᶜ) :=
    (isOpenEmbedding_restrict_compl_inr (S : Set L) f hS).isOpenMap.continuousOn_image_of_leftInvOn
      (fun d hd => hj d hd)
  show ContinuousOn _ (inr _ f '' openCell m c.1)
  have hsub : inr (S : Set L) f '' openCell m c.1 ⊆ inr _ f '' (S : Set L)ᶜ :=
    image_mono (openCell_subset_compl S c.2)
  have heq : ∀ z ∈ inr (S : Set L) f '' openCell m c.1, (cwAdjunctionAttachedCellMap S f m c).symm z = (map m c.1).symm (j z) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hj _ (openCell_subset_compl S c.2 ⟨y, hy, rfl⟩)]
    have := (cwAdjunctionAttachedCellMap S f m c).left_inv (show y ∈ (cwAdjunctionAttachedCellMap S f m c).source from hy)
    rw [cwAdjunctionAttachedCellMap_apply] at this
    rw [this]
    exact ((map m c.1).left_inv (by rw [source_eq]; exact hy)).symm
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_symm m c.1).comp (hjc.mono hsub) ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [hj _ (openCell_subset_compl S c.2 ⟨y, hy, rfl⟩)]
  exact (map m c.1).map_source (by rw [source_eq]; exact hy)

variable [RelCWComplex.Finite (univ : Set K)] [RelCWComplex.Finite (univ : Set L)]

instance instFiniteCWAdjunctionCells (m : ℕ) : Finite (CWAdjunctionCells S f m) := by
  unfold CWAdjunctionCells; infer_instance

variable {S f} in
lemma inr_image_openCell_subset_of_mem (hf : IsCellularAttachingMap S f) {l : ℕ} {j : cell (univ : Set L) l}
    (hj : j ∈ S.I l) {m : ℕ∞} (hlm : (l : ℕ∞) < m) :
    inr (S : Set L) f '' openCell l j ⊆ inl _ f '' (skeletonLT (univ : Set K) m : Set K) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ (S : Set L) := S.openCell_subset_of_mem hj hx
  rw [inr_of_mem _ f hxS]
  refine ⟨_, ?_, rfl⟩
  have hxl : x ∈ (skeletonLT (univ : Set L) (l + 1 : ℕ) : Set L) := by
    rw [Nat.cast_succ]; exact openCell_subset_skeletonLT l j hx
  induction m using ENat.recTopCoe with
  | top =>
    have := hf (l + 1) ⟨x, hxS⟩ hxl
    exact skeletonLT_mono le_top this
  | coe m =>
    have hlm' : l + 1 ≤ m := by exact_mod_cast (ENat.coe_lt_coe.mp hlm)
    exact hf m ⟨x, hxS⟩ (skeletonLT_mono (by exact_mod_cast hlm') hxl)

include S f in
omit [RelCWComplex.Finite (univ : Set K)] [RelCWComplex.Finite (univ : Set L)] in
lemma inl_image_skeletonLT_subset (m : ℕ) :
    inl (S : Set L) f '' (skeletonLT (univ : Set K) m : Set K) ⊆
      ⋃ (l < m) (c : CWAdjunctionCells S f l), cwAdjunctionCellMap S f l c '' closedBall 0 1 := by
  rintro _ ⟨k, hk, rfl⟩
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hk
  simp only [mem_iUnion, exists_prop] at hk
  obtain ⟨l, hl, i, hi⟩ := hk
  simp only [mem_iUnion, exists_prop]
  refine ⟨l, by exact_mod_cast hl, Sum.inl i, ?_⟩
  rw [cwAdjunctionCellMap_inl, cwAdjunctionBaseCellMap_image]
  exact ⟨k, openCell_subset_closedCell l i hi, rfl⟩

@[reducible] def CWAdjunctionSpace.cwComplex (hf : IsCellularAttachingMap S f) : CWComplex (univ : Set (CWAdjunctionSpace S f)) :=
  CWComplex.mkFinite (univ : Set (CWAdjunctionSpace S f)) (CWAdjunctionCells S f) (cwAdjunctionCellMap S f)
    (eventually_isEmpty_cell := by
      have hK := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set K)) (D := ∅)
      have hL := RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set L)) (D := ∅)
      rw [Filter.eventually_atTop] at hK hL ⊢
      obtain ⟨a, ha⟩ := hK; obtain ⟨b, hb⟩ := hL
      refine ⟨max a b, fun m hm => ⟨?_⟩⟩
      rintro (i | ⟨c, -⟩)
      · exact (ha m (le_trans (le_max_left _ _) hm)).false i
      · exact (hb m (le_trans (le_max_right _ _) hm)).false c)
    (finite_cell := fun m => inferInstance)
    (source_eq := fun m c => match c with
      | Sum.inl i => rfl
      | Sum.inr c => rfl)
    (continuousOn := fun m c => match c with
      | Sum.inl i => (inl _ f).continuous.comp_continuousOn (continuousOn m i)
      | Sum.inr c => (inr _ f).continuous.comp_continuousOn (continuousOn m c.1))
    (continuousOn_symm := fun m c => match c with
      | Sum.inl i => continuousOn_cwAdjunctionBaseCellMap_symm S f S.closed m i
      | Sum.inr c => continuousOn_cwAdjunctionAttachedCellMap_symm S f S.closed m c)
    (pairwiseDisjoint' := by
      rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
      rcases c with i | c <;> rcases c' with i' | c'
      · show Disjoint (cwAdjunctionBaseCellMap S f m i '' ball 0 1) (cwAdjunctionBaseCellMap S f m' i' '' ball 0 1)
        rw [cwAdjunctionBaseCellMap_image, cwAdjunctionBaseCellMap_image, Set.disjoint_image_iff (inl_injective _ _)]
        exact disjoint_openCell_of_ne (by
          intro h; apply hne
          simp only [Sigma.mk.inj_iff] at h ⊢
          obtain ⟨rfl, h2⟩ := h
          first | exact ⟨rfl, by rw [heq_eq_eq] at h2 ⊢; rw [h2]⟩ | (rw [heq_eq_eq] at h2 ⊢; rw [h2]) | (subst h2; rfl) | rw [h2] | (cases (eq_of_heq h2); rfl))
      · show Disjoint (cwAdjunctionBaseCellMap S f m i '' ball 0 1) (cwAdjunctionAttachedCellMap S f m' c' '' ball 0 1)
        rw [cwAdjunctionBaseCellMap_image, cwAdjunctionAttachedCellMap_image]
        refine Disjoint.mono (image_subset_range _ _)
          (image_mono (openCell_subset_compl S c'.2)) ?_
        rw [← AdjunctionSpace.compl_range_inl]; exact disjoint_compl_right
      · show Disjoint (cwAdjunctionAttachedCellMap S f m c '' ball 0 1) (cwAdjunctionBaseCellMap S f m' i' '' ball 0 1)
        rw [cwAdjunctionBaseCellMap_image, cwAdjunctionAttachedCellMap_image]
        refine Disjoint.mono (image_mono (openCell_subset_compl S c.2)) (image_subset_range _ _) ?_
        rw [← AdjunctionSpace.compl_range_inl]; exact disjoint_compl_left
      · show Disjoint (cwAdjunctionAttachedCellMap S f m c '' ball 0 1) (cwAdjunctionAttachedCellMap S f m' c' '' ball 0 1)
        rw [cwAdjunctionAttachedCellMap_image, cwAdjunctionAttachedCellMap_image]
        have hd : Disjoint (openCell m c.1) (openCell m' c'.1) := disjoint_openCell_of_ne (by
          intro h; apply hne
          simp only [Sigma.mk.inj_iff] at h ⊢
          obtain ⟨rfl, h2⟩ := h
          first
            | (refine ⟨rfl, ?_⟩; rw [heq_eq_eq] at h2 ⊢; exact congrArg Sum.inr (Subtype.ext h2))
            | (rw [heq_eq_eq] at h2 ⊢; exact congrArg Sum.inr (Subtype.ext h2))
            | (rw [Subtype.ext h2])
            | (cases (Subtype.ext (eq_of_heq h2)); rfl))
        exact hd.image (inr_injOn (S : Set L) f) (openCell_subset_compl S c.2) (openCell_subset_compl S c'.2))
    (mapsTo_iff_image_subset := fun m c => by
      rcases c with i | c
      · intro y hy
        have hfr : map m i y ∈ (skeletonLT (univ : Set K) m : Set K) :=
          cellFrontier_subset_skeletonLT m i ⟨y, hy, rfl⟩
        exact inl_image_skeletonLT_subset S f m ⟨_, hfr, rfl⟩
      · intro y hy
        have hfr : map m c.1 y ∈ (skeletonLT (univ : Set L) m : Set L) :=
          cellFrontier_subset_skeletonLT m c.1 ⟨y, hy, rfl⟩
        rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hfr
        simp only [mem_iUnion, exists_prop] at hfr
        obtain ⟨l, hl, j, hj⟩ := hfr
        show cwAdjunctionAttachedCellMap S f m c y ∈ _
        rw [cwAdjunctionAttachedCellMap_apply]
        by_cases hjS : j ∈ S.I l
        · have := inr_image_openCell_subset_of_mem hf hjS (m := m) hl ⟨_, hj, rfl⟩
          exact inl_image_skeletonLT_subset S f m this
        · simp only [mem_iUnion, exists_prop]
          refine ⟨l, by exact_mod_cast hl, Sum.inr ⟨j, hjS⟩, ?_⟩
          rw [cwAdjunctionCellMap_inr, cwAdjunctionAttachedCellMap_image]
          exact ⟨_, openCell_subset_closedCell l j hj, rfl⟩)
    (union' := by
      apply eq_univ_of_forall
      intro z
      induction z using AdjunctionSpace.ind with
      | hl k =>
        have hk : k ∈ (⋃ (m : ℕ) (j : cell (univ : Set K) m), closedCell m j) := by
          rw [CWComplex.union]; exact mem_univ _
        simp only [mem_iUnion] at hk ⊢
        obtain ⟨m, j, hj⟩ := hk
        exact ⟨m, Sum.inl j, by rw [cwAdjunctionCellMap_inl, cwAdjunctionBaseCellMap_image]; exact ⟨k, hj, rfl⟩⟩
      | hr x =>
        have hx : x ∈ (⋃ (m : ℕ) (j : cell (univ : Set L) m), openCell m j) := by
          rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ _
        simp only [mem_iUnion] at hx
        obtain ⟨m, j, hj⟩ := hx
        by_cases hjS : j ∈ S.I m
        · have hxS : x ∈ (S : Set L) := S.openCell_subset_of_mem hjS hj
          rw [inr_of_mem _ f hxS]
          set k := f ⟨x, hxS⟩
          have hk : k ∈ (⋃ (m : ℕ) (j : cell (univ : Set K) m), closedCell m j) := by
            rw [CWComplex.union]; exact mem_univ _
          simp only [mem_iUnion] at hk ⊢
          obtain ⟨m', j', hj'⟩ := hk
          exact ⟨m', Sum.inl j', by rw [cwAdjunctionCellMap_inl, cwAdjunctionBaseCellMap_image]; exact ⟨k, hj', rfl⟩⟩
        · simp only [mem_iUnion]
          exact ⟨m, Sum.inr ⟨j, hjS⟩, by
            rw [cwAdjunctionCellMap_inr, cwAdjunctionAttachedCellMap_image]; exact ⟨x, openCell_subset_closedCell m j hj, rfl⟩⟩)

lemma CWAdjunctionSpace.finite (hf : IsCellularAttachingMap S f) :
    letI := CWAdjunctionSpace.cwComplex S f hf; RelCWComplex.Finite (univ : Set (CWAdjunctionSpace S f)) :=
  CWComplex.finite_mkFinite ..

lemma CWAdjunctionSpace.cell_eq (hf : IsCellularAttachingMap S f) (m : ℕ) :
    letI := CWAdjunctionSpace.cwComplex S f hf; cell (univ : Set (CWAdjunctionSpace S f)) m = CWAdjunctionCells S f m := rfl

lemma CWAdjunctionSpace.openCell_inl (hf : IsCellularAttachingMap S f) (m : ℕ) (i : cell (univ : Set K) m) :
    letI := CWAdjunctionSpace.cwComplex S f hf
    openCell (C := (univ : Set (CWAdjunctionSpace S f))) m (Sum.inl i : CWAdjunctionCells S f m) = inl _ f '' openCell m i :=
  cwAdjunctionBaseCellMap_image S f m i _

lemma CWAdjunctionSpace.openCell_inr (hf : IsCellularAttachingMap S f) (m : ℕ) (c : {c : cell (univ : Set L) m // c ∉ S.I m}) :
    letI := CWAdjunctionSpace.cwComplex S f hf
    openCell (C := (univ : Set (CWAdjunctionSpace S f))) m (Sum.inr c : CWAdjunctionCells S f m) = inr _ f '' openCell m c.1 :=
  cwAdjunctionAttachedCellMap_image S f m c _

def CWAdjunctionSpace.baseSubcomplex (hf : IsCellularAttachingMap S f) :
    letI := CWAdjunctionSpace.cwComplex S f hf; RelCWComplex.Subcomplex (univ : Set (CWAdjunctionSpace S f)) :=
  letI := CWAdjunctionSpace.cwComplex S f hf
  { carrier := range (inl (S : Set L) f)
    I := fun m => range (Sum.inl : cell (univ : Set K) m → CWAdjunctionCells S f m)
    closed' := isClosed_range_inl_of_isClosed _ f S.closed
    union' := by
      simp only [empty_union]
      apply Subset.antisymm
      · refine iUnion₂_subset fun m c => ?_
        obtain ⟨_, ⟨i, rfl⟩⟩ := c
        show openCell (C := (univ : Set (CWAdjunctionSpace S f))) m (Sum.inl i : CWAdjunctionCells S f m) ⊆ _
        rw [CWAdjunctionSpace.openCell_inl]
        exact image_subset_range _ _
      · rintro _ ⟨k, rfl⟩
        have hk : k ∈ (⋃ (m : ℕ) (j : cell (univ : Set K) m), openCell m j) := by
          rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ _
        simp only [mem_iUnion] at hk ⊢
        obtain ⟨m, j, hj⟩ := hk
        refine ⟨m, ⟨Sum.inl j, ⟨j, rfl⟩⟩, ?_⟩
        show inl _ f k ∈ openCell (C := (univ : Set (CWAdjunctionSpace S f))) m (Sum.inl j : CWAdjunctionCells S f m)
        rw [CWAdjunctionSpace.openCell_inl]; exact ⟨k, hj, rfl⟩ }

lemma CWAdjunctionSpace.coe_baseSubcomplex (hf : IsCellularAttachingMap S f) :
    letI := CWAdjunctionSpace.cwComplex S f hf; ((CWAdjunctionSpace.baseSubcomplex S f hf : RelCWComplex.Subcomplex _) : Set (CWAdjunctionSpace S f)) =
      range (inl (S : Set L) f) := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
