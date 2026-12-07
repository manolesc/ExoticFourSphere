import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Set Topology Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable {K D : Type*} [TopologicalSpace K] [TopologicalSpace D] (S : Set D) (f : C(S, K))

def AdjunctionRel (a b : K ⊕ D) : Prop := ∃ s : S, a = Sum.inr (s : D) ∧ b = Sum.inl (f s)

def AdjunctionSpace : Type _ := Quot (AdjunctionRel S f)

namespace AdjunctionSpace

instance instTopologicalSpace : TopologicalSpace (AdjunctionSpace S f) :=
  inferInstanceAs (TopologicalSpace (Quot _))

def mk : K ⊕ D → AdjunctionSpace S f := Quot.mk _

lemma continuous_mk : Continuous (mk S f) := continuous_quot_mk
lemma isQuotientMap_mk : IsQuotientMap (mk S f) := isQuotientMap_quot_mk
lemma surjective_mk : Surjective (mk S f) := Quot.mk_surjective

def inl : C(K, AdjunctionSpace S f) := ⟨fun k => mk S f (Sum.inl k), (continuous_mk S f).comp continuous_inl⟩

def inr : C(D, AdjunctionSpace S f) := ⟨fun d => mk S f (Sum.inr d), (continuous_mk S f).comp continuous_inr⟩

@[simp] lemma mk_inl (k : K) : mk S f (Sum.inl k) = inl S f k := rfl
@[simp] lemma mk_inr (d : D) : mk S f (Sum.inr d) = inr S f d := rfl

lemma inr_coe (s : S) : inr S f s = inl S f (f s) := Quot.sound ⟨s, rfl, rfl⟩

lemma inr_of_mem {d : D} (hd : d ∈ S) : inr S f d = inl S f (f ⟨d, hd⟩) := inr_coe S f ⟨d, hd⟩

@[elab_as_elim]
protected lemma ind {motive : AdjunctionSpace S f → Prop} (hl : ∀ k, motive (inl S f k))
    (hr : ∀ d, motive (inr S f d)) (x : AdjunctionSpace S f) : motive x := by
  induction x using Quot.ind with
  | mk a => cases a with
    | inl k => exact hl k
    | inr d => exact hr d

section

variable {W : Type*} [TopologicalSpace W]

def lift (g₁ : C(K, W)) (g₂ : C(D, W)) (h : ∀ s : S, g₂ s = g₁ (f s)) : C(AdjunctionSpace S f, W) where
  toFun := Quot.lift (Sum.elim g₁ g₂) (by rintro _ _ ⟨s, rfl, rfl⟩; exact h s)
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

variable (g₁ : C(K, W)) (g₂ : C(D, W)) (h : ∀ s : S, g₂ s = g₁ (f s))

@[simp] lemma lift_inl (k : K) : lift S f g₁ g₂ h (inl S f k) = g₁ k := rfl
@[simp] lemma lift_inr (d : D) : lift S f g₁ g₂ h (inr S f d) = g₂ d := rfl
@[simp] lemma lift_mk (a : K ⊕ D) : lift S f g₁ g₂ h (mk S f a) = Sum.elim g₁ g₂ a := rfl

lemma lift_comp_inl : (lift S f g₁ g₂ h).comp (inl S f) = g₁ := rfl
lemma lift_comp_inr : (lift S f g₁ g₂ h).comp (inr S f) = g₂ := rfl

lemma hom_ext {u v : C(AdjunctionSpace S f, W)} (hl : u.comp (inl S f) = v.comp (inl S f))
    (hr : u.comp (inr S f) = v.comp (inr S f)) : u = v := by
  ext x
  induction x using AdjunctionSpace.ind with
  | hl k => exact DFunLike.congr_fun hl k
  | hr d => exact DFunLike.congr_fun hr d

end

def normalForm (a : K ⊕ D) : K ⊕ D :=
  match a with
  | Sum.inl k => Sum.inl k
  | Sum.inr d => @dite _ (d ∈ S) (Classical.propDecidable _) (fun h => Sum.inl (f ⟨d, h⟩)) (fun _ => Sum.inr d)

@[simp] lemma normalForm_inl (k : K) : normalForm S f (Sum.inl k) = Sum.inl k := rfl

lemma normalForm_inr_of_mem {d : D} (h : d ∈ S) : normalForm S f (Sum.inr d) = Sum.inl (f ⟨d, h⟩) := by
  simp only [normalForm]; rw [dif_pos h]

lemma normalForm_inr_of_not_mem {d : D} (h : d ∉ S) : normalForm S f (Sum.inr d) = Sum.inr d := by
  simp only [normalForm]; rw [dif_neg h]

lemma mk_normalForm (a : K ⊕ D) : mk S f (normalForm S f a) = mk S f a := by
  rcases a with k | d
  · rfl
  · by_cases h : d ∈ S
    · rw [normalForm_inr_of_mem S f h]; exact (inr_of_mem S f h).symm
    · rw [normalForm_inr_of_not_mem S f h]

lemma mk_eq_mk_iff {a b : K ⊕ D} : mk S f a = mk S f b ↔ normalForm S f a = normalForm S f b := by
  constructor
  · intro h
    have : ∀ a b, mk S f a = mk S f b → normalForm S f a = normalForm S f b := by
      intro a b hab
      have key : Quot.lift (normalForm S f) (by rintro _ _ ⟨s, rfl, rfl⟩; exact normalForm_inr_of_mem S f s.2)
          (mk S f a) = Quot.lift (normalForm S f) (by rintro _ _ ⟨s, rfl, rfl⟩; exact normalForm_inr_of_mem S f s.2)
          (mk S f b) := by rw [hab]
      exact key
    exact this a b h
  · intro h
    rw [← mk_normalForm S f a, ← mk_normalForm S f b, h]

lemma inl_injective : Injective (inl S f) := by
  intro k k' h
  have := (mk_eq_mk_iff S f).mp h
  simpa using this

@[simp] lemma inl_eq_inl {k k' : K} : inl S f k = inl S f k' ↔ k = k' := (inl_injective S f).eq_iff

lemma inr_eq_inl_iff {d : D} {k : K} : inr S f d = inl S f k ↔ ∃ h : d ∈ S, f ⟨d, h⟩ = k := by
  rw [← mk_inr, ← mk_inl, mk_eq_mk_iff, normalForm_inl]
  by_cases h : d ∈ S
  · rw [normalForm_inr_of_mem S f h]; simp [h]
  · rw [normalForm_inr_of_not_mem S f h]; simp [h]

lemma inr_eq_inr_iff {d d' : D} :
    inr S f d = inr S f d' ↔ d = d' ∨ ∃ (h : d ∈ S) (h' : d' ∈ S), f ⟨d, h⟩ = f ⟨d', h'⟩ := by
  rw [← mk_inr, ← mk_inr, mk_eq_mk_iff]
  by_cases h : d ∈ S <;> by_cases h' : d' ∈ S
  · rw [normalForm_inr_of_mem S f h, normalForm_inr_of_mem S f h']
    simp only [Sum.inl.injEq, h, h', exists_true_left]
    constructor
    · intro e; exact Or.inr e
    · rintro (rfl | e); rfl; exact e
  · rw [normalForm_inr_of_mem S f h, normalForm_inr_of_not_mem S f h']
    simp only [reduceCtorEq, h', IsEmpty.exists_iff, exists_false, or_false, false_iff]
    rintro rfl; exact h' h
  · rw [normalForm_inr_of_not_mem S f h, normalForm_inr_of_mem S f h']
    simp only [reduceCtorEq, h, IsEmpty.exists_iff, or_false, false_iff]
    rintro rfl; exact h h'
  · rw [normalForm_inr_of_not_mem S f h, normalForm_inr_of_not_mem S f h']
    simp [h]

lemma inr_injOn : InjOn (inr S f) Sᶜ := by
  intro d hd d' hd' h
  rcases (inr_eq_inr_iff S f).mp h with h | ⟨hS, -, -⟩
  · exact h
  · exact absurd hS hd

lemma inr_ne_inl {d : D} (hd : d ∉ S) (k : K) : inr S f d ≠ inl S f k := by
  rw [Ne, inr_eq_inl_iff]; rintro ⟨h, -⟩; exact hd h

lemma eq_inl_or_eq_inr (x : AdjunctionSpace S f) : (∃ k, x = inl S f k) ∨ ∃ d, d ∉ S ∧ x = inr S f d := by
  induction x using AdjunctionSpace.ind with
  | hl k => exact Or.inl ⟨k, rfl⟩
  | hr d =>
    by_cases h : d ∈ S
    · exact Or.inl ⟨f ⟨d, h⟩, inr_of_mem S f h⟩
    · exact Or.inr ⟨d, h, rfl⟩

lemma compl_range_inl : (range (inl S f))ᶜ = inr S f '' Sᶜ := by
  apply Subset.antisymm
  · intro x hx
    rcases eq_inl_or_eq_inr S f x with ⟨k, rfl⟩ | ⟨d, hd, rfl⟩
    · exact absurd ⟨k, rfl⟩ hx
    · exact ⟨d, hd, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩ ⟨k, hk⟩
    exact inr_ne_inl S f hd k hk.symm

lemma preimage_mk_image_inl (A : Set K) :
    mk S f ⁻¹' (inl S f '' A) = Sum.inl '' A ∪ Sum.inr '' (Subtype.val '' (f ⁻¹' A)) := by
  ext a
  rcases a with k | d
  · simp only [mem_preimage, mk_inl, mem_image, inl_eq_inl, exists_eq_right, mem_union,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
  · simp only [mem_preimage, mk_inr, mem_union, mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, Subtype.exists, exists_and_right, false_or]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨hd, hfd⟩ := (inr_eq_inl_iff S f).mp h.symm
      exact ⟨hd, by rw [hfd]; exact hk⟩
    · rintro ⟨hd, hk⟩
      exact ⟨_, hk, (inr_of_mem S f hd).symm⟩

lemma preimage_mk_image_inr {U : Set D} (hU : U ⊆ Sᶜ) : mk S f ⁻¹' (inr S f '' U) = Sum.inr '' U := by
  ext a
  rcases a with k | d
  · simp only [mem_preimage, mk_inl, mem_image, reduceCtorEq, and_false, exists_false, iff_false,
      not_exists, not_and]
    intro d hd h
    exact inr_ne_inl S f (hU hd) k h
  · simp only [mem_preimage, mk_inr, mem_image, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro ⟨d', hd', h⟩
      rcases (inr_eq_inr_iff S f).mp h with rfl | ⟨hS, -, -⟩
      · exact hd'
      · exact absurd hS (hU hd')
    · intro hd; exact ⟨d, hd, rfl⟩

lemma isClosedMap_inl_of_isClosed (hS : IsClosed S) : IsClosedMap (inl S f) := by
  intro A hA
  rw [← (isQuotientMap_mk S f).isClosed_preimage, preimage_mk_image_inl]
  refine (isClosedMap_inl A hA).union (isClosedMap_inr _ ?_)
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hA.preimage f.continuous)

lemma isClosedEmbedding_inl (hS : IsClosed S) : IsClosedEmbedding (inl S f) :=
  .of_continuous_injective_isClosedMap (inl S f).continuous (inl_injective S f)
    (isClosedMap_inl_of_isClosed S f hS)

lemma isClosed_range_inl_of_isClosed (hS : IsClosed S) : IsClosed (range (inl S f)) :=
  (isClosedEmbedding_inl S f hS).isClosed_range

lemma isOpen_image_inr {V : Set D} (hV : IsOpen V) (hVS : V ⊆ Sᶜ) : IsOpen (inr S f '' V) := by
  rw [← (isQuotientMap_mk S f).isOpen_preimage, preimage_mk_image_inr S f hVS]
  exact isOpenMap_inr _ hV

lemma isOpenEmbedding_restrict_compl_inr (hS : IsClosed S) : IsOpenEmbedding ((Sᶜ).restrict (inr S f)) := by
  refine .of_continuous_injective_isOpenMap ((inr S f).continuous.comp continuous_subtype_val)
    (inr_injOn S f).injective ?_
  intro U hU
  obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.mp hU
  have : (Sᶜ).restrict (inr S f) '' U = inr S f '' (V ∩ Sᶜ) := by
    subst hUV
    ext x
    simp only [mem_image, restrict_apply, mem_preimage, Subtype.exists, mem_compl_iff, mem_inter_iff,
      exists_and_left]
    constructor
    · rintro ⟨d, h1, h2, rfl⟩; exact ⟨d, ⟨by assumption, by assumption⟩, rfl⟩
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨d, by assumption, by assumption, rfl⟩
  rw [this]
  exact isOpen_image_inr S f (hV.inter hS.isOpen_compl) inter_subset_right

lemma isOpen_compl_range_inl (hS : IsClosed S) : IsOpen (range (inl S f))ᶜ :=
  (isClosed_range_inl_of_isClosed S f hS).isOpen_compl

instance instCompactSpaceAdjunctionSpace [CompactSpace K] [CompactSpace D] : CompactSpace (AdjunctionSpace S f) := by
  constructor
  rw [← (surjective_mk S f).range_eq]
  exact isCompact_range (continuous_mk S f)

lemma isClosed_singleton_inr [T1Space D] {d : D} (hd : d ∉ S) : IsClosed ({inr S f d} : Set _) := by
  rw [← (isQuotientMap_mk S f).isClosed_preimage, ← image_singleton,
    preimage_mk_image_inr S f (by simpa using hd)]
  exact isClosedMap_inr _ isClosed_singleton

theorem t1Space (hS : IsClosed S) [T1Space K] [T1Space D] : T1Space (AdjunctionSpace S f) := by
  constructor
  intro x
  rcases eq_inl_or_eq_inr S f x with ⟨k, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [← image_singleton]; exact isClosedMap_inl_of_isClosed S f hS _ isClosed_singleton
  · exact isClosed_singleton_inr S f hd

theorem exists_continuous_zero_one (hS : IsClosed S) [NormalSpace K] [T1Space K] [NormalSpace D]
    [T1Space D] {x y : AdjunctionSpace S f} (hxy : x ≠ y) :
    ∃ g : C(AdjunctionSpace S f, ℝ), g x = 0 ∧ g y = 1 := by
  classical
  haveI := t1Space S f hS
  set P : Set K := inl S f ⁻¹' {x} with hP
  set Q : Set K := inl S f ⁻¹' {y} with hQ
  have hPc : IsClosed P := isClosed_singleton.preimage (inl S f).continuous
  have hQc : IsClosed Q := isClosed_singleton.preimage (inl S f).continuous
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]; intro k hk hk'
    exact hxy ((mem_singleton_iff.mp hk).symm.trans (mem_singleton_iff.mp hk'))
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hPc hQc hPQ
  set P' : Set D := inr S f ⁻¹' {x} with hP'
  set Q' : Set D := inr S f ⁻¹' {y} with hQ'
  have hP'c : IsClosed P' := isClosed_singleton.preimage (inr S f).continuous
  have hQ'c : IsClosed Q' := isClosed_singleton.preimage (inr S f).continuous
  let w : D → ℝ := fun d => if h : d ∈ S then u (f ⟨d, h⟩) else if inr S f d = y then 1 else 0
  have hwS : ∀ d (h : d ∈ S), w d = u (f ⟨d, h⟩) := fun d h => by simp [w, h]
  have hwP' : ∀ d ∈ P', w d = 0 := by
    intro d hd
    have hx : inr S f d = x := hd
    by_cases h : d ∈ S
    · rw [hwS d h]
      apply hu0
      show inl S f (f ⟨d, h⟩) ∈ ({x} : Set _)
      rw [← inr_of_mem S f h]; exact hx
    · have : inr S f d ≠ y := by rw [hx]; exact hxy
      simp [w, h, this]
  have hwQ' : ∀ d ∈ Q', w d = 1 := by
    intro d hd
    have hy : inr S f d = y := hd
    by_cases h : d ∈ S
    · rw [hwS d h]
      apply hu1
      show inl S f (f ⟨d, h⟩) ∈ ({y} : Set _)
      rw [← inr_of_mem S f h]; exact hy
    · simp [w, h, hy]
  have hwT : ContinuousOn w (S ∪ (P' ∪ Q')) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS (hP'c.union hQ'c)
    · rw [continuousOn_iff_continuous_restrict]
      have : S.domRestrict w = fun s => u (f s) := by funext s; exact hwS s s.2
      rw [this]; fun_prop
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hP'c hQ'c
      · exact continuousOn_const.congr (fun d hd => hwP' d hd)
      · exact continuousOn_const.congr (fun d hd => hwQ' d hd)
  have hTc : IsClosed (S ∪ (P' ∪ Q')) := hS.union (hP'c.union hQ'c)
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hTc ⟨_, hwT.restrict⟩
  have hvw : ∀ d ∈ S ∪ (P' ∪ Q'), v d = w d := fun d hd => by
    have := DFunLike.congr_fun hv ⟨d, hd⟩; simpa using this
  refine ⟨lift S f u v (fun s => by rw [hvw s (Or.inl s.2), hwS s s.2]), ?_, ?_⟩
  · rcases eq_inl_or_eq_inr S f x with ⟨k, hk⟩ | ⟨d, hd, hdx⟩
    · rw [hk, lift_inl]; exact hu0 (show inl S f k ∈ ({x} : Set _) from hk.symm)
    · rw [hdx, lift_inr, hvw d (Or.inr (Or.inl (show inr S f d ∈ ({x} : Set _) from hdx.symm)))]
      exact hwP' d hdx.symm
  · rcases eq_inl_or_eq_inr S f y with ⟨k, hk⟩ | ⟨d, hd, hdy⟩
    · rw [hk, lift_inl]; exact hu1 (show inl S f k ∈ ({y} : Set _) from hk.symm)
    · rw [hdy, lift_inr, hvw d (Or.inr (Or.inr (show inr S f d ∈ ({y} : Set _) from hdy.symm)))]
      exact hwQ' d hdy.symm

theorem t2Space (hS : IsClosed S) [NormalSpace K] [T1Space K] [NormalSpace D] [T1Space D] :
    T2Space (AdjunctionSpace S f) := by
  constructor
  intro x y hxy
  obtain ⟨g, hgx, hgy⟩ := exists_continuous_zero_one S f hS hxy
  refine ⟨g ⁻¹' Iio (1/2), g ⁻¹' Ioi (1/2), isOpen_Iio.preimage g.continuous,
    isOpen_Ioi.preimage g.continuous, by simp [hgx], by simp [hgy]; norm_num, ?_⟩
  rw [Set.disjoint_left]
  intro z hz hz'
  simp only [mem_preimage, mem_Iio, mem_Ioi] at hz hz'
  linarith

end AdjunctionSpace

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
