import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression

open scoped unitInterval Topology
open Set

noncomputable section

universe u w

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

structure FaceSystem (Q : Type u) [TopologicalSpace Q] where
  Face : Type w
  [instFintypeFace : Fintype Face]
  carrier : Face → Set Q
  dim : Face → ℕ
  boundary : Face → Set Q
  dimBound : ℕ
  dim_le_dimBound : ∀ W, dim W ≤ dimBound
  isClosed_carrier : ∀ W, IsClosed (carrier W)
  boundary_subset_carrier : ∀ W, boundary W ⊆ carrier W
  isClosed_boundary : ∀ W, IsClosed (boundary W)
  homotopyExtensionRetraction : ∀ W, HomotopyExtensionRetraction ↥(carrier W) (Subtype.val ⁻¹' boundary W)
  exists_mem_carrier : ∀ q, ∃ W, q ∈ carrier W
  carrier_injective : ∀ W W', carrier W = carrier W' → W = W'
  dim_le_of_carrier_subset : ∀ W W', carrier W ⊆ carrier W' → dim W ≤ dim W'
  carrier_subset_boundary_of_ne : ∀ W W', carrier W ⊆ carrier W' → W ≠ W' → carrier W ⊆ boundary W'
  carrier_subset_of_mem_interior : ∀ W W' q, q ∈ carrier W → q ∉ boundary W → q ∈ carrier W' →
    carrier W ⊆ carrier W'
  exists_dim_lt_of_mem_boundary : ∀ W, ∀ q ∈ boundary W, ∃ W', dim W' < dim W ∧ q ∈ carrier W'

attribute [instance] FaceSystem.instFintypeFace

namespace FaceSystem

variable {Q : Type u} [TopologicalSpace Q] (F : FaceSystem Q)

def IsSubcomplex (𝓢 : Set F.Face) : Prop :=
  ∀ W ∈ 𝓢, ∀ W', F.carrier W' ⊆ F.carrier W → W' ∈ 𝓢

def support (𝓢 : Set F.Face) : Set Q := ⋃ W ∈ 𝓢, F.carrier W

lemma mem_support {𝓢 : Set F.Face} {q : Q} : q ∈ F.support 𝓢 ↔ ∃ W ∈ 𝓢, q ∈ F.carrier W := by
  simp [support]

lemma isClosed_support (𝓢 : Set F.Face) : IsClosed (F.support 𝓢) := by
  have : F.support 𝓢 = ⋃ W : {W // W ∈ 𝓢}, F.carrier W.1 := by
    ext q; simp [support]
  rw [this]; exact isClosed_iUnion_of_finite fun W => F.isClosed_carrier _

def relSkeleton (𝓢 : Set F.Face) (d : ℕ) : Set Q := F.support 𝓢 ∪ ⋃ (W : F.Face) (_ : F.dim W < d), F.carrier W

lemma support_subset_relSkeleton (𝓢 : Set F.Face) (d : ℕ) : F.support 𝓢 ⊆ F.relSkeleton 𝓢 d := subset_union_left

lemma carrier_subset_relSkeleton_of_dim_lt {𝓢 : Set F.Face} {d : ℕ} {W : F.Face} (h : F.dim W < d) :
    F.carrier W ⊆ F.relSkeleton 𝓢 d := fun q hq => Or.inr (mem_iUnion₂.2 ⟨W, h, hq⟩)

lemma relSkeleton_mono (𝓢 : Set F.Face) {d d' : ℕ} (h : d ≤ d') : F.relSkeleton 𝓢 d ⊆ F.relSkeleton 𝓢 d' := by
  rintro q (hq | hq)
  · exact Or.inl hq
  · obtain ⟨W, hW, hqW⟩ := mem_iUnion₂.1 hq
    exact Or.inr (mem_iUnion₂.2 ⟨W, lt_of_lt_of_le hW h, hqW⟩)

lemma isClosed_relSkeleton (𝓢 : Set F.Face) (d : ℕ) : IsClosed (F.relSkeleton 𝓢 d) := by
  refine (F.isClosed_support 𝓢).union ?_
  have : (⋃ (W : F.Face) (_ : F.dim W < d), F.carrier W) = ⋃ W : {W // F.dim W < d}, F.carrier W.1 := by
    ext q; simp
  rw [this]; exact isClosed_iUnion_of_finite fun W => F.isClosed_carrier _

lemma relSkeleton_dimBound_add_one (𝓢 : Set F.Face) : F.relSkeleton 𝓢 (F.dimBound + 1) = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨W, hW⟩ := F.exists_mem_carrier q
  exact F.carrier_subset_relSkeleton_of_dim_lt (Nat.lt_succ_of_le (F.dim_le_dimBound W)) hW

lemma boundary_subset_relSkeleton_dim (𝓢 : Set F.Face) (W : F.Face) : F.boundary W ⊆ F.relSkeleton 𝓢 (F.dim W) := by
  intro q hq
  obtain ⟨W', hW', hq'⟩ := F.exists_dim_lt_of_mem_boundary W q hq
  exact F.carrier_subset_relSkeleton_of_dim_lt hW' hq'

lemma mem_boundary_of_mem_relSkeleton {𝓢 : Set F.Face} (h𝓢 : F.IsSubcomplex 𝓢) {W : F.Face} (hW : W ∉ 𝓢)
    {q : Q} (hqW : q ∈ F.carrier W) (hq : q ∈ F.relSkeleton 𝓢 (F.dim W)) : q ∈ F.boundary W := by
  by_contra hqb
  rcases hq with hq | hq
  · obtain ⟨W', hW'𝓢, hq'⟩ := F.mem_support.1 hq
    exact hW (h𝓢 W' hW'𝓢 W (F.carrier_subset_of_mem_interior W W' q hqW hqb hq'))
  · obtain ⟨W', hW', hq'⟩ := mem_iUnion₂.1 hq
    have hsub := F.carrier_subset_of_mem_interior W W' q hqW hqb hq'
    exact absurd (F.dim_le_of_carrier_subset W W' hsub) (not_le.2 hW')

lemma eq_of_mem_carrier_of_notMem_boundary {W W' : F.Face} (hd : F.dim W = F.dim W') {q : Q} (hqW : q ∈ F.carrier W)
    (hqb : q ∉ F.boundary W) (hq' : q ∈ F.carrier W') : W = W' := by
  have hsub := F.carrier_subset_of_mem_interior W W' q hqW hqb hq'
  by_contra hne
  have := F.carrier_subset_boundary_of_ne W W' hsub hne hqW
  obtain ⟨W'', hW'', hq''⟩ := F.exists_dim_lt_of_mem_boundary W' q this
  have := F.dim_le_of_carrier_subset W W'' (F.carrier_subset_of_mem_interior W W'' q hqW hqb hq'')
  omega

structure RelSkeletonExtension (𝓢 : Set F.Face) {X : Type*} [TopologicalSpace X] (f : C(Q, X))
    (h : I × Q → X) (d : ℕ) where
  homotopy : I × Q → X
  continuousOn : ContinuousOn homotopy {z | z.2 ∈ F.relSkeleton 𝓢 d}
  apply_zero : ∀ q ∈ F.relSkeleton 𝓢 d, homotopy (0, q) = f q
  apply_of_mem_supp : ∀ t, ∀ q ∈ F.support 𝓢, homotopy (t, q) = h (t, q)
  mem_image_of_mem_carrier : ∀ (V : F.Face) (t : I) (q : Q), q ∈ F.carrier V → q ∈ F.relSkeleton 𝓢 d →
    homotopy (t, q) ∈ f '' F.carrier V ∪ h '' {z | z.2 ∈ F.carrier V ∩ F.support 𝓢}

variable {X : Type*} [TopologicalSpace X]

def relSkeletonExtensionZero (𝓢 : Set F.Face) (f : C(Q, X)) (h : I × Q → X)
    (hh : ContinuousOn h {z | z.2 ∈ F.support 𝓢}) (h0 : ∀ q ∈ F.support 𝓢, h (0, q) = f q) :
    F.RelSkeletonExtension 𝓢 f h 0 where
  homotopy := h
  continuousOn := by
    have : F.relSkeleton 𝓢 0 = F.support 𝓢 := by simp [relSkeleton]
    rw [this]; exact hh
  apply_zero q hq := by
    have : F.relSkeleton 𝓢 0 = F.support 𝓢 := by simp [relSkeleton]
    rw [this] at hq; exact h0 q hq
  apply_of_mem_supp _ _ _ := rfl
  mem_image_of_mem_carrier V t q hqV hq := by
    have : F.relSkeleton 𝓢 0 = F.support 𝓢 := by simp [relSkeleton]
    rw [this] at hq
    exact Or.inr ⟨(t, q), ⟨hqV, hq⟩, rfl⟩

def relSkeletonExtensionSucc {𝓢 : Set F.Face} (h𝓢 : F.IsSubcomplex 𝓢) {f : C(Q, X)} {h : I × Q → X} {d : ℕ}
    (D : F.RelSkeletonExtension 𝓢 f h d) : F.RelSkeletonExtension 𝓢 f h (d + 1) := by
  classical
  have hbd : ∀ W : F.Face, F.dim W = d → Subtype.val ⁻¹' F.boundary W ⊆
      {q : ↥(F.carrier W) | (q : Q) ∈ F.relSkeleton 𝓢 d} := fun W hW q hq =>
    (hW ▸ F.boundary_subset_relSkeleton_dim 𝓢 W) hq
  let fW : ∀ W : F.Face, C(↥(F.carrier W), X) := fun W => ⟨fun q => f q, f.continuous.comp continuous_subtype_val⟩
  let hW : ∀ W : F.Face, I × ↥(F.carrier W) → X := fun W z => D.homotopy (z.1, (z.2 : Q))
  have hWc : ∀ W : F.Face, F.dim W = d →
      ContinuousOn (hW W) {z | z.2 ∈ Subtype.val ⁻¹' F.boundary W} := fun W hWd =>
    D.continuousOn.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun z hz => hbd W hWd hz
  have hWcompat : ∀ W : F.Face, F.dim W = d → ∀ b ∈ Subtype.val ⁻¹' F.boundary W, hW W (0, b) = fW W b :=
    fun W hWd b hb => D.apply_zero _ (hbd W hWd hb)
  let E : ∀ W : F.Face, F.dim W = d → C(I × ↥(F.carrier W), X) := fun W hWd =>
    (F.homotopyExtensionRetraction W).homotopyExtension ((F.isClosed_boundary W).preimage continuous_subtype_val) (fW W) (hW W) (hWc W hWd)
      (hWcompat W hWd)
  have hE0 : ∀ W hWd q, E W hWd (0, q) = f q := fun W hWd q =>
    (F.homotopyExtensionRetraction W).homotopyExtension_apply_zero _ _ _ _ (hWcompat W hWd) q
  have hEb : ∀ W hWd t (q : ↥(F.carrier W)), (q : Q) ∈ F.boundary W → E W hWd (t, q) = D.homotopy (t, q) :=
    fun W hWd t q hq => (F.homotopyExtensionRetraction W).homotopyExtension_apply_of_mem _ _ _ _ (hWcompat W hWd) t hq
  have hEloc : ∀ W hWd (z : I × ↥(F.carrier W)),
      E W hWd z ∈ f '' F.carrier W ∪ D.homotopy '' {z | z.2 ∈ F.boundary W} := fun W hWd z =>
    (F.homotopyExtensionRetraction W).homotopyExtension_induction (P := fun x => x ∈ f '' F.carrier W ∪ D.homotopy '' {z | z.2 ∈ F.boundary W})
      _ _ _ _ (hWcompat W hWd) (fun q => Or.inl ⟨q, q.2, rfl⟩)
      (fun t b hb => Or.inr ⟨(t, (b : Q)), hb, rfl⟩) z
  let Hn : I × Q → X := fun z =>
    if z.2 ∈ F.relSkeleton 𝓢 d then D.homotopy z
    else if hx : ∃ W : F.Face, F.dim W = d ∧ z.2 ∈ F.carrier W then
      E hx.choose hx.choose_spec.1 (z.1, ⟨z.2, hx.choose_spec.2⟩)
    else D.homotopy z
  have hHn_face : ∀ (W : F.Face) (hWd : F.dim W = d), W ∉ 𝓢 → ∀ t (q : Q) (hq : q ∈ F.carrier W),
      Hn (t, q) = E W hWd (t, ⟨q, hq⟩) := by
    intro W hWd hW𝓢 t q hq
    by_cases hst : q ∈ F.relSkeleton 𝓢 d
    · simp only [Hn, hst, if_true]
      exact (hEb W hWd t ⟨q, hq⟩ (F.mem_boundary_of_mem_relSkeleton h𝓢 hW𝓢 hq (hWd ▸ hst))).symm
    · have hx : ∃ W : F.Face, F.dim W = d ∧ q ∈ F.carrier W := ⟨W, hWd, hq⟩
      simp only [Hn, hst, if_false, hx, dif_pos]
      have hqb : q ∉ F.boundary W := fun hb => hst (hWd ▸ F.boundary_subset_relSkeleton_dim 𝓢 W hb)
      have heq : hx.choose = W :=
        (F.eq_of_mem_carrier_of_notMem_boundary (hWd.trans hx.choose_spec.1.symm) hq hqb hx.choose_spec.2)  |>.symm
      have : ∀ (W₁ : F.Face) (h₁ : F.dim W₁ = d) (hq₁ : q ∈ F.carrier W₁), W₁ = W →
          E W₁ h₁ (t, ⟨q, hq₁⟩) = E W hWd (t, ⟨q, hq⟩) := by
        rintro W₁ h₁ hq₁ rfl; rfl
      exact this hx.choose hx.choose_spec.1 hx.choose_spec.2 heq
  have hHn_eq : ∀ t, ∀ q ∈ F.relSkeleton 𝓢 d, Hn (t, q) = D.homotopy (t, q) := fun t q hq => by
    simp only [Hn, hq, if_true]
  have hstage : F.relSkeleton 𝓢 (d + 1) = F.relSkeleton 𝓢 d ∪ ⋃ (W : {W : F.Face // F.dim W = d ∧ W ∉ 𝓢}), F.carrier W.1 := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact Or.inl (Or.inl hq)
      · obtain ⟨W, hW, hqW⟩ := mem_iUnion₂.1 hq
        by_cases hWd : F.dim W = d
        · by_cases hW𝓢 : W ∈ 𝓢
          · exact Or.inl (Or.inl (F.mem_support.2 ⟨W, hW𝓢, hqW⟩))
          · exact Or.inr (mem_iUnion.2 ⟨⟨W, hWd, hW𝓢⟩, hqW⟩)
        · exact Or.inl (F.carrier_subset_relSkeleton_of_dim_lt (by omega) hqW)
    · rintro (hq | hq)
      · exact F.relSkeleton_mono 𝓢 (Nat.le_succ d) hq
      · obtain ⟨W, hqW⟩ := mem_iUnion.1 hq
        exact F.carrier_subset_relSkeleton_of_dim_lt (by rw [W.2.1]; exact Nat.lt_succ_self d) hqW
  refine { homotopy := Hn, continuousOn := ?_, apply_zero := ?_, apply_of_mem_supp := ?_, mem_image_of_mem_carrier := ?_ }
  · have hset : {z : I × Q | z.2 ∈ F.relSkeleton 𝓢 (d + 1)} =
        {z | z.2 ∈ F.relSkeleton 𝓢 d} ∪ ⋃ (W : {W : F.Face // F.dim W = d ∧ W ∉ 𝓢}), {z | z.2 ∈ F.carrier W.1} := by
      ext z; rw [hstage]; simp
    rw [hset]
    refine (D.continuousOn.congr fun z hz => hHn_eq z.1 z.2 hz).union_of_isClosed ?_
      ((F.isClosed_relSkeleton 𝓢 d).preimage continuous_snd) ?_
    · refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
        (fun W => (F.isClosed_carrier W.1).preimage continuous_snd) (fun W => ?_)
      rw [continuousOn_iff_continuous_restrict]
      have : {z : I × Q | z.2 ∈ F.carrier W.1}.domRestrict (fun z => Hn (z.1, z.2)) =
          fun z => E W.1 W.2.1 (z.1.1, ⟨z.1.2, z.2⟩) := funext fun z => hHn_face W.1 W.2.1 W.2.2 _ _ z.2
      rw [this]
      exact (E W.1 W.2.1).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    · exact isClosed_iUnion_of_finite fun W => (F.isClosed_carrier W.1).preimage continuous_snd
  · intro q hq
    rw [hstage] at hq
    rcases hq with hq | hq
    · rw [hHn_eq 0 q hq]; exact D.apply_zero q hq
    · obtain ⟨W, hqW⟩ := mem_iUnion.1 hq
      rw [hHn_face W.1 W.2.1 W.2.2 0 q hqW]; exact hE0 W.1 W.2.1 ⟨q, hqW⟩
  · intro t q hq
    rw [hHn_eq t q (F.support_subset_relSkeleton 𝓢 d hq)]; exact D.apply_of_mem_supp t q hq
  · intro V t q hqV hq
    by_cases hst : q ∈ F.relSkeleton 𝓢 d
    · rw [hHn_eq t q hst]; exact D.mem_image_of_mem_carrier V t q hqV hst
    · rw [hstage] at hq
      obtain ⟨W, hqW⟩ := mem_iUnion.1 (hq.resolve_left hst)
      rw [hHn_face W.1 W.2.1 W.2.2 t q hqW]
      have hqb : q ∉ F.boundary W.1 := fun hb => hst (W.2.1 ▸ F.boundary_subset_relSkeleton_dim 𝓢 W.1 hb)
      have hWV : F.carrier W.1 ⊆ F.carrier V := F.carrier_subset_of_mem_interior W.1 V q hqW hqb hqV
      rcases hEloc W.1 W.2.1 (t, ⟨q, hqW⟩) with h1 | ⟨z, hz, hzq⟩
      · exact Or.inl (image_mono hWV h1)
      · rw [← hzq]
        have hz2 : z.2 ∈ F.relSkeleton 𝓢 d := W.2.1 ▸ F.boundary_subset_relSkeleton_dim 𝓢 W.1 hz
        have := D.mem_image_of_mem_carrier V z.1 z.2 (hWV (F.boundary_subset_carrier W.1 hz)) hz2
        exact this

noncomputable def relSkeletonExtensionFamily {𝓢 : Set F.Face} (h𝓢 : F.IsSubcomplex 𝓢) (f : C(Q, X)) (h : I × Q → X)
    (hh : ContinuousOn h {z | z.2 ∈ F.support 𝓢}) (h0 : ∀ q ∈ F.support 𝓢, h (0, q) = f q) :
    ∀ d, F.RelSkeletonExtension 𝓢 f h d
  | 0 => F.relSkeletonExtensionZero 𝓢 f h hh h0
  | d + 1 => F.relSkeletonExtensionSucc h𝓢 (relSkeletonExtensionFamily h𝓢 f h hh h0 d)

theorem exists_homotopy_extension_of_isSubcomplex {𝓢 : Set F.Face} (h𝓢 : F.IsSubcomplex 𝓢) (f : C(Q, X)) (h : I × Q → X)
    (hh : ContinuousOn h {z | z.2 ∈ F.support 𝓢}) (h0 : ∀ q ∈ F.support 𝓢, h (0, q) = f q) :
    ∃ H : C(I × Q, X), (∀ q, H (0, q) = f q) ∧ (∀ t, ∀ q ∈ F.support 𝓢, H (t, q) = h (t, q)) ∧
      ∀ (V : F.Face) (t : I) (q : Q), q ∈ F.carrier V →
        H (t, q) ∈ f '' F.carrier V ∪ h '' {z | z.2 ∈ F.carrier V ∩ F.support 𝓢} := by
  let D := F.relSkeletonExtensionFamily h𝓢 f h hh h0 (F.dimBound + 1)
  have htop := F.relSkeleton_dimBound_add_one 𝓢
  have hc : Continuous D.homotopy := by
    rw [← continuousOn_univ]
    have : {z : I × Q | z.2 ∈ F.relSkeleton 𝓢 (F.dimBound + 1)} = univ := by rw [htop]; simp
    rw [← this]; exact D.continuousOn
  refine ⟨⟨D.homotopy, hc⟩, fun q => D.apply_zero q (htop ▸ mem_univ q), D.apply_of_mem_supp, fun V t q hqV => ?_⟩
  exact D.mem_image_of_mem_carrier V t q hqV (htop ▸ mem_univ q)

end FaceSystem

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
