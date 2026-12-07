import ClassicalDifferentialTopology.ClassicalTopology.CoveringSpace.InfiniteCyclicCover
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Convex.Basic

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusOpenCover

open ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

variable {F : Type*} [TopologicalSpace F] (φ : F ≃ₜ F)

lemma coe_add_intCast (t : ℝ) (z : ℤ) : ((t + z : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

def projToCircle : C(TwistedProductQuotient φ, AddCircle (1 : ℝ)) where
  toFun := Quotient.lift (fun p : ProductCoveringSpace φ => (((p : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ))) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    show ((((n +ᵥ b : ProductCoveringSpace φ) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [coe_vadd_snd, coe_add_intCast])
  continuous_toFun := continuous_quot_lift _
    (by change Continuous fun p : F × ℝ => ((p.2 : ℝ) : AddCircle (1 : ℝ)); fun_prop)

@[simp] lemma projToCircle_mk (p : ProductCoveringSpace φ) :
    projToCircle φ (TwistedProductQuotient.mk φ p) = (((p : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)) := rfl

def normalizeAt (c : ℝ) (p : ProductCoveringSpace φ) : ProductCoveringSpace φ := (-⌊(p : F × ℝ).2 - c⌋) +ᵥ p

lemma normalizeAt_snd (c : ℝ) (p : ProductCoveringSpace φ) :
    ((normalizeAt φ c p : ProductCoveringSpace φ) : F × ℝ).2 = (p : F × ℝ).2 - ⌊(p : F × ℝ).2 - c⌋ := by
  rw [normalizeAt, coe_vadd_snd]; push_cast; ring

lemma normalizeAt_snd_mem (c : ℝ) (p : ProductCoveringSpace φ) :
    ((normalizeAt φ c p : ProductCoveringSpace φ) : F × ℝ).2 ∈ Ico c (c + 1) := by
  rw [normalizeAt_snd]
  constructor
  · linarith [Int.floor_le ((p : F × ℝ).2 - c)]
  · linarith [Int.lt_floor_add_one ((p : F × ℝ).2 - c)]

lemma normalizeAt_eq_neg_vadd_of_mem (c : ℝ) (p : ProductCoveringSpace φ) (n : ℤ)
    (h : (p : F × ℝ).2 - c ∈ Ico (n : ℝ) (n + 1)) : normalizeAt φ c p = (-n) +ᵥ p := by
  rw [normalizeAt, (Int.floor_eq_iff.mpr h : ⌊(p : F × ℝ).2 - c⌋ = n)]

lemma normalizeAt_eq_self (c : ℝ) (p : ProductCoveringSpace φ) (h : (p : F × ℝ).2 ∈ Ico c (c + 1)) :
    normalizeAt φ c p = p := by
  rw [normalizeAt_eq_neg_vadd_of_mem φ c p 0 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩,
    neg_zero, zero_vadd]

lemma normalizeAt_vadd (c : ℝ) (n : ℤ) (p : ProductCoveringSpace φ) : normalizeAt φ c (n +ᵥ p) = normalizeAt φ c p := by
  rw [normalizeAt, normalizeAt, coe_vadd_snd, add_sub_right_comm, Int.floor_add_intCast, neg_add, add_vadd,
    ← add_vadd (-(n : ℤ)) n p, neg_add_cancel, zero_vadd]

lemma mk_vadd (n : ℤ) (p : ProductCoveringSpace φ) : TwistedProductQuotient.mk φ (n +ᵥ p) = TwistedProductQuotient.mk φ p :=
  (TwistedProductQuotient.mk_eq_mk_iff φ).mpr ⟨n, rfl⟩

lemma mk_normalizeAt (c : ℝ) (p : ProductCoveringSpace φ) : TwistedProductQuotient.mk φ (normalizeAt φ c p) = TwistedProductQuotient.mk φ p :=
  mk_vadd φ _ p

lemma continuousAt_normalizeAt (c : ℝ) (p : ProductCoveringSpace φ) (h : Int.fract ((p : F × ℝ).2 - c) ≠ 0) :
    ContinuousAt (normalizeAt φ c) p := by
  set n := ⌊(p : F × ℝ).2 - c⌋ with hn
  have hlt : (n : ℝ) < (p : F × ℝ).2 - c := by
    rcases (Int.floor_le ((p : F × ℝ).2 - c)).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (by rw [Int.fract, ← hn, ← heq, sub_self]) h
  have hopen : IsOpen {q : ProductCoveringSpace φ | (q : F × ℝ).2 - c ∈ Ioo (n : ℝ) (n + 1)} :=
    isOpen_Ioo.preimage (by change Continuous fun q : F × ℝ => q.2 - c; fun_prop)
  have hmem : p ∈ {q : ProductCoveringSpace φ | (q : F × ℝ).2 - c ∈ Ioo (n : ℝ) (n + 1)} :=
    ⟨hlt, Int.lt_floor_add_one _⟩
  refine ((continuous_const_vadd (-n)).continuousAt (x := p)).congr
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun q hq => ?_)
  exact (normalizeAt_eq_neg_vadd_of_mem φ c q n ⟨hq.1.le, hq.2⟩).symm

def liftToCover (c : ℝ) : TwistedProductQuotient φ → ProductCoveringSpace φ :=
  Quotient.lift (normalizeAt φ c) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    exact normalizeAt_vadd φ c n b)

@[simp] lemma liftToCover_mk (c : ℝ) (p : ProductCoveringSpace φ) : liftToCover φ c (TwistedProductQuotient.mk φ p) = normalizeAt φ c p := rfl

@[simp] lemma mk_liftToCover (c : ℝ) (x : TwistedProductQuotient φ) : TwistedProductQuotient.mk φ (liftToCover φ c x) = x := by
  induction x using Quotient.ind with
  | _ p => exact mk_normalizeAt φ c p

lemma liftToCover_snd_mem (c : ℝ) (x : TwistedProductQuotient φ) : ((liftToCover φ c x : ProductCoveringSpace φ) : F × ℝ).2 ∈ Ico c (c + 1) := by
  induction x using Quotient.ind with
  | _ p => exact normalizeAt_snd_mem φ c p

lemma projToCircle_eq_coe_liftToCover_snd (c : ℝ) (x : TwistedProductQuotient φ) :
    projToCircle φ x = ((((liftToCover φ c x : ProductCoveringSpace φ) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)) := by
  conv_lhs => rw [← mk_liftToCover φ c x]
  rfl

lemma liftToCover_mk_of_mem (c : ℝ) (p : ProductCoveringSpace φ) (h : (p : F × ℝ).2 ∈ Ico c (c + 1)) :
    liftToCover φ c (TwistedProductQuotient.mk φ p) = p :=
  normalizeAt_eq_self φ c p h

def band (c a b : ℝ) : Set (TwistedProductQuotient φ) := {x | ((liftToCover φ c x : ProductCoveringSpace φ) : F × ℝ).2 ∈ Ioo a b}

lemma mem_band_iff (c a b : ℝ) (x : TwistedProductQuotient φ) :
    x ∈ band φ c a b ↔ ((liftToCover φ c x : ProductCoveringSpace φ) : F × ℝ).2 ∈ Ioo a b := Iff.rfl

lemma mk_mem_band_iff (c a b : ℝ) (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ band φ c a b ↔ (p : F × ℝ).2 - ⌊(p : F × ℝ).2 - c⌋ ∈ Ioo a b := by
  rw [mem_band_iff, liftToCover_mk, normalizeAt_snd]

lemma mk_mem_band_of_mem {c a b : ℝ} (hca : c ≤ a) (hbc : b ≤ c + 1) (p : ProductCoveringSpace φ)
    (h : (p : F × ℝ).2 ∈ Ioo a b) : TwistedProductQuotient.mk φ p ∈ band φ c a b := by
  rw [mem_band_iff, liftToCover_mk_of_mem φ c p ⟨by linarith [h.1], by linarith [h.2]⟩]
  exact h

lemma band_mono {c a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : band φ c a b ⊆ band φ c a' b' :=
  fun _ hx => ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩

lemma mem_band_self_iff (c : ℝ) (x : TwistedProductQuotient φ) :
    x ∈ band φ c c (c + 1) ↔ projToCircle φ x ≠ ((c : ℝ) : AddCircle (1 : ℝ)) := by
  have hmem := liftToCover_snd_mem φ c x
  rw [mem_band_iff, projToCircle_eq_coe_liftToCover_snd φ c, Ne,
    AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨zero_lt_one' ℝ⟩) hmem ⟨le_rfl, by linarith⟩]
  constructor
  · rintro ⟨h1, -⟩ h; exact h1.ne' h
  · intro h; exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h), hmem.2⟩

lemma isOpen_band_self (c : ℝ) : IsOpen (band φ c c (c + 1)) := by
  have : band φ c c (c + 1) = projToCircle φ ⁻¹' {((c : ℝ) : AddCircle (1 : ℝ))}ᶜ := by
    ext x; exact mem_band_self_iff φ c x
  rw [this]
  exact isOpen_compl_singleton.preimage (projToCircle φ).continuous

lemma mk_mem_band_self_iff (c : ℝ) (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ band φ c c (c + 1) ↔ Int.fract ((p : F × ℝ).2 - c) ≠ 0 := by
  rw [mk_mem_band_iff, Int.fract]
  have h1 := Int.floor_le ((p : F × ℝ).2 - c)
  have h2 := Int.lt_floor_add_one ((p : F × ℝ).2 - c)
  constructor
  · rintro ⟨ha, -⟩ h0; linarith
  · intro h0
    refine ⟨?_, by linarith⟩
    rcases h1.lt_or_eq with hlt | heq
    · linarith
    · exact absurd (by linarith) h0

theorem continuousOn_liftToCover (c : ℝ) : ContinuousOn (liftToCover φ c) (band φ c c (c + 1)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : IsQuotientMap ((band φ c c (c + 1)).restrictPreimage (TwistedProductQuotient.mk φ)) :=
    (TwistedProductQuotient.isAddQuotientCoveringMap_mk φ).toIsQuotientMap.restrictPreimage_isOpen
      (isOpen_band_self φ c)
  rw [hq.continuous_iff]
  have : (band φ c c (c + 1)).domRestrict (liftToCover φ c) ∘
      (band φ c c (c + 1)).restrictPreimage (TwistedProductQuotient.mk φ) =
        (normalizeAt φ c) ∘ Subtype.val := rfl
  rw [this]
  exact ContinuousOn.comp_continuous (s := TwistedProductQuotient.mk φ ⁻¹' band φ c c (c + 1))
    (continuousOn_of_forall_continuousAt fun p hp =>
      continuousAt_normalizeAt φ c p ((mk_mem_band_self_iff φ c p).mp hp))
    continuous_subtype_val (fun p => p.2)

lemma band_subset_self {c a b : ℝ} (hca : c ≤ a) (hbc : b ≤ c + 1) :
    band φ c a b ⊆ band φ c c (c + 1) := band_mono φ hca hbc

lemma isOpen_band {c a b : ℝ} (hca : c ≤ a) (hbc : b ≤ c + 1) : IsOpen (band φ c a b) := by
  have h := (continuousOn_liftToCover φ c).isOpen_inter_preimage (isOpen_band_self φ c)
    (isOpen_Ioo.preimage (by change Continuous fun q : F × ℝ => q.2; fun_prop) :
      IsOpen {q : ProductCoveringSpace φ | (q : F × ℝ).2 ∈ Ioo a b})
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨band_subset_self φ hca hbc hx, hx⟩, fun hx => hx.2⟩

section

variable {c a b : ℝ} (hca : c ≤ a) (hbc : b ≤ c + 1) (ℓ : ℝ) (hℓ : ℓ ∈ Ioo a b)

def bandRetraction : C(↥(band φ c a b), F) where
  toFun x := ((liftToCover φ c x.1 : ProductCoveringSpace φ) : F × ℝ).1
  continuous_toFun := by
    have h1 : Continuous fun x : ↥(band φ c a b) => liftToCover φ c x.1 :=
      (continuousOn_liftToCover φ c).comp_continuous continuous_subtype_val
        fun x => band_subset_self φ hca hbc x.2
    exact (continuous_fst : Continuous fun q : F × ℝ => q.1).comp h1

@[simp] lemma bandRetraction_apply (x : ↥(band φ c a b)) :
    bandRetraction φ hca hbc x = ((liftToCover φ c x.1 : ProductCoveringSpace φ) : F × ℝ).1 := rfl

include hca hbc hℓ in
lemma mk_toCover_mem_band (y : F) : TwistedProductQuotient.mk φ (toCover φ (y, ℓ)) ∈ band φ c a b :=
  mk_mem_band_of_mem φ hca hbc _ hℓ

def fibreInclusionBand : C(F, ↥(band φ c a b)) where
  toFun y := ⟨TwistedProductQuotient.mk φ (toCover φ (y, ℓ)), mk_toCover_mem_band φ hca hbc ℓ hℓ y⟩
  continuous_toFun := ((fibreInclusion φ ℓ).continuous).subtype_mk _

@[simp] lemma fibreInclusionBand_coe (y : F) :
    ((fibreInclusionBand φ hca hbc ℓ hℓ y : ↥(band φ c a b)) : TwistedProductQuotient φ) =
      TwistedProductQuotient.mk φ (toCover φ (y, ℓ)) := rfl

lemma bandRetraction_fibreInclusionBand (y : F) : bandRetraction φ hca hbc (fibreInclusionBand φ hca hbc ℓ hℓ y) = y := by
  rw [bandRetraction_apply, fibreInclusionBand_coe,
    liftToCover_mk_of_mem φ c _ ⟨(by linarith [hℓ.1] : c ≤ ℓ), (by linarith [hℓ.2] : ℓ < c + 1)⟩]
  rfl

def bandHomotopy : ContinuousMap.Homotopy (ContinuousMap.id ↥(band φ c a b))
    ((fibreInclusionBand φ hca hbc ℓ hℓ).comp (bandRetraction φ hca hbc)) where
  toFun sx := ⟨TwistedProductQuotient.mk φ (toCover φ
      (((liftToCover φ c sx.2.1 : ProductCoveringSpace φ) : F × ℝ).1,
        (1 - (sx.1 : ℝ)) * ((liftToCover φ c sx.2.1 : ProductCoveringSpace φ) : F × ℝ).2 + (sx.1 : ℝ) * ℓ)),
      mk_mem_band_of_mem φ hca hbc _ (by
        have ht := sx.2.2
        rw [mem_band_iff] at ht
        exact (convex_Ioo a b) ht hℓ (sub_nonneg.mpr sx.1.2.2) sx.1.2.1 (sub_add_cancel 1 _))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((TwistedProductQuotient.continuous_mk φ).comp ?_) _
    have h1 : Continuous fun sx : unitInterval × ↥(band φ c a b) => liftToCover φ c sx.2.1 :=
      (continuousOn_liftToCover φ c).comp_continuous (continuous_subtype_val.comp continuous_snd)
        fun sx => band_subset_self φ hca hbc sx.2.2
    change Continuous fun sx : unitInterval × ↥(band φ c a b) =>
      ((((liftToCover φ c sx.2.1 : ProductCoveringSpace φ) : F × ℝ).1,
        (1 - (sx.1 : ℝ)) * ((liftToCover φ c sx.2.1 : ProductCoveringSpace φ) : F × ℝ).2 + (sx.1 : ℝ) * ℓ) : F × ℝ)
    have h2 : Continuous fun sx : unitInterval × ↥(band φ c a b) => ((liftToCover φ c sx.2.1 : ProductCoveringSpace φ) : F × ℝ) := h1
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    change TwistedProductQuotient.mk φ (toCover φ (_, (1 - 0) * _ + 0 * ℓ)) = x.1
    rw [sub_zero, one_mul, zero_mul, add_zero]
    exact mk_liftToCover φ c x.1
  map_one_left x := by
    apply Subtype.ext
    change TwistedProductQuotient.mk φ (toCover φ (_, (1 - 1) * _ + 1 * ℓ)) = _
    rw [sub_self, zero_mul, one_mul, zero_add]
    rfl

def bandHomotopyEquivFibre : ↥(band φ c a b) ≃ₕ F where
  toFun := bandRetraction φ hca hbc
  invFun := fibreInclusionBand φ hca hbc ℓ hℓ
  left_inv := ⟨(bandHomotopy φ hca hbc ℓ hℓ).symm⟩
  right_inv := by
    rw [show (bandRetraction φ hca hbc).comp (fibreInclusionBand φ hca hbc ℓ hℓ) = ContinuousMap.id F from by
      ext y; exact bandRetraction_fibreInclusionBand φ hca hbc ℓ hℓ y]

@[simp] lemma bandHomotopyEquivFibre_toFun : (bandHomotopyEquivFibre φ hca hbc ℓ hℓ).toFun = bandRetraction φ hca hbc := rfl
@[simp] lemma bandHomotopyEquivFibre_invFun : (bandHomotopyEquivFibre φ hca hbc ℓ hℓ).invFun = fibreInclusionBand φ hca hbc ℓ hℓ := rfl

end

lemma floor_add_half_of_fract_lt {t : ℝ} (h : Int.fract t < 1 / 2) : ⌊t + 1 / 2⌋ = ⌊t⌋ := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le t
  rw [Int.fract] at h
  constructor <;> linarith

lemma floor_add_half_of_le_fract {t : ℝ} (h : 1 / 2 ≤ Int.fract t) : ⌊t + 1 / 2⌋ = ⌊t⌋ + 1 := by
  rw [Int.floor_eq_iff]
  have h2 := Int.lt_floor_add_one t
  rw [Int.fract] at h
  push_cast
  constructor <;> linarith

lemma sub_neg_half_eq_add_half (t : ℝ) : t - -1 / 2 = t + 1 / 2 := by ring

abbrev bandAwayFromHalf : Set (TwistedProductQuotient φ) := band φ (-1 / 2) (-1 / 2) (1 / 2)
abbrev bandAwayFromZero : Set (TwistedProductQuotient φ) := band φ 0 0 1
abbrev lowerHalfBand : Set (TwistedProductQuotient φ) := band φ 0 0 (1 / 2)
abbrev upperHalfBand : Set (TwistedProductQuotient φ) := band φ 0 (1 / 2) 1

lemma neg_half_le_neg_half : (-1 / 2 : ℝ) ≤ -1 / 2 := le_rfl
lemma half_le_neg_half_add_one : (1 / 2 : ℝ) ≤ -1 / 2 + 1 := by norm_num
lemma zero_le_zero : (0 : ℝ) ≤ 0 := le_rfl
lemma one_le_zero_add_one : (1 : ℝ) ≤ 0 + 1 := by norm_num
lemma half_le_zero_add_one : (1 / 2 : ℝ) ≤ 0 + 1 := by norm_num
lemma zero_le_half : (0 : ℝ) ≤ 1 / 2 := by norm_num

lemma isOpen_bandAwayFromHalf : IsOpen (bandAwayFromHalf φ) := isOpen_band φ neg_half_le_neg_half half_le_neg_half_add_one
lemma isOpen_bandAwayFromZero : IsOpen (bandAwayFromZero φ) := isOpen_band φ zero_le_zero one_le_zero_add_one
lemma isOpen_lowerHalfBand : IsOpen (lowerHalfBand φ) := isOpen_band φ zero_le_zero half_le_zero_add_one
lemma isOpen_upperHalfBand : IsOpen (upperHalfBand φ) := isOpen_band φ zero_le_half one_le_zero_add_one

lemma mk_mem_bandAwayFromZero_iff (p : ProductCoveringSpace φ) : TwistedProductQuotient.mk φ p ∈ bandAwayFromZero φ ↔ Int.fract (p : F × ℝ).2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mk_mem_band_iff, sub_zero, Int.fract]

lemma mk_mem_lowerHalfBand_iff (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ lowerHalfBand φ ↔ Int.fract (p : F × ℝ).2 ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [mk_mem_band_iff, sub_zero, Int.fract]

lemma mk_mem_upperHalfBand_iff (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ upperHalfBand φ ↔ Int.fract (p : F × ℝ).2 ∈ Ioo (1 / 2 : ℝ) 1 := by
  rw [mk_mem_band_iff, sub_zero, Int.fract]

lemma mk_mem_bandAwayFromHalf_iff (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ bandAwayFromHalf φ ↔ (p : F × ℝ).2 - ⌊(p : F × ℝ).2 + 1 / 2⌋ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [mk_mem_band_iff, sub_neg_half_eq_add_half]

lemma mk_mem_bandAwayFromHalf_iff_fract_ne (p : ProductCoveringSpace φ) :
    TwistedProductQuotient.mk φ p ∈ bandAwayFromHalf φ ↔ Int.fract (p : F × ℝ).2 ≠ 1 / 2 := by
  rw [mk_mem_bandAwayFromHalf_iff]
  have h0 := Int.floor_le (p : F × ℝ).2
  have h1 := Int.lt_floor_add_one (p : F × ℝ).2
  constructor
  · rintro ⟨hl, -⟩ heq
    rw [floor_add_half_of_le_fract heq.symm.le] at hl
    push_cast at hl
    rw [Int.fract] at heq
    linarith
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [floor_add_half_of_fract_lt hlt, Int.self_sub_floor]
      exact ⟨by linarith [Int.fract_nonneg (p : F × ℝ).2], hlt⟩
    · rw [floor_add_half_of_le_fract hgt.le]
      push_cast
      rw [Int.fract] at hgt
      constructor <;> linarith

lemma lowerHalfBand_subset_bandAwayFromHalf : lowerHalfBand φ ⊆ bandAwayFromHalf φ := by
  intro x hx
  induction x using Quotient.ind with
  | _ p =>
    have h := (mk_mem_lowerHalfBand_iff φ p).mp hx
    exact (mk_mem_bandAwayFromHalf_iff_fract_ne φ p).mpr h.2.ne

lemma upperHalfBand_subset_bandAwayFromHalf : upperHalfBand φ ⊆ bandAwayFromHalf φ := by
  intro x hx
  induction x using Quotient.ind with
  | _ p =>
    have h := (mk_mem_upperHalfBand_iff φ p).mp hx
    exact (mk_mem_bandAwayFromHalf_iff_fract_ne φ p).mpr h.1.ne'

lemma lowerHalfBand_subset_bandAwayFromZero : lowerHalfBand φ ⊆ bandAwayFromZero φ := band_mono φ le_rfl (by norm_num)
lemma upperHalfBand_subset_bandAwayFromZero : upperHalfBand φ ⊆ bandAwayFromZero φ := band_mono φ (by norm_num) le_rfl

lemma bandAwayFromHalf_union_bandAwayFromZero : bandAwayFromHalf φ ∪ bandAwayFromZero φ = univ := by
  refine eq_univ_of_forall fun x => ?_
  induction x using Quotient.ind with
  | _ p =>
    by_cases h : Int.fract (p : F × ℝ).2 = 0
    · left
      exact (mk_mem_bandAwayFromHalf_iff_fract_ne φ p).mpr (by rw [h]; norm_num)
    · right
      exact (mk_mem_bandAwayFromZero_iff φ p).mpr
        ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h), Int.fract_lt_one _⟩

lemma bandAwayFromHalf_inter_bandAwayFromZero : bandAwayFromHalf φ ∩ bandAwayFromZero φ = lowerHalfBand φ ∪ upperHalfBand φ := by
  ext x
  constructor
  · rintro ⟨hxU, hxV⟩
    induction x using Quotient.ind with
    | _ p =>
      have hU := (mk_mem_bandAwayFromHalf_iff_fract_ne φ p).mp hxU
      have hV := (mk_mem_bandAwayFromZero_iff φ p).mp hxV
      rcases lt_or_gt_of_ne hU with hlt | hgt
      · exact Or.inl ((mk_mem_lowerHalfBand_iff φ p).mpr ⟨hV.1, hlt⟩)
      · exact Or.inr ((mk_mem_upperHalfBand_iff φ p).mpr ⟨hgt, hV.2⟩)
  · rintro (h | h)
    · exact ⟨lowerHalfBand_subset_bandAwayFromHalf φ h, lowerHalfBand_subset_bandAwayFromZero φ h⟩
    · exact ⟨upperHalfBand_subset_bandAwayFromHalf φ h, upperHalfBand_subset_bandAwayFromZero φ h⟩

lemma disjoint_lowerHalfBand_upperHalfBand : Disjoint (lowerHalfBand φ) (upperHalfBand φ) :=
  disjoint_left.mpr fun _ hP hQ => lt_asymm hP.2 hQ.1

lemma liftToCover_neg_half_eq_of_mem_lowerHalfBand {x : TwistedProductQuotient φ} (hx : x ∈ lowerHalfBand φ) :
    liftToCover φ (-1 / 2) x = liftToCover φ 0 x := by
  induction x using Quotient.ind with
  | _ p =>
    have h := (mk_mem_lowerHalfBand_iff φ p).mp hx
    change normalizeAt φ (-1 / 2) p = normalizeAt φ 0 p
    rw [normalizeAt, normalizeAt, sub_neg_half_eq_add_half, sub_zero, floor_add_half_of_fract_lt h.2]

lemma liftToCover_neg_half_eq_neg_one_vadd_of_mem_upperHalfBand {x : TwistedProductQuotient φ} (hx : x ∈ upperHalfBand φ) :
    liftToCover φ (-1 / 2) x = (-1 : ℤ) +ᵥ liftToCover φ 0 x := by
  induction x using Quotient.ind with
  | _ p =>
    have h := (mk_mem_upperHalfBand_iff φ p).mp hx
    change normalizeAt φ (-1 / 2) p = (-1 : ℤ) +ᵥ normalizeAt φ 0 p
    rw [normalizeAt, normalizeAt, sub_neg_half_eq_add_half, sub_zero, floor_add_half_of_le_fract h.1.le, neg_add,
      add_comm, add_vadd]

lemma liftToCover_neg_half_fst_of_mem_upperHalfBand {x : TwistedProductQuotient φ} (hx : x ∈ upperHalfBand φ) :
    ((liftToCover φ (-1 / 2) x : ProductCoveringSpace φ) : F × ℝ).1 = φ ((liftToCover φ 0 x : ProductCoveringSpace φ) : F × ℝ).1 := by
  rw [liftToCover_neg_half_eq_neg_one_vadd_of_mem_upperHalfBand φ hx]
  exact congrArg Prod.fst (congrArg (fun q : ProductCoveringSpace φ => (q : F × ℝ)) (neg_one_vadd_toCover φ _ _))

lemma liftToCover_neg_half_fst_of_mem_lowerHalfBand {x : TwistedProductQuotient φ} (hx : x ∈ lowerHalfBand φ) :
    ((liftToCover φ (-1 / 2) x : ProductCoveringSpace φ) : F × ℝ).1 = ((liftToCover φ 0 x : ProductCoveringSpace φ) : F × ℝ).1 := by
  rw [liftToCover_neg_half_eq_of_mem_lowerHalfBand φ hx]

def lowerHalfInter : Set ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ) := {x | x.1 ∈ lowerHalfBand φ}

@[simp] lemma mem_lowerHalfInter {x : ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)} : x ∈ lowerHalfInter φ ↔ x.1 ∈ lowerHalfBand φ := Iff.rfl

lemma mem_lowerHalfBand_or_mem_upperHalfBand (x : ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) : x.1 ∈ lowerHalfBand φ ∨ x.1 ∈ upperHalfBand φ := by
  exact (Set.ext_iff.mp (bandAwayFromHalf_inter_bandAwayFromZero φ) x.1).mp x.2

lemma not_mem_lowerHalfInter_iff (x : ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) : x ∉ lowerHalfInter φ ↔ x.1 ∈ upperHalfBand φ :=
  ⟨fun h => (mem_lowerHalfBand_or_mem_upperHalfBand φ x).resolve_left h,
    fun hQ hP => Set.disjoint_left.mp (disjoint_lowerHalfBand_upperHalfBand φ) hP hQ⟩

lemma compl_lowerHalfInter_eq : (lowerHalfInter φ)ᶜ = {x : ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ) | x.1 ∈ upperHalfBand φ} := Set.ext (not_mem_lowerHalfInter_iff φ)

lemma isOpen_lowerHalfInter : IsOpen (lowerHalfInter φ) := (isOpen_lowerHalfBand φ).preimage continuous_subtype_val

lemma isOpen_compl_lowerHalfInter : IsOpen (lowerHalfInter φ)ᶜ := by
  rw [compl_lowerHalfInter_eq]; exact (isOpen_upperHalfBand φ).preimage continuous_subtype_val

lemma isClopen_lowerHalfInter : IsClopen (lowerHalfInter φ) := ⟨⟨isOpen_compl_lowerHalfInter φ⟩, isOpen_lowerHalfInter φ⟩

def lowerHalfInterHomeomorph : ↥(lowerHalfInter φ) ≃ₜ ↥(lowerHalfBand φ) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, ⟨lowerHalfBand_subset_bandAwayFromHalf φ y.2, lowerHalfBand_subset_bandAwayFromZero φ y.2⟩⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def complLowerHalfInterHomeomorph : ↥((lowerHalfInter φ)ᶜ) ≃ₜ ↥(upperHalfBand φ) where
  toFun x := ⟨x.1.1, (not_mem_lowerHalfInter_iff φ x.1).mp x.2⟩
  invFun y := ⟨⟨y.1, ⟨upperHalfBand_subset_bandAwayFromHalf φ y.2, upperHalfBand_subset_bandAwayFromZero φ y.2⟩⟩, (not_mem_lowerHalfInter_iff φ _).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma one_fourth_mem_Ioo_neg_half_half : (1 / 4 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
lemma one_fourth_mem_Ioo_zero_one : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
lemma one_fourth_mem_Ioo_zero_half : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
lemma three_fourths_mem_Ioo_half_one : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num

def offHalfIntegersHomotopyEquivFibre : ↥(bandAwayFromHalf φ) ≃ₕ F := bandHomotopyEquivFibre φ neg_half_le_neg_half half_le_neg_half_add_one (1 / 4) one_fourth_mem_Ioo_neg_half_half
def offIntegersHomotopyEquivFibre : ↥(bandAwayFromZero φ) ≃ₕ F := bandHomotopyEquivFibre φ zero_le_zero one_le_zero_add_one (1 / 4) one_fourth_mem_Ioo_zero_one
def lowerHalfPieceHomotopyEquivFibre : ↥(lowerHalfBand φ) ≃ₕ F := bandHomotopyEquivFibre φ zero_le_zero half_le_zero_add_one (1 / 4) one_fourth_mem_Ioo_zero_half
def upperHalfPieceHomotopyEquivFibre : ↥(upperHalfBand φ) ≃ₕ F := bandHomotopyEquivFibre φ zero_le_half one_le_zero_add_one (3 / 4) three_fourths_mem_Ioo_half_one
def interLowerPartHomotopyEquivFibre : ↥(lowerHalfInter φ) ≃ₕ F := (lowerHalfInterHomeomorph φ).toHomotopyEquiv.trans (lowerHalfPieceHomotopyEquivFibre φ)
def interUpperPartHomotopyEquivFibre : ↥((lowerHalfInter φ)ᶜ) ≃ₕ F := (complLowerHalfInterHomeomorph φ).toHomotopyEquiv.trans (upperHalfPieceHomotopyEquivFibre φ)

def subsetInclusion {s t : Set (TwistedProductQuotient φ)} (h : s ⊆ t) : C(↥s, ↥t) := ⟨Set.inclusion h, continuous_inclusion h⟩

lemma offHalfIntegersHomotopyEquivFibre_apply (x : ↥(bandAwayFromHalf φ)) : (offHalfIntegersHomotopyEquivFibre φ).toFun x = ((liftToCover φ (-1 / 2) x.1 : ProductCoveringSpace φ) : F × ℝ).1 := rfl
lemma offIntegersHomotopyEquivFibre_apply (x : ↥(bandAwayFromZero φ)) : (offIntegersHomotopyEquivFibre φ).toFun x = ((liftToCover φ 0 x.1 : ProductCoveringSpace φ) : F × ℝ).1 := rfl
lemma interLowerPartHomotopyEquivFibre_apply (x : ↥(lowerHalfInter φ)) : (interLowerPartHomotopyEquivFibre φ).toFun x = ((liftToCover φ 0 x.1.1 : ProductCoveringSpace φ) : F × ℝ).1 := rfl
lemma interUpperPartHomotopyEquivFibre_apply (x : ↥((lowerHalfInter φ)ᶜ)) : (interUpperPartHomotopyEquivFibre φ).toFun x = ((liftToCover φ 0 x.1.1 : ProductCoveringSpace φ) : F × ℝ).1 := rfl
lemma offHalfIntegersHomotopyEquivFibre_symm_apply (y : F) : ((offHalfIntegersHomotopyEquivFibre φ).invFun y : TwistedProductQuotient φ) = fibreInclusion φ (1 / 4) y := rfl
lemma offIntegersHomotopyEquivFibre_symm_apply (y : F) : ((offIntegersHomotopyEquivFibre φ).invFun y : TwistedProductQuotient φ) = fibreInclusion φ (1 / 4) y := rfl

lemma offIntegersHomotopyEquivFibre_comp_lowerHalfInter :
    (offIntegersHomotopyEquivFibre φ).toFun.comp ((subsetInclusion φ inter_subset_right).comp ⟨Subtype.val, continuous_subtype_val⟩) =
      (interLowerPartHomotopyEquivFibre φ).toFun := rfl

lemma offIntegersHomotopyEquivFibre_comp_compl_lowerHalfInter :
    (offIntegersHomotopyEquivFibre φ).toFun.comp ((subsetInclusion φ inter_subset_right).comp ⟨Subtype.val, continuous_subtype_val⟩) =
      (interUpperPartHomotopyEquivFibre φ).toFun := rfl

lemma offHalfIntegersHomotopyEquivFibre_comp_lowerHalfInter :
    (offHalfIntegersHomotopyEquivFibre φ).toFun.comp ((subsetInclusion φ inter_subset_left).comp ⟨Subtype.val, continuous_subtype_val⟩) =
      (interLowerPartHomotopyEquivFibre φ).toFun := by
  ext x
  exact liftToCover_neg_half_fst_of_mem_lowerHalfBand φ x.2

lemma val_comp_offHalfIntegersHomotopyEquivFibre_symm :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(bandAwayFromHalf φ), TwistedProductQuotient φ)).comp (offHalfIntegersHomotopyEquivFibre φ).invFun =
      fibreInclusion φ (1 / 4) := rfl
lemma val_comp_offIntegersHomotopyEquivFibre_symm :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(bandAwayFromZero φ), TwistedProductQuotient φ)).comp (offIntegersHomotopyEquivFibre φ).invFun =
      fibreInclusion φ (1 / 4) := rfl

def fibreInclusionLevelHomotopy (c c' : ℝ) : ContinuousMap.Homotopy (fibreInclusion φ c) (fibreInclusion φ c') where
  toFun p := TwistedProductQuotient.mk φ (toCover φ (p.2, (1 - (p.1 : ℝ)) * c + (p.1 : ℝ) * c'))
  continuous_toFun := (TwistedProductQuotient.continuous_mk φ).comp (by
    change Continuous fun p : unitInterval × F => ((p.2, (1 - (p.1 : ℝ)) * c + (p.1 : ℝ) * c') : F × ℝ)
    fun_prop)
  map_zero_left x := by simp
  map_one_left x := by simp

lemma fibreInclusion_homotopic (c c' : ℝ) : (fibreInclusion φ c).Homotopic (fibreInclusion φ c') :=
  ⟨fibreInclusionLevelHomotopy φ c c'⟩

end MappingTorusOpenCover

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
