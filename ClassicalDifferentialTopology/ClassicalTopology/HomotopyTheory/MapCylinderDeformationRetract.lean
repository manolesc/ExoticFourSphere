import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.RelativeHomotopyCompression
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology
open Topology

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

namespace CylinderOfMap

def normalForm : X × I ⊕ Y → X × I ⊕ Y
  | Sum.inl p => if p.2 = 1 then Sum.inr (f p.1) else Sum.inl p
  | Sum.inr y => Sum.inr y

def setoid : Setoid (X × I ⊕ Y) := Setoid.ker (normalForm f)

end CylinderOfMap

def CylinderOfMap : Type (max u v) := Quotient (CylinderOfMap.setoid f)

namespace CylinderOfMap

instance instTopologicalSpaceMappingCylinder : TopologicalSpace (CylinderOfMap f) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

def mk : X × I ⊕ Y → CylinderOfMap f := Quotient.mk _

lemma mk_eq_mk_iff {a b : X × I ⊕ Y} : mk f a = mk f b ↔ normalForm f a = normalForm f b := Quotient.eq

lemma continuous_mk : Continuous (mk f) := continuous_quotient_mk'

lemma isQuotientMap_mk : IsQuotientMap (mk f) := isQuotientMap_quotient_mk'

@[simp] lemma mk_inl_one (x : X) : mk f (Sum.inl (x, 1)) = mk f (Sum.inr (f x)) :=
  (mk_eq_mk_iff f).2 (by simp [normalForm])

def lift {Z : Type*} (g : X × I ⊕ Y → Z) (hg : ∀ a, g (normalForm f a) = g a) : CylinderOfMap f → Z :=
  Quotient.lift g fun a b (h : normalForm f a = normalForm f b) => by rw [← hg a, h, hg b]

@[simp] lemma lift_mk {Z : Type*} (g : X × I ⊕ Y → Z) (hg : ∀ a, g (normalForm f a) = g a) (a : X × I ⊕ Y) :
    lift f g hg (mk f a) = g a := rfl

lemma continuous_lift {Z : Type*} [TopologicalSpace Z] {g : X × I ⊕ Y → Z} (hg : ∀ a, g (normalForm f a) = g a)
    (hc : Continuous g) : Continuous (lift f g hg) :=
  (isQuotientMap_mk f).continuous_iff.2 hc

def domainInclusion : C(X, CylinderOfMap f) := ⟨fun x => mk f (Sum.inl (x, 0)), (continuous_mk f).comp (by fun_prop)⟩

def codomainInclusion : C(Y, CylinderOfMap f) := ⟨fun y => mk f (Sum.inr y), (continuous_mk f).comp continuous_inr⟩

@[simp] lemma domainInclusion_apply (x : X) : domainInclusion f x = mk f (Sum.inl (x, 0)) := rfl
@[simp] lemma codomainInclusion_apply (y : Y) : codomainInclusion f y = mk f (Sum.inr y) := rfl

def retraction : C(CylinderOfMap f, Y) :=
  ⟨lift f (Sum.elim (fun p => f p.1) id) (by rintro (p | y) <;> simp [normalForm] <;> (split_ifs <;> simp)),
    continuous_lift f _ ((f.continuous.comp continuous_fst).sumElim continuous_id)⟩

@[simp] lemma retraction_mk_inl (p : X × I) : retraction f (mk f (Sum.inl p)) = f p.1 := rfl
@[simp] lemma retraction_mk_inr (y : Y) : retraction f (mk f (Sum.inr y)) = y := rfl
@[simp] lemma retraction_domainInclusion (x : X) : retraction f (domainInclusion f x) = f x := rfl
@[simp] lemma retraction_codomainInclusion (y : Y) : retraction f (codomainInclusion f y) = y := rfl

lemma retraction_comp_codomainInclusion : (retraction f).comp (codomainInclusion f) = ContinuousMap.id Y := ContinuousMap.ext fun _ => rfl

def slideToOne (s t : I) : I := ⟨(1 - s) * t + s, by
  constructor <;> nlinarith [unitInterval.nonneg s, unitInterval.le_one s, unitInterval.nonneg t,
    unitInterval.le_one t]⟩

@[simp] lemma slideToOne_zero_left (t : I) : slideToOne 0 t = t := Subtype.ext (by simp [slideToOne])
@[simp] lemma slideToOne_one_left (t : I) : slideToOne 1 t = 1 := Subtype.ext (by simp [slideToOne])
@[simp] lemma slideToOne_one_right (s : I) : slideToOne s 1 = 1 := Subtype.ext (by simp [slideToOne])
lemma continuous_slideToOne : Continuous fun p : I × I => slideToOne p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

def deformationOnSum : I × (X × I ⊕ Y) → CylinderOfMap f := fun p =>
  Sum.elim (fun q : I × (X × I) => mk f (Sum.inl (q.2.1, slideToOne q.1 q.2.2)))
    (fun q : I × Y => mk f (Sum.inr q.2)) (Homeomorph.prodSumDistrib p)

lemma continuous_deformationOnSum : Continuous (deformationOnSum f) :=
  (Continuous.sumElim ((continuous_mk f).comp (continuous_inl.comp (continuous_snd.fst.prodMk
      (continuous_slideToOne.comp (continuous_fst.prodMk continuous_snd.snd)))))
    ((continuous_mk f).comp (continuous_inr.comp continuous_snd))).comp
    (Homeomorph.prodSumDistrib).continuous

@[simp] lemma deformationOnSum_inl (s : I) (p : X × I) :
    deformationOnSum f (s, Sum.inl p) = mk f (Sum.inl (p.1, slideToOne s p.2)) := rfl
@[simp] lemma deformationOnSum_inr (s : I) (y : Y) : deformationOnSum f (s, Sum.inr y) = mk f (Sum.inr y) := rfl

lemma deformationOnSum_normalForm (s : I) (a : X × I ⊕ Y) : deformationOnSum f (s, normalForm f a) = deformationOnSum f (s, a) := by
  rcases a with ⟨x, t⟩ | y
  · by_cases ht : t = 1
    · subst ht; simp [normalForm]
    · simp [normalForm, ht]
  · rfl

def deformationRetraction : (ContinuousMap.id (CylinderOfMap f)).Homotopy ((codomainInclusion f).comp (retraction f)) where
  toFun p := lift f (fun a => deformationOnSum f (p.1, a)) (deformationOnSum_normalForm f p.1) p.2
  continuous_toFun := by
    apply (isQuotientMap_mk f).continuous_lift_prod_right
    exact continuous_deformationOnSum f
  map_zero_left m := by
    induction m using Quotient.inductionOn with
    | h a => rcases a with ⟨x, t⟩ | y <;> simp [lift, mk]
  map_one_left m := by
    induction m using Quotient.inductionOn with
    | h a =>
      rcases a with ⟨x, t⟩ | y
      · change deformationOnSum f (1, Sum.inl (x, t)) = codomainInclusion f (retraction f (mk f (Sum.inl (x, t))))
        simp
      · rfl

def homotopyEquiv : CylinderOfMap f ≃ₕ Y where
  toFun := retraction f
  invFun := codomainInclusion f
  left_inv := ⟨(deformationRetraction f).symm⟩
  right_inv := by rw [retraction_comp_codomainInclusion]

def domainInclusionHomotopy : (domainInclusion f).Homotopy ((codomainInclusion f).comp f) where
  toFun p := mk f (Sum.inl (p.2, p.1))
  continuous_toFun := (continuous_mk f).comp (by fun_prop)
  map_zero_left x := rfl
  map_one_left x := by simp

theorem isWeakHomotopyEquiv_codomainInclusion : IsWeakHomotopyEquiv (codomainInclusion f) := (homotopyEquiv f).symm.isWeakHomotopyEquiv

theorem isWeakHomotopyEquiv_domainInclusion (hf : IsWeakHomotopyEquiv f) : IsWeakHomotopyEquiv (domainInclusion f) :=
  IsWeakHomotopyEquiv.of_homotopy (domainInclusionHomotopy f).symm ((isWeakHomotopyEquiv_codomainInclusion f).comp hf)

lemma normalForm_eq_inl_zero_iff (a : X × I ⊕ Y) (x : X) :
    normalForm f a = Sum.inl (x, 0) ↔ a = Sum.inl (x, 0) := by
  rcases a with ⟨x', t⟩ | y
  · by_cases ht : t = 1
    · subst ht; simp [normalForm]
    · simp [normalForm, ht]
  · simp [normalForm]

lemma domainInclusion_injective : Function.Injective (domainInclusion f) := fun x x' h => by
  have := (mk_eq_mk_iff f).1 h
  simp [normalForm] at this
  exact this

lemma isClosedMap_domainInclusion : IsClosedMap (domainInclusion f) := by
  intro K hK
  rw [(isQuotientMap_mk f).isClosed_preimage.symm]
  have : mk f ⁻¹' (domainInclusion f '' K) = Sum.inl '' (K ×ˢ {0}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, domainInclusion_apply, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, h⟩
      have h' := (mk_eq_mk_iff f).1 h.symm
      rw [show normalForm f (Sum.inl (x, 0)) = Sum.inl (x, 0) by simp [normalForm], normalForm_eq_inl_zero_iff] at h'
      exact ⟨(x, 0), ⟨hx, rfl⟩, h'.symm⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [this]
  exact IsClosedEmbedding.inl.isClosedMap _ (hK.prod isClosed_singleton)

theorem isClosedEmbedding_domainInclusion : IsClosedEmbedding (domainInclusion f) :=
  .of_continuous_injective_isClosedMap (domainInclusion f).continuous (domainInclusion_injective f) (isClosedMap_domainInclusion f)

def homeomorphRangeDomainInclusion : X ≃ₜ Set.range (domainInclusion f) := (isClosedEmbedding_domainInclusion f).isEmbedding.toHomeomorph

@[simp] lemma homeomorphRangeDomainInclusion_apply_coe (x : X) : (homeomorphRangeDomainInclusion f x : CylinderOfMap f) = domainInclusion f x := rfl

abbrev domainEnd : Set (CylinderOfMap f) := Set.range (domainInclusion f)

theorem isWeakHomotopyEquiv_subsetInclusion_domainEnd (hf : IsWeakHomotopyEquiv f) : IsWeakHomotopyEquiv (subsetInclusion (domainEnd f)) := by
  have h : (domainInclusion f).comp ((homeomorphRangeDomainInclusion f).symm : C(Set.range (domainInclusion f), X)) = subsetInclusion (domainEnd f) := by
    ext m; simp [subsetInclusion]
    change domainInclusion f ((homeomorphRangeDomainInclusion f).symm m) = m
    have := (homeomorphRangeDomainInclusion f).apply_symm_apply m
    exact congrArg Subtype.val this
  rw [← h]
  exact (isWeakHomotopyEquiv_domainInclusion f hf).comp (homeomorphRangeDomainInclusion f).symm.toHomotopyEquiv.isWeakHomotopyEquiv

theorem exists_joined_mem_domainEnd (hf : IsWeakHomotopyEquiv f) (m : CylinderOfMap f) : ∃ c ∈ domainEnd f, Joined m c :=
  exists_joined_of_surjective_zerothHomotopyMap (isWeakHomotopyEquiv_subsetInclusion_domainEnd f hf).1.2 m

end CylinderOfMap

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
