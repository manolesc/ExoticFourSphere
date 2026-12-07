import FourManifoldQuotient.EtaleQuotientGluing.EtaleQuotientSmoothStructure

open scoped Manifold ContDiff Topology
open Set Filter

namespace FourManifoldQuotient
namespace EtaleQuotient

variable {ι : Type} (U : ι → Set ComplexTwoSpace) (R : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop)

def sigmaSetoid (hE : IsEtaleEquivalence U R) : Setoid (Σ i, U i) where
  r a b := R (a.1, a.2.1) (b.1, b.2.1)
  iseqv := ⟨fun a => hE.refl_of_mem a.1 a.2.1 a.2.2, fun h => hE.symm _ _ h,
    fun h h' => hE.trans _ _ _ h h'⟩

abbrev QuotientSpace (hE : IsEtaleEquivalence U R) : Type := Quotient (sigmaSetoid U R hE)

noncomputable def quotientMapOrDefault (hE : IsEtaleEquivalence U R) (y0 : QuotientSpace U R hE) (i : ι) (v : ComplexTwoSpace) : QuotientSpace U R hE :=
  haveI := Classical.dec (v ∈ U i)
  if h : v ∈ U i then Quotient.mk _ ⟨i, ⟨v, h⟩⟩ else y0

variable {U R}

lemma quotientMapOrDefault_of_mem (hE : IsEtaleEquivalence U R) (y0 : QuotientSpace U R hE) {i : ι} {v : ComplexTwoSpace} (h : v ∈ U i) :
    quotientMapOrDefault U R hE y0 i v = Quotient.mk _ ⟨i, ⟨v, h⟩⟩ := by
  unfold quotientMapOrDefault; exact dif_pos h

lemma isOpen_image_quotientMapOrDefault (hE : IsEtaleEquivalence U R) (y0 : QuotientSpace U R hE) (i : ι) (S : Set ComplexTwoSpace) (hS : IsOpen S)
    (hSU : S ⊆ U i) : IsOpen (quotientMapOrDefault U R hE y0 i '' S) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage, isOpen_sigma_iff]
  intro j
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨v, hvS, hv⟩ := hx
  rw [quotientMapOrDefault_of_mem hE y0 (hSU hvS)] at hv
  have hR : R (j, x.1) (i, v) := hE.symm _ _ (Quotient.exact hv)
  obtain ⟨φ, -, -, hev⟩ := exists_contDiffAt_eventually_rel hE hR hS hvS
  rw [mem_nhds_subtype]
  refine ⟨_, hev, ?_⟩
  intro z hz
  refine ⟨φ z.1, hz.1, ?_⟩
  rw [quotientMapOrDefault_of_mem hE y0 (hSU hz.1)]
  exact Quotient.sound (hE.symm _ _ hz.2)

lemma isEtaleGluing_quotientMapOrDefault (hE : IsEtaleEquivalence U R) (y0 : QuotientSpace U R hE) : IsEtaleGluing U R (quotientMapOrDefault U R hE y0) where
  eq_iff_rel i j u hu v hv := by
    rw [quotientMapOrDefault_of_mem hE y0 hu, quotientMapOrDefault_of_mem hE y0 hv]
    exact Quotient.eq
  exists_mem_eq y := by
    induction y using Quotient.inductionOn with
    | h a => exact ⟨a.1, a.2.1, a.2.2, quotientMapOrDefault_of_mem hE y0 a.2.2⟩
  continuousOn i := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (continuous_quotient_mk'.comp continuous_sigmaMk :
      Continuous fun x : U i => (Quotient.mk' ⟨i, x⟩ : QuotientSpace U R hE)) using 1
    funext x
    exact quotientMapOrDefault_of_mem hE y0 x.2
  isOpen_image := isOpen_image_quotientMapOrDefault hE y0

end EtaleQuotient

open EtaleQuotient in
theorem existsClosedManifoldQuotient : ExistsClosedManifoldQuotient := by
  intro ι _ U R hE ⟨i0, u0, hu0⟩ ⟨C, hC, hsat⟩
  obtain ⟨cs, hcl, hsc, hpr⟩ :=
    exists_chartedSpace_isQuotientPresentation hE (isEtaleGluing_quotientMapOrDefault hE (Quotient.mk _ ⟨i0, ⟨u0, hu0⟩⟩)) C hC hsat
  exact ⟨QuotientSpace U R hE, inferInstance, cs, hcl, hsc, _, hpr⟩

instance instFactExistsClosedManifoldQuotient : Fact ExistsClosedManifoldQuotient := ⟨existsClosedManifoldQuotient⟩

end FourManifoldQuotient
