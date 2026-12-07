import FourManifoldQuotient.CellHolonomy.CellCharts

open Set Topology Metric unitInterval

namespace FourManifoldQuotient

noncomputable section

namespace CellGaugeExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X}
  (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg]
  [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg) {G : Type} [Group G]

def holonomyPullbackAlongRetraction (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) : Holonomy ↥genericLocus G := H.comap ((mapToZeroSectionTorusCompl S Fl).comp (retractionAtOne S))

open scoped Classical in
def gaugeMulInvRetractionHolonomy (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) (p : ComplexTwoSpace) : G :=
  if h : p ∈ offFixedLocus c S.piece S.map then
    g0 ⟨p, S.subset_genericLocus h.1⟩ * (H.toFun ((retractionPath S ⟨p, S.subset_genericLocus h.1⟩ h).map (mapToZeroSectionTorusCompl S Fl).continuous))⁻¹
  else 1

theorem gaugeMulInvRetractionHolonomy_of_mem_offFixedLocus (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) (p : ↥genericLocus) (hp : p.1 ∈ offFixedLocus c S.piece S.map) :
    gaugeMulInvRetractionHolonomy S Fl H g0 p = g0 p * (H.toFun ((retractionPath S p hp).map (mapToZeroSectionTorusCompl S Fl).continuous))⁻¹ := by
  rw [gaugeMulInvRetractionHolonomy, dif_pos hp]

theorem gaugeTransform_toFun_eq_of_quotientMap_path (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) ⦃p q : ↥genericLocus⦄ (γ : Path p q)
    ⦃a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ⦄ (δ : Path a b)
    (h : ∀ t, (γ t).1 ∈ offFixedLocus c S.piece S.map ∧ (δ t).1 = Fl.quotientMap (S.map (γ t).1)) :
    ((holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0).toFun γ = gaugeMulInvRetractionHolonomy S Fl H g0 p * H.toFun δ * (gaugeMulInvRetractionHolonomy S Fl H g0 q)⁻¹ := by
  have hp : p.1 ∈ offFixedLocus c S.piece S.map := by simpa using (h 0).1
  have hq : q.1 ∈ offFixedLocus c S.piece S.map := by simpa using (h 1).1
  have ha : a = mapToZeroSectionTorusCompl S Fl ⟨p.1, hp⟩ := by
    have := (h 0).2; simp only [Path.source] at this; exact Subtype.ext this
  have hb : b = mapToZeroSectionTorusCompl S Fl ⟨q.1, hq⟩ := by
    have := (h 1).2; simp only [Path.target] at this; exact Subtype.ext this
  let F : C(I × I, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
    ⟨fun st => mapToZeroSectionTorusCompl S Fl ⟨S.retraction (γ st.1, st.2), retraction_mem_offFixedLocus S _ (h st.1).1 st.2⟩,
      (mapToZeroSectionTorusCompl S Fl).continuous.comp ((S.retraction.continuous.comp
        ((γ.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)⟩
  have sq := H.toFun_mul_eq_of_square F δ (((retractionPath S q hq).map (mapToZeroSectionTorusCompl S Fl).continuous).cast hb rfl)
    (((retractionPath S p hp).map (mapToZeroSectionTorusCompl S Fl).continuous).cast ha rfl)
    (γ.map ((mapToZeroSectionTorusCompl S Fl).comp (retractionAtOne S)).continuous)
    (fun x => Subtype.ext (by
      show (δ x).1 = Fl.quotientMap (S.map (S.retraction (γ x, 0)))
      rw [S.retraction_zero _ (h x).1.1]; exact (h x).2))
    (fun t => Subtype.ext (by
      show Fl.quotientMap (S.map (S.retraction (q, t))) = Fl.quotientMap (S.map (S.retraction (γ 1, t)))
      rw [γ.target]))
    (fun t => Subtype.ext (by
      show Fl.quotientMap (S.map (S.retraction (p, t))) = Fl.quotientMap (S.map (S.retraction (γ 0, t)))
      rw [γ.source]))
    (fun x => rfl)
  rw [H.toFun_cast, H.toFun_cast] at sq
  rw [gaugeMulInvRetractionHolonomy_of_mem_offFixedLocus S Fl H g0 p hp, gaugeMulInvRetractionHolonomy_of_mem_offFixedLocus S Fl H g0 q hq]
  have key : H.toFun (γ.map ((mapToZeroSectionTorusCompl S Fl).comp (retractionAtOne S)).continuous) =
      (H.toFun ((retractionPath S p hp).map (mapToZeroSectionTorusCompl S Fl).continuous))⁻¹ *
        (H.toFun δ * H.toFun ((retractionPath S q hq).map (mapToZeroSectionTorusCompl S Fl).continuous)) := by
    rw [sq]; group
  show g0 p * H.toFun (γ.map ((mapToZeroSectionTorusCompl S Fl).comp (retractionAtOne S)).continuous) * (g0 q)⁻¹ = _
  rw [key]; group

theorem gaugeTransform_toFun_eq_conj_of_sameQuotientImage (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (g0 : ↥genericLocus → G) ⦃p q p' q' : ↥genericLocus⦄ (γ : Path p q)
    (γ' : Path p' q') (h : ∀ t, (γ t).1 ∈ offFixedLocus c S.piece S.map ∧ (γ' t).1 ∈ offFixedLocus c S.piece S.map ∧
      SameQuotientImage c S.map (γ t).1 (γ' t).1) :
    ((holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0).toFun γ' = (gaugeMulInvRetractionHolonomy S Fl H g0 p * (gaugeMulInvRetractionHolonomy S Fl H g0 p')⁻¹)⁻¹ *
      ((holonomyPullbackAlongRetraction S Fl H).gaugeTransform g0).toFun γ * (gaugeMulInvRetractionHolonomy S Fl H g0 q * (gaugeMulInvRetractionHolonomy S Fl H g0 q')⁻¹) := by
  let f : C(I, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) := (mapToZeroSectionTorusCompl S Fl).comp
    ⟨fun t => ⟨(γ t).1, (h t).1⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let f' : C(I, ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) := (mapToZeroSectionTorusCompl S Fl).comp
    ⟨fun t => ⟨(γ' t).1, (h t).2.1⟩, (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
  let δ : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  let δ' : Path (f' 0) (f' 1) := ⟨f', rfl, rfl⟩
  have e1 := gaugeTransform_toFun_eq_of_quotientMap_path S Fl H g0 γ δ fun t => ⟨(h t).1, rfl⟩
  have e2 := gaugeTransform_toFun_eq_of_quotientMap_path S Fl H g0 γ' δ' fun t => ⟨(h t).2.1, rfl⟩
  have e3 : H.toFun δ' = H.toFun δ := by
    apply H.toFun_eq_of_coe_eq
    funext t
    apply Subtype.ext
    show Fl.quotientMap (S.map (γ' t).1) = Fl.quotientMap (S.map (γ t).1)
    rcases (h t).2.2 with h' | h'
    · rw [h']
    · rw [h', quotientMap_involution Fl (h t).1.2]
  rw [e2, e3, e1]; group

end CellGaugeExtension

end

end FourManifoldQuotient
