import FourManifoldQuotient.CellHolonomy.CellGaugeConjugation

open Set Topology Metric unitInterval
open scoped Manifold ContDiff

namespace FourManifoldQuotient

namespace CellGaugeExtension

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (c : TubularInvolution X)

theorem continuous_involution : Continuous c.involution := c.contMDiff_involution.continuous

def nonFixedPoints : Set X := {x | c.involution x ≠ x}

theorem isOpen_nonFixedPoints : IsOpen (nonFixedPoints c) := isOpen_ne_fun (continuous_involution c) continuous_id

variable {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  [ClosedFourManifold Sg] {c} (Fl : QuotientFilling c A Sg)

theorem isLocalHomeomorphOn_quotientMap : IsLocalHomeomorphOn Fl.quotientMap (nonFixedPoints c) :=
  IsLocalDiffeomorphOn.isLocalHomeomorphOn (fun x : nonFixedPoints c => Fl.quotientMap_isLocalDiffeomorphAt x.1 x.2)

theorem continuousAt_quotientMap_of_involution_ne {x : X} (hx : c.involution x ≠ x) : ContinuousAt Fl.quotientMap x := (isLocalHomeomorphOn_quotientMap Fl).continuousAt hx

theorem isOpen_image_quotientMap {W : Set X} (hW : IsOpen W) (hWN : W ⊆ nonFixedPoints c) : IsOpen (Fl.quotientMap '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (isLocalHomeomorphOn_quotientMap Fl).map_nhds_eq (hWN hx)]
  exact Filter.image_mem_map (hW.mem_nhds hx)

theorem quotientMap_involution {x : X} (hx : c.involution x ≠ x) : Fl.quotientMap (c.involution x) = Fl.quotientMap x := by
  have h2 : c.involution (c.involution x) ≠ c.involution x := by rw [c.involution_involution]; exact fun h => hx h.symm
  exact ((Fl.quotientMap_eq_iff x (c.involution x) hx h2).mpr (Or.inr rfl)).symm

theorem eq_or_eq_involution_of_quotientMap_eq {x y : X} (hx : c.involution x ≠ x) (hy : c.involution y ≠ y) (h : Fl.quotientMap x = Fl.quotientMap y) :
    y = x ∨ y = c.involution x := (Fl.quotientMap_eq_iff x y hx hy).mp h

theorem isOpen_compl_zeroSectionTorus : IsOpen (zeroSectionTorus Fl.solidTorusMap)ᶜ := by
  refine isOpen_compl_iff.mpr (IsCompact.isClosed ?_)
  apply isCompact_range
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hb : ContinuousAt Fl.solidTorusMap (t, 0) := (Fl.solidTorusMap_isLocalDiffeomorphAt t 0 (by simp)).contMDiffAt.continuousAt
  exact hb.comp (f := fun s : CircleProdCircle => (s, (0 : ℂ))) (by fun_prop)

theorem exists_mem_nhds_toFun_eq_of_forall_mem {G : Type} [Group G] (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G) (e : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :
    ∃ U ∈ 𝓝 e, ∀ ⦃a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ⦄ (γ δ : Path a b), (∀ t, γ t ∈ U) → (∀ t, δ t ∈ U) →
      H.toFun γ = H.toFun δ := by
  set φ := chartAt RealFourSpace (e : Sg)
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' (zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
    φ.isOpen_inter_preimage_symm (isOpen_compl_zeroSectionTorus Fl)
  have hmem : φ e ∈ φ.target ∩ φ.symm ⁻¹' (zeroSectionTorus Fl.solidTorusMap)ᶜ := by
    refine ⟨φ.map_source (mem_chart_source RealFourSpace _), ?_⟩
    simp only [mem_preimage]
    rw [φ.left_inv (mem_chart_source RealFourSpace _)]
    exact e.2
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hT _ hmem
  set U : Set ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ := Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' ball (φ e) r)
  have hUo : IsOpen U := (φ.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  have heU : e ∈ U := ⟨mem_chart_source RealFourSpace _, mem_ball_self hr⟩
  refine ⟨U, hUo.mem_nhds heU, ?_⟩
  intro a b γ δ hγ hδ
  let f : C(↥(ball (φ e) r), ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ) :=
    ⟨fun z => ⟨φ.symm z, (hsub z.2).2⟩,
      (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => (hsub z.2).1).subtype_mk _⟩
  let α : ∀ (γ : Path a b), (∀ t, γ t ∈ U) → C(I, ↥(ball (φ e) r)) := fun γ hγ =>
    ⟨fun t => ⟨φ (γ t), (hγ t).2⟩,
      (φ.continuousOn.comp_continuous (continuous_subtype_val.comp γ.continuous)
        fun t => (hγ t).1).subtype_mk _⟩
  have hf : ∀ (γ : Path a b) (hγ : ∀ t, γ t ∈ U) t, γ t = f (α γ hγ t) := fun γ hγ t =>
    Subtype.ext (φ.left_inv (hγ t).1).symm
  exact H.toFun_eq_of_factor_convex (convex_ball _ _) f (α γ hγ) (α δ hδ) (by ext; simp [α])
    (by ext; simp [α]) γ δ (hf γ hγ) (hf δ hδ)

end

theorem isOpen_genericLocus : IsOpen genericLocus := by
  simp only [genericLocus, Set.ofPred_and]
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      ((isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)))

end CellGaugeExtension

end FourManifoldQuotient
