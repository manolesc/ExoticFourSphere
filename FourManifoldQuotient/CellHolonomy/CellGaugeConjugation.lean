import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.HolonomyBasic

open Set Topology

namespace FourManifoldQuotient

namespace CellGaugeExtension

variable {Y E G : Type} [TopologicalSpace Y] [TopologicalSpace E] [Group G]

theorem exists_isOpen_nhds_mul_toFun_mul_inv_mem [LocallyPathConnectedSpace Y] (m : C(Y, E)) (H : Holonomy E G) (g : Y → G)
    (L : Subgroup G) (hcl : IsClosedMap m) (C : Set Y) (hC : IsClosed C)
    (σ : ↥(m '' C) → Y) (hσC : ∀ e, σ e ∈ C) (hσ : ∀ e, m (σ e) = e.1)
    (hU : ∀ e : E, ∃ U ∈ nhds e, ∀ ⦃a b : E⦄ (γ δ : Path a b), (∀ t, γ t ∈ U) →
      (∀ t, δ t ∈ U) → H.toFun γ = H.toFun δ)
    (hY : ∀ ⦃p q : Y⦄ (γ : Path p q), ((H.comap m).gaugeTransform g).toFun γ ∈ L)
    (hJ : ∀ p ∈ C, ∀ p' ∈ C, m p = m p' → g p * (g p')⁻¹ ∈ L) (e : E) :
    ∃ W : Set E, IsOpen W ∧ e ∈ W ∧ ∀ ⦃a b : ↥(m '' C)⦄ (γ : Path a b), (∀ t, (γ t).1 ∈ W) →
      g (σ a) * H.toFun (γ.map continuous_subtype_val) * (g (σ b))⁻¹ ∈ L := by
  obtain ⟨U, hUe, hUh⟩ := hU e
  set Uo := interior U with hUo
  have hUoo : IsOpen Uo := isOpen_interior
  have heUo : e ∈ Uo := mem_interior_iff_mem_nhds.mpr hUe
  have hUoU : Uo ⊆ U := interior_subset
  set O : Set Y := {z | ∃ y ∈ C, m y = e ∧ z ∈ pathComponentIn (m ⁻¹' Uo) y} with hO
  have hOo : IsOpen O := by
    have : O = ⋃ y ∈ {y | y ∈ C ∧ m y = e}, pathComponentIn (m ⁻¹' Uo) y := by
      ext z; simp [hO, and_assoc]
    rw [this]
    exact isOpen_biUnion fun y _ => (hUoo.preimage m.continuous).pathComponentIn y
  set W : Set E := Uo ∩ (m '' (C ∩ Oᶜ))ᶜ with hW
  have hWo : IsOpen W := hUoo.inter (hcl _ (hC.inter hOo.isClosed_compl)).isOpen_compl
  have heW : e ∈ W := by
    refine ⟨heUo, ?_⟩
    rintro ⟨z, ⟨hzC, hz⟩, hze⟩
    apply hz
    refine ⟨z, hzC, hze, mem_pathComponentIn_self ?_⟩
    show m z ∈ Uo
    rw [hze]; exact heUo
  refine ⟨W, hWo, heW, ?_⟩
  have lift : ∀ a : ↥(m '' C), a.1 ∈ W →
      ∃ y ∈ C, m y = e ∧ ∃ β : Path y (σ a), ∀ t, β t ∈ m ⁻¹' Uo := by
    intro a ha
    by_contra hne
    apply ha.2
    refine ⟨σ a, ⟨hσC a, ?_⟩, hσ a⟩
    rintro ⟨y, hyC, hy, hβ⟩
    exact hne ⟨y, hyC, hy, hβ⟩
  intro a b γ hγ
  obtain ⟨ya, hyaC, hya, βa, hβa⟩ := lift a (by simpa using hγ 0)
  obtain ⟨yb, hybC, hyb, βb, hβb⟩ := lift b (by simpa using hγ 1)
  have hP : H.toFun ((βa.map m.continuous).trans
        ((γ.map continuous_subtype_val).cast (hσ a) (hσ b))) =
      H.toFun ((βb.map m.continuous).cast (hya.trans hyb.symm) rfl) := by
    apply hUh
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hUoU (hβa _)
      · exact hUoU (hγ _).1
    · intro t
      exact hUoU (hβb t)
  rw [H.map_trans, H.toFun_cast, H.toFun_cast] at hP
  have xa := hY βa
  have xb := hY βb
  have j := hJ ya hyaC yb hybC (hya.trans hyb.symm)
  simp only [Holonomy.gaugeTransform, Holonomy.comap] at xa xb
  have key : g (σ a) * H.toFun (γ.map continuous_subtype_val) * (g (σ b))⁻¹ =
      (g ya * H.toFun (βa.map m.continuous) * (g (σ a))⁻¹)⁻¹ * (g ya * (g yb)⁻¹) *
        (g yb * H.toFun (βb.map m.continuous) * (g (σ b))⁻¹) := by
    rw [← hP]; group
  rw [key]
  exact L.mul_mem (L.mul_mem (L.inv_mem xa) j) xb

theorem mul_toFun_mul_inv_mem_of_forall_mem_image [LocallyPathConnectedSpace Y] (m : C(Y, E)) (H : Holonomy E G) (g : Y → G)
    (L : Subgroup G) (hcl : IsClosedMap m)
    (hU : ∀ e : E, ∃ U ∈ nhds e, ∀ ⦃a b : E⦄ (γ δ : Path a b), (∀ t, γ t ∈ U) →
      (∀ t, δ t ∈ U) → H.toFun γ = H.toFun δ)
    (hY : ∀ ⦃p q : Y⦄ (γ : Path p q), ((H.comap m).gaugeTransform g).toFun γ ∈ L)
    (C : Set Y) (hC : IsClosed C) (hJ : ∀ p ∈ C, ∀ p' ∈ C, m p = m p' → g p * (g p')⁻¹ ∈ L)
    (p : Y) (hp : p ∈ C) (q : Y) (hq : q ∈ C) (γ : Path (m p) (m q))
    (hγ : ∀ t, γ t ∈ m '' C) : g p * H.toFun γ * (g q)⁻¹ ∈ L := by
  let σ : ↥(m '' C) → Y := fun e => Classical.choose e.2
  have hσC : ∀ e, σ e ∈ C := fun e => (Classical.choose_spec e.2).1
  have hσ : ∀ e, m (σ e) = e.1 := fun e => (Classical.choose_spec e.2).2
  choose W hWo heW hW using exists_isOpen_nhds_mul_toFun_mul_inv_mem m H g L hcl C hC σ hσC hσ hU hY hJ
  let HZ : Holonomy ↥(m '' C) G := H.comap ⟨Subtype.val, continuous_subtype_val⟩
  let pZ : ↥(m '' C) := ⟨m p, p, hp, rfl⟩
  let qZ : ↥(m '' C) := ⟨m q, q, hq, rfl⟩
  let γZ : Path pZ qZ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  have hG : (HZ.gaugeTransform (fun e => g (σ e))).toFun γZ ∈ L.toSubmonoid :=
    Holonomy.toFun_mem_of_isOpen_cover _ (fun e : ↥(m '' C) => Subtype.val ⁻¹' W e.1)
      (fun e => (hWo e.1).preimage continuous_subtype_val) (fun x => ⟨x, heW x.1⟩)
      L.toSubmonoid (fun i _ _ γ' hγ' => hW i.1 γ' hγ') γZ
  have hγZ : HZ.toFun γZ = H.toFun γ := H.toFun_eq_of_coe_eq _ _ rfl
  have h1 := hJ p hp (σ pZ) (hσC pZ) (hσ pZ).symm
  have h2 := hJ (σ qZ) (hσC qZ) q hq (hσ qZ)
  have key : g p * H.toFun γ * (g q)⁻¹ = (g p * (g (σ pZ))⁻¹) *
      (g (σ pZ) * HZ.toFun γZ * (g (σ qZ))⁻¹) * (g (σ qZ) * (g q)⁻¹) := by rw [hγZ]; group
  rw [key]
  exact L.mul_mem (L.mul_mem h1 hG) h2

end CellGaugeExtension

end FourManifoldQuotient
