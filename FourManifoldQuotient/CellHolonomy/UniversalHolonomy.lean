import FourManifoldQuotient.CellHolonomy.HolonomyBasic

open Set unitInterval CategoryTheory

namespace FourManifoldQuotient

namespace UniversalHolonomy

section
variable {X : Type} [TopologicalSpace X]

def pathClass {a b : X} (γ : Path a b) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)

lemma pathClass_trans {a b c : X} (γ : Path a b) (δ : Path b c) : pathClass (γ.trans δ) = pathClass γ ≫ pathClass δ := rfl

variable [PathConnectedSpace X] (x : X)

noncomputable def pathFromBase (a : X) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk a :=
  pathClass (PathConnectedSpace.somePath x a)

noncomputable def loopOfPath {a b : X} (γ : Path a b) : FundamentalGroup X x :=
  pathFromBase x a ≫ pathClass γ ≫ inv (pathFromBase x b)

lemma mul_eq_comp (p q : FundamentalGroup X x) : q * p = p ≫ q := rfl

noncomputable def universalHolonomy : Holonomy X (FundamentalGroup X x) where
  toFun γ := (loopOfPath x γ)⁻¹
  eq_of_homotopic {a b γ δ} hh := by
    have : pathClass γ = pathClass δ := Path.Homotopic.Quotient.eq.mpr hh
    simp only [loopOfPath, this]
  map_trans γ δ := by
    rw [← mul_inv_rev, mul_eq_comp]
    congr 1
    simp [loopOfPath, pathClass_trans, Category.assoc]

lemma exists_universalHolonomy_eq (g : FundamentalGroup X x) : ∃ γ : Path x x, (universalHolonomy x).toFun γ = g := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep
    (inv (pathFromBase x x) ≫ (g⁻¹ : FundamentalGroup X x) ≫ pathFromBase x x : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
  refine ⟨γ, ?_⟩
  have h1 : pathClass γ = inv (pathFromBase x x) ≫ (g⁻¹ : FundamentalGroup X x) ≫ pathFromBase x x := hγ
  show (loopOfPath x γ)⁻¹ = g
  have h2 : loopOfPath x γ = g⁻¹ := by simp [loopOfPath, h1]
  rw [h2, inv_inv]

lemma homotopic_of_universalHolonomy_eq (γ δ : Path x x) (h : (universalHolonomy x).toFun γ = (universalHolonomy x).toFun δ) : γ.Homotopic δ := by
  have h1 : loopOfPath x γ = loopOfPath x δ := inv_injective h
  have e : ∀ η : Path x x, pathClass η = inv (pathFromBase x x) ≫ (loopOfPath x η : FundamentalGroupoid.mk x ⟶ _) ≫ pathFromBase x x := by
    intro η; simp [loopOfPath]
  have h2 : pathClass γ = pathClass δ := by rw [e γ, e δ, h1]
  exact Path.Homotopic.Quotient.eq.mp h2

end

section
variable {X G : Type} [TopologicalSpace X] [Group G]

lemma trans_mem_of_forall_mem {V : Set X} {a b c : X} {γ : Path a b} {δ : Path b c} (hγ : ∀ t, γ t ∈ V)
    (hδ : ∀ t, δ t ∈ V) : ∀ t, (γ.trans δ) t ∈ V := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

lemma symm_mem_of_forall_mem {V : Set X} {a b : X} {γ : Path a b} (hγ : ∀ t, γ t ∈ V) :
    ∀ t, γ.symm t ∈ V := fun _ => hγ _

lemma exists_path_to_mem_dense_of_isOpen [LocallyPathConnectedSpace X] {U O : Set X} (hU : Dense U)
    (hO : IsOpen O) {p : X} (hp : p ∈ O) : ∃ u ∈ U, ∃ α : Path p u, ∀ t, α t ∈ O := by
  obtain ⟨u, hu, huU⟩ := hU.inter_open_nonempty _ (hO.pathComponentIn p)
    ⟨p, mem_pathComponentIn_self hp⟩
  have hj : JoinedIn O p u := hu
  exact ⟨u, huU, hj.somePath, hj.somePath_mem⟩

lemma toFun_mem_of_mem_target {Y : Type} [TopologicalSpace Y] (H : Holonomy X G) (K : Subgroup G) (U : Set X)
    (c : C(Y, X)) (hK : (H.comap c).ValuedIn K (c ⁻¹' U) univ) (e : OpenPartialHomeomorph Y X)
    (hce : ⇑c = ⇑e) {p q : X} (ω : Path p q) (hω : ∀ t, ω t ∈ e.target) (hp : p ∈ U)
    (hq : q ∈ U) : H.toFun ω ∈ K := by
  have hr : ∀ t, c (e.symm (ω t)) = ω t := fun t => by rw [hce]; exact e.right_inv (hω t)
  have hp' : c (e.symm p) = p := by simpa using hr 0
  have hq' : c (e.symm q) = q := by simpa using hr 1
  let ω' : Path (e.symm p) (e.symm q) :=
    { toFun := fun t => e.symm (ω t)
      continuous_toFun := e.continuousOn_symm.comp_continuous ω.continuous hω
      source' := by simp
      target' := by simp }
  have h0 : e.symm p ∈ c ⁻¹' U := by show c (e.symm p) ∈ U; rw [hp']; exact hp
  have h1 : e.symm q ∈ c ⁻¹' U := by show c (e.symm q) ∈ U; rw [hq']; exact hq
  have k := hK ω' h0 h1 (fun _ => trivial)
  have k' : H.toFun (ω'.map c.continuous) ∈ K := k
  rwa [H.toFun_eq_of_coe_eq (ω'.map c.continuous) ω (funext hr)] at k'

end

end UniversalHolonomy

theorem existsUniversalHolonomy_holds : ExistsUniversalHolonomy := fun _ _ _ x =>
  ⟨UniversalHolonomy.universalHolonomy x, UniversalHolonomy.exists_universalHolonomy_eq x, UniversalHolonomy.homotopic_of_universalHolonomy_eq x⟩

instance instFactExistsUniversalHolonomy : Fact ExistsUniversalHolonomy := ⟨existsUniversalHolonomy_holds⟩

open UniversalHolonomy in
theorem subgroupHolonomyOfLocalHomeomorphCover_holds : SubgroupHolonomyOfLocalHomeomorphCover := by
  intro X G _ _ _ H K U ι Y _ c hU hloc hcov hK a b γ ha hb _
  have hch : ∀ x : X, ∃ i, ∃ e : OpenPartialHomeomorph (Y i) X, ⇑(c i) = ⇑e ∧ x ∈ e.target := by
    intro x
    obtain ⟨i, y, rfl⟩ := hcov x
    obtain ⟨e, hy, he⟩ := hloc i y
    exact ⟨i, e, he, by rw [he]; exact e.map_source hy⟩
  choose ix ex hce hxe using hch
  have hA : ∀ x {p q : X} (ω : Path p q), (∀ t, ω t ∈ (ex x).target) → p ∈ U → q ∈ U →
      H.toFun ω ∈ K := fun x _ _ ω hω hp hq =>
    toFun_mem_of_mem_target H K U (c (ix x)) (hK (ix x)) (ex x) (hce x) ω hω hp hq
  have hB : ∀ x, ∃ u ∈ U, ∃ τ : Path x u, ∀ t, τ t ∈ (ex x).target := fun x =>
    exists_path_to_mem_dense_of_isOpen hU (ex x).open_target (hxe x)
  choose u hu τ hτ using hB
  let H' := H.gaugeTransform (fun x => (H.toFun (τ x))⁻¹)
  have hH' : ∀ {p q : X} (δ : Path p q), H'.toFun δ = (H.toFun (τ p))⁻¹ * H.toFun δ * H.toFun (τ q) := by
    intro p q δ
    simp [H', Holonomy.gaugeTransform]
  have hloc' : ∀ x {p q : X} (δ : Path p q), (∀ t, δ t ∈ (ex x).target) → H'.toFun δ ∈ K := by
    intro x p q δ hδ
    obtain ⟨u1, hu1, α, hα⟩ := exists_path_to_mem_dense_of_isOpen hU
      ((ex p).open_target.inter (ex x).open_target) ⟨hxe p, by simpa using hδ 0⟩
    obtain ⟨u2, hu2, β, hβ⟩ := exists_path_to_mem_dense_of_isOpen hU
      ((ex q).open_target.inter (ex x).open_target) ⟨hxe q, by simpa using hδ 1⟩
    have k1 := hA p ((τ p).symm.trans α)
      (trans_mem_of_forall_mem (symm_mem_of_forall_mem (hτ p)) fun t => (hα t).1) (hu p) hu1
    have k2 := hA x (α.symm.trans (δ.trans β))
      (trans_mem_of_forall_mem (symm_mem_of_forall_mem fun t => (hα t).2) (trans_mem_of_forall_mem hδ fun t => (hβ t).2)) hu1 hu2
    have k3 := hA q (β.symm.trans (τ q))
      (trans_mem_of_forall_mem (symm_mem_of_forall_mem fun t => (hβ t).1) (hτ q)) hu2 (hu q)
    rw [H.map_trans, H.toFun_symm] at k1 k3
    rw [H.map_trans, H.map_trans, H.toFun_symm] at k2
    have k := K.mul_mem (K.mul_mem k1 k2) k3
    rw [hH']
    convert k using 1
    group
  have hall : H'.toFun γ ∈ K.toSubmonoid :=
    H'.toFun_mem_of_isOpen_cover (fun x => (ex x).target) (fun x => (ex x).open_target) (fun x => ⟨x, hxe x⟩)
      K.toSubmonoid (fun x _ _ δ hδ => hloc' x δ hδ) γ
  have ka := hA a (τ a) (hτ a) ha (hu a)
  have kb := hA b (τ b) (hτ b) hb (hu b)
  have e : H.toFun γ = H.toFun (τ a) * H'.toFun γ * (H.toFun (τ b))⁻¹ := by rw [hH']; group
  rw [e]
  exact K.mul_mem (K.mul_mem ka hall) (K.inv_mem kb)

end FourManifoldQuotient
