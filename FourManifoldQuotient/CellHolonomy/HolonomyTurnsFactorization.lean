import FourManifoldQuotient.CellHolonomy.PathTurns

open Set unitInterval Real

namespace FourManifoldQuotient
namespace GenericLocusWinding

noncomputable def normalizeToCircle (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / (‖z‖ : ℂ)
  property := by
    simp [Submonoid.unitSphere, hz]

theorem phase_eq_normalizeToCircle (z : ℂ) (hz : z ≠ 0) : phase z = normalizeToCircle z hz := by
  apply Subtype.ext
  show Complex.exp (Complex.arg z * Complex.I) = z / (‖z‖ : ℂ)
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [eq_div_iff hn, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

noncomputable def angleMap : C(↥genericLocus, Circle) where
  toFun p := normalizeToCircle p.1.1 p.2.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous fun p : ↥genericLocus => p.1.1 := continuous_fst.comp continuous_subtype_val
    exact hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc))
      (fun p => by exact_mod_cast norm_ne_zero_iff.2 p.2.1)

theorem angleMap_eq_phase (p : ↥genericLocus) : angleMap p = phase p.1.1 := (phase_eq_normalizeToCircle _ p.2.1).symm

variable {G : Type} [Group G]

section
variable (v : FiveTuple G) (ha : v.first = v.third⁻¹) (hb : v.second = 1) (h2 : v.fourth = v.third) (h3 : v.fifth = v.third⁻¹)
include ha hb h2 h3

theorem vertexSubgroup_le_zpowers_third : v.vertexSubgroup ≤ Subgroup.zpowers v.third := by
  unfold FiveTuple.vertexSubgroup FaceGroupPresentation.vertexSubgroup
  rw [Subgroup.closure_le]
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  · rw [ha]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  · rw [hb]; exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
  · rw [h2]; exact Subgroup.mem_zpowers _
  · rw [h3]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

end

noncomputable def genericLocusPowTurnsHolonomy (c : G) : Holonomy ↥genericLocus G := (powTurnsHolonomy c).comap angleMap

theorem genericLocusPowTurnsHolonomy_toFun (c : G) {p q : ↥genericLocus} (γ : Path p q) :
    (genericLocusPowTurnsHolonomy c).toFun γ = c ^ pathTurns (γ.map angleMap.continuous) := rfl

noncomputable def holonomyDivPowTurns (K : Holonomy ↥genericLocus G) (c : G)
    (hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), K.toFun γ ∈ Subgroup.zpowers c) : Holonomy ↥genericLocus G where
  toFun γ := K.toFun γ * ((genericLocusPowTurnsHolonomy c).toFun γ)⁻¹
  eq_of_homotopic h := by rw [K.eq_of_homotopic h, (genericLocusPowTurnsHolonomy c).eq_of_homotopic h]
  map_trans γ δ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hK δ)
    rw [K.map_trans, (genericLocusPowTurnsHolonomy c).map_trans, genericLocusPowTurnsHolonomy_toFun, genericLocusPowTurnsHolonomy_toFun, ← hm, mul_inv_rev]
    simp only [← zpow_neg, mul_assoc, ← zpow_add]
    congr 2
    ring

theorem toFun_eq_holonomyDivPowTurns_mul_pow (K : Holonomy ↥genericLocus G) (c : G)
    (hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), K.toFun γ ∈ Subgroup.zpowers c) {p q : ↥genericLocus} (γ : Path p q) :
    K.toFun γ = (holonomyDivPowTurns K c hK).toFun γ * c ^ pathTurns (γ.map angleMap.continuous) := by
  show K.toFun γ = K.toFun γ * ((genericLocusPowTurnsHolonomy c).toFun γ)⁻¹ * c ^ _
  rw [genericLocusPowTurnsHolonomy_toFun]; group

theorem holonomyDivPowTurns_toFun_mem_zpowers (K : Holonomy ↥genericLocus G) (c : G)
    (hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), K.toFun γ ∈ Subgroup.zpowers c) {p q : ↥genericLocus} (γ : Path p q) :
    (holonomyDivPowTurns K c hK).toFun γ ∈ Subgroup.zpowers c :=
  Subgroup.mul_mem _ (hK γ) (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers c) _))

end GenericLocusWinding
end FourManifoldQuotient
