import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import Mathlib.Analysis.Convex.Contractible

open Set unitInterval Classical

namespace FourManifoldQuotient
namespace PantsHolonomy

variable {X G : Type} [TopologicalSpace X] [Group G]

noncomputable def potential {Z : Type} [TopologicalSpace Z] (H : Holonomy Z G) (c z : Z) : G :=
  if h : Nonempty (Path c z) then H.toFun h.some else 1

theorem toFun_eq_potential_inv_mul_potential {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] (H : Holonomy Z G) (c : Z)
    {a b : Z} (γ : Path a b) : H.toFun γ = (potential H c a)⁻¹ * potential H c b := by
  have ha : Nonempty (Path c a) := ⟨PathConnectedSpace.somePath c a⟩
  have hb : Nonempty (Path c b) := ⟨PathConnectedSpace.somePath c b⟩
  have key : H.toFun (ha.some.trans γ) = H.toFun hb.some :=
    H.eq_of_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  rw [H.map_trans] at key
  simp only [potential, dif_pos ha, dif_pos hb]
  rw [← key]; group

theorem potential_self {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] (H : Holonomy Z G) (c : Z) :
    potential H c c = 1 := by
  have hc : Nonempty (Path c c) := ⟨Path.refl c⟩
  simp only [potential, dif_pos hc]
  rw [H.eq_of_homotopic (SimplyConnectedSpace.paths_homotopic hc.some (Path.refl c)), H.toFun_refl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pathOfLift {A : Set E} (f : C(A, X)) (α : C(I, E)) (hα : ∀ t, α t ∈ A) :
    Path (f ⟨α 0, hα 0⟩) (f ⟨α 1, hα 1⟩) where
  toFun t := f ⟨α t, hα t⟩
  continuous_toFun := f.continuous.comp (α.continuous.subtype_mk hα)
  source' := rfl
  target' := rfl

def segmentMap (x y : E) : C(I, E) := ⟨fun t => x + (t : ℝ) • (y - x), by fun_prop⟩

@[simp] theorem segmentMap_apply (x y : E) (t : I) : segmentMap x y t = x + (t : ℝ) • (y - x) := rfl
@[simp] theorem segmentMap_zero (x y : E) : segmentMap x y 0 = x := by simp
@[simp] theorem segmentMap_one (x y : E) : segmentMap x y 1 = y := by simp

theorem segmentMap_mem_of_starConvex {A : Set E} {c y : E} (hA : StarConvex ℝ c A) (hy : y ∈ A) (t : I) :
    segmentMap c y t ∈ A := by
  have := hA hy (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  convert this using 1
  simp only [segmentMap_apply, sub_smul, one_smul, smul_sub]; abel

theorem segmentMap_mem_of_convex {A : Set E} (hA : Convex ℝ A) {x y : E} (hx : x ∈ A) (hy : y ∈ A)
    (t : I) : segmentMap x y t ∈ A :=
  segmentMap_mem_of_starConvex (hA.starConvex hx) hy t

noncomputable def liftPotential (H : Holonomy X G) {A : Set E} (f : C(A, X)) (c z : E) : G :=
  if h : c ∈ A ∧ z ∈ A then potential (H.comap f) ⟨c, h.1⟩ ⟨z, h.2⟩ else 1

section
variable (H : Holonomy X G) {A : Set E} {c : E} (hA : StarConvex ℝ c A) (hc : c ∈ A) (f : C(A, X))
include hA hc

theorem toFun_eq_liftPotential_inv_mul_liftPotential {p q : X} (γ : Path p q) (α : C(I, E)) (hα : ∀ t, α t ∈ A)
    (hγ : ∀ t, γ t = f ⟨α t, hα t⟩) : H.toFun γ = (liftPotential H f c (α 0))⁻¹ * liftPotential H f c (α 1) := by
  haveI : ContractibleSpace A := hA.contractibleSpace ⟨c, hc⟩
  let α' : Path (⟨α 0, hα 0⟩ : A) ⟨α 1, hα 1⟩ :=
    ⟨⟨fun t => ⟨α t, hα t⟩, α.continuous.subtype_mk hα⟩, rfl, rfl⟩
  have h1 : H.toFun γ = (H.comap f).toFun α' := H.toFun_eq_of_coe_eq _ (α'.map f.continuous) (funext hγ)
  rw [h1, toFun_eq_potential_inv_mul_potential (H.comap f) ⟨c, hc⟩ α']
  simp [liftPotential, hc, hα]

theorem liftPotential_self : liftPotential H f c c = 1 := by
  have : ContractibleSpace A := hA.contractibleSpace ⟨c, hc⟩
  simp [liftPotential, hc, potential_self]

theorem liftPotential_add_eq_mul (v : E) (hv : ∀ z ∈ A, z + v ∈ A)
    (hf : ∀ z (hz : z ∈ A), f ⟨z + v, hv z hz⟩ = f ⟨z, hz⟩) {z : E} (hz : z ∈ A) :
    liftPotential H f c (z + v) = liftPotential H f c (c + v) * liftPotential H f c z := by
  have hα := segmentMap_mem_of_starConvex hA hz
  let β : C(I, E) := ⟨fun t => segmentMap c z t + v, by fun_prop⟩
  have hβ : ∀ t, β t ∈ A := fun t => hv _ (hα t)
  have e1 := toFun_eq_liftPotential_inv_mul_liftPotential H hA hc f (pathOfLift f (segmentMap c z) hα) (segmentMap c z) hα (fun t => rfl)
  have e2 := toFun_eq_liftPotential_inv_mul_liftPotential H hA hc f (pathOfLift f (segmentMap c z) hα) β hβ (fun t => (hf _ (hα t)).symm)
  have hb0 : β 0 = c + v := by simp [β]
  have hb1 : β 1 = z + v := by simp [β]
  rw [hb0, hb1, e1] at e2
  simp only [segmentMap_zero, segmentMap_one, liftPotential_self H hA hc f, inv_one, one_mul] at e2
  rw [e2]; group

end

end PantsHolonomy
end FourManifoldQuotient
