import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product

noncomputable section

open CategoryTheory

namespace ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def _root_.FundamentalGroup.prodMulEquiv (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.mk'
    { toFun := fun g =>
        (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y) g,
          FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y) g)
      invFun := fun ab =>
        FundamentalGroup.fromPath (Path.Homotopic.prod ab.1.toPath ab.2.toPath)
      left_inv := fun g => Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath g)
      right_inv := fun ab =>
        Prod.ext (Path.Homotopic.projLeft_prod ab.1.toPath ab.2.toPath)
          (Path.Homotopic.projRight_prod ab.1.toPath ab.2.toPath) }
    fun a b => Prod.ext (map_mul (FundamentalGroup.map _ _) a b)
      (map_mul (FundamentalGroup.map _ _) a b)

@[simp]
theorem _root_.FundamentalGroup.prodMulEquiv_apply_fst (x : X) (y : Y)
    (g : FundamentalGroup (X × Y) (x, y)) :
    (FundamentalGroup.prodMulEquiv x y g).1 =
      FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y) g :=
  rfl

@[simp]
theorem _root_.FundamentalGroup.prodMulEquiv_apply_snd (x : X) (y : Y)
    (g : FundamentalGroup (X × Y) (x, y)) :
    (FundamentalGroup.prodMulEquiv x y g).2 =
      FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y) g :=
  rfl

theorem _root_.FundamentalGroup.prodMulEquiv_apply (x : X) (y : Y)
    (g : FundamentalGroup (X × Y) (x, y)) :
    FundamentalGroup.prodMulEquiv x y g =
      (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x, y) g,
        FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ (x, y) g) :=
  rfl

theorem _root_.FundamentalGroup.prodMulEquiv_symm_apply (x : X) (y : Y)
    (a : FundamentalGroup X x) (b : FundamentalGroup Y y) :
    (FundamentalGroup.prodMulEquiv x y).symm (a, b) =
      FundamentalGroup.fromPath (Path.Homotopic.prod a.toPath b.toPath) :=
  rfl

@[simp]
theorem _root_.FundamentalGroup.prodMulEquiv_symm_apply_fromPath (x : X) (y : Y)
    (γ₁ : Path x x) (γ₂ : Path y y) :
    (FundamentalGroup.prodMulEquiv x y).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁),
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.prod γ₂)) :=
  rfl

@[simp]
theorem _root_.FundamentalGroup.prodMulEquiv_apply_fromPath_prod (x : X) (y : Y)
    (γ₁ : Path x x) (γ₂ : Path y y) :
    FundamentalGroup.prodMulEquiv x y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.prod γ₂))) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₂)) := by
  rw [← FundamentalGroup.prodMulEquiv_symm_apply_fromPath, MulEquiv.apply_symm_apply]

end

section

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

def _root_.FundamentalGroup.piMulEquiv (x : ∀ i, X i) :
    FundamentalGroup (∀ i, X i) x ≃* ∀ i, FundamentalGroup (X i) (x i) :=
  MulEquiv.mk'
    { toFun := fun g i => FundamentalGroup.map ⟨fun p => p i, continuous_apply i⟩ x g
      invFun := fun a => FundamentalGroup.fromPath (Path.Homotopic.pi fun i => (a i).toPath)
      left_inv := fun g => Path.Homotopic.pi_proj (FundamentalGroup.toPath g)
      right_inv := fun a => funext fun i => Path.Homotopic.proj_pi i fun i => (a i).toPath }
    fun a b => funext fun _ => map_mul (FundamentalGroup.map _ _) a b

@[simp]
theorem _root_.FundamentalGroup.piMulEquiv_apply (x : ∀ i, X i)
    (g : FundamentalGroup (∀ i, X i) x) (i : ι) :
    FundamentalGroup.piMulEquiv x g i =
      FundamentalGroup.map ⟨fun p => p i, continuous_apply i⟩ x g :=
  rfl

theorem _root_.FundamentalGroup.piMulEquiv_symm_apply (x : ∀ i, X i)
    (a : ∀ i, FundamentalGroup (X i) (x i)) :
    (FundamentalGroup.piMulEquiv x).symm a =
      FundamentalGroup.fromPath (Path.Homotopic.pi fun i => (a i).toPath) :=
  rfl

@[simp]
theorem _root_.FundamentalGroup.piMulEquiv_symm_apply_fromPath (x : ∀ i, X i)
    (γ : ∀ i, Path (x i) (x i)) :
    (FundamentalGroup.piMulEquiv x).symm
        (fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.pi γ)) :=
  Path.Homotopic.pi_lift γ

end

end ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

end
