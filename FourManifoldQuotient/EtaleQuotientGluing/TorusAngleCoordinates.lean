import FourManifoldQuotient.EtaleQuotientGluing.GluedClosedManifold
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient.TorusAngleCoordinates

section
variable {E₁ E₂ E₃ H₁ H₂ H₃ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {P₁ P₂ P₃ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
  [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [TopologicalSpace P₃] [ChartedSpace H₃ P₃]

theorem isLocalDiffeomorphAt_of_contMDiffOn_inverse {f : P₁ → P₂} {g : P₂ → P₁} {S : Set P₁} {T : Set P₂} (hS : IsOpen S)
    (hT : IsOpen T) (hf : MapsTo f S T) (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (sf : ContMDiffOn I₁ I₂ ∞ f S) (sg : ContMDiffOn I₂ I₁ ∞ g T)
    {x : P₁} (hx : x ∈ S) : IsLocalDiffeomorphAt I₁ I₂ ∞ f x :=
  ⟨{ toFun := f, invFun := g, source := S, target := T, map_source' := hf, map_target' := hg,
     left_inv' := hgf, right_inv' := hfg, open_source := hS, open_target := hT,
     contMDiffOn_toFun := sf, contMDiffOn_invFun := sg }, hx, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_comp {f : P₁ → P₂} {g : P₂ → P₃} {x : P₁} {y : P₂}
    (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g y) (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : f x = y) : IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x := by
  subst h; exact hf.comp _ _ hg

end

noncomputable def anglesToTorus (x : (ℝ × ℝ) × ℂ) : CircleProdCircle × ℂ := ((Circle.exp x.1.1, Circle.exp x.1.2), x.2)

noncomputable def relativeArg (a : ℝ) (c : Circle) : ℝ := Complex.arg ((c * (Circle.exp a)⁻¹ : Circle) : ℂ)

noncomputable def torusToAngles (a b : ℝ) (y : CircleProdCircle × ℂ) : (ℝ × ℝ) × ℂ :=
  ((a + relativeArg a y.1.1, b + relativeArg b y.1.2), y.2)

theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h2 : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have h4 := Complex.imCLM.contDiff.contDiffAt.comp z h2
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [Complex.log_im]

theorem contMDiffAt_relativeArg (a : ℝ) {c : Circle}
    (hc : ((c * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (relativeArg a) c := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z * (Circle.exp a)⁻¹) :=
    contMDiff_id.mul contMDiff_const
  exact (contDiffAt_arg hc).contMDiffAt.comp c ((h1.comp h2).contMDiffAt)

theorem relativeArg_exp {a x : ℝ} (h : |x - a| < Real.pi) : relativeArg a (Circle.exp x) = x - a := by
  rw [relativeArg, ← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg]
  rw [abs_lt] at h
  exact Circle.arg_exp h.1 h.2.le

theorem exp_add_relativeArg (a : ℝ) (c : Circle) : Circle.exp (a + relativeArg a c) = c := by
  rw [Circle.exp_add, relativeArg, Circle.exp_arg]
  simp

theorem abs_relativeArg_lt_pi (a : ℝ) {c : Circle}
    (hc : ((c * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) : |relativeArg a c| < Real.pi := by
  rw [Complex.mem_slitPlane_iff_arg] at hc
  rw [abs_lt, relativeArg]
  exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) hc.1⟩

theorem exp_mem_slitPlane {x : ℝ} (h : |x| < Real.pi) : ((Circle.exp x : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [abs_lt] at h
  rw [Complex.mem_slitPlane_iff_arg, Circle.arg_exp h.1 h.2.le]
  exact ⟨h.2.ne, by simp⟩

theorem isLocalDiffeomorphAt_anglesToTorus (x : (ℝ × ℝ) × ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) modelWithCornersTorusComplex ∞ anglesToTorus x := by
  set a := x.1.1
  set b := x.1.2
  let S : Set ((ℝ × ℝ) × ℂ) := {y | |y.1.1 - a| < Real.pi ∧ |y.1.2 - b| < Real.pi}
  let T : Set (CircleProdCircle × ℂ) := {y | ((y.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane ∧
    ((y.1.2 * (Circle.exp b)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hS : IsOpen S := by
    refine (isOpen_lt (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℂ => |y.1.1 - a|)
      continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℂ => |y.1.2 - b|)
      continuous_const)
  have hT : IsOpen T := by
    refine (Complex.isOpen_slitPlane.preimage ?_).inter (Complex.isOpen_slitPlane.preimage ?_)
    · exact continuous_subtype_val.comp ((continuous_fst.comp continuous_fst).mul continuous_const)
    · exact continuous_subtype_val.comp ((continuous_snd.comp continuous_fst).mul continuous_const)
  have hsub : ∀ (u v : ℝ), Circle.exp u * (Circle.exp v)⁻¹ = Circle.exp (u - v) := by
    intro u v; rw [← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
  refine isLocalDiffeomorphAt_of_contMDiffOn_inverse (g := torusToAngles a b) hS hT ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine ⟨?_, ?_⟩
    · show ((Circle.exp y.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ _
      rw [hsub]; exact exp_mem_slitPlane hy.1
    · show ((Circle.exp y.1.2 * (Circle.exp b)⁻¹ : Circle) : ℂ) ∈ _
      rw [hsub]; exact exp_mem_slitPlane hy.2
  · intro y hy
    refine ⟨?_, ?_⟩
    · simpa [torusToAngles] using abs_relativeArg_lt_pi a hy.1
    · simpa [torusToAngles] using abs_relativeArg_lt_pi b hy.2
  · intro y hy
    simp only [torusToAngles, anglesToTorus, relativeArg_exp hy.1, relativeArg_exp hy.2]
    ext <;> simp
  · intro y _
    simp only [torusToAngles, anglesToTorus, exp_add_relativeArg]
  · intro y _
    have h1 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.1.1) :=
      (contDiff_fst.comp contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.1.2) :=
      (contDiff_snd.comp contDiff_fst).contMDiff
    have h3 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.2) :=
      contDiff_snd.contMDiff
    exact (((contMDiff_circleExp.comp h1).prodMk (contMDiff_circleExp.comp h2)).prodMk
      h3).contMDiffAt.contMDiffWithinAt
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    have g1 : ContMDiffAt modelWithCornersTorusComplex (𝓡 1) ∞ (fun y : CircleProdCircle × ℂ => y.1.1) y :=
      contMDiffAt_fst.comp y contMDiffAt_fst
    have g2 : ContMDiffAt modelWithCornersTorusComplex (𝓡 1) ∞ (fun y : CircleProdCircle × ℂ => y.1.2) y :=
      contMDiffAt_snd.comp y contMDiffAt_fst
    have k1 := (contMDiffAt_relativeArg a hy.1).comp y g1
    have k2 := (contMDiffAt_relativeArg b hy.2).comp y g2
    have h1 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℝ) ∞ (fun y : CircleProdCircle × ℂ => a + relativeArg a y.1.1) y :=
      contMDiffAt_const.add k1
    have h2 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℝ) ∞ (fun y : CircleProdCircle × ℂ => b + relativeArg b y.1.2) y :=
      contMDiffAt_const.add k2
    have h3 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℂ) ∞ (fun y : CircleProdCircle × ℂ => y.2) y := contMDiffAt_snd
    exact (h1.prodMk_space h2).prodMk_space h3
  · show |x.1.1 - x.1.1| < Real.pi ∧ |x.1.2 - x.1.2| < Real.pi
    simp [Real.pi_pos]

end FourManifoldQuotient.TorusAngleCoordinates
