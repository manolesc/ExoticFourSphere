import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

namespace GaugeAlgebraBracketFormulas
open MonopoleEquations.InfinitesimalGaugeAlgebra

theorem adjointAction_def (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl

theorem bracket_def (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ η = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem inner_def (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪ξ, η⟫ = (∑ a : Fin r, ∑ k : Fin 3, ξ (.inl (a, k)) * η (.inl (a, k)))
    + ∑ b : Fin s, ξ (.inr b) * η (.inr b) := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_comm]

theorem conjImMatrix_star_apply (g : ℍ) (k l : Fin 3) : conjImMatrix (star g) k l = conjImMatrix g l k := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits] <;> ring

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem starCLM_apply (g : GaugeAmbientAlgebra r s) : starCLM g = star g := rfl

theorem continuousLinearMap_mul_apply (A B : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (x : InfinitesimalGaugeAlgebra r s) : (A * B) x = A (B x) := rfl

theorem adjointAction_eq_mulLeftRight : (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = fun g =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g
      (starCLM g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) := rfl

theorem fderiv_adjointAction_apply (g v : GaugeAmbientAlgebra r s) (ζ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) g v ζ =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (v * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star g + g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star v) := by
  have h1 := (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).hasFDerivAt.clm_apply
    (starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).hasFDerivAt (x := g)
  have h2 := (hasFDerivAt_const (InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) g).clm_comp
    (h1.clm_comp (hasFDerivAt_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s) g))
  rw [adjointAction_eq_mulLeftRight, h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
    ContinuousLinearMap.mulLeftRight_apply, starCLM_apply, map_add, ContinuousLinearMap.comp_apply]
  rw [add_comm]

end GaugeAlgebraBracketFormulas

namespace InfinitesimalGaugeAlgebra
open GaugeAlgebraBracketFormulas

theorem toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem couplingScale_apply (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : couplingScale t ξ α = t α.factor * ξ α := rfl
theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • basisVector α := by
  ext β; simp [basisVector, PiLp.single_apply, Pi.single_apply, -Fintype.sum_sum_type]
theorem inner_basisVector (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : ⟪ξ, basisVector α⟫ = ξ α := by
  simp [basisVector, PiLp.inner_apply, PiLp.single_apply, Pi.single_apply, -Fintype.sum_sum_type]
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : ofGaugeAlgebra (toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [ofGaugeAlgebra_inl, toGaugeAlgebra_fst, imCoords]
  · simp [ofGaugeAlgebra_inr, toGaugeAlgebra_snd]
theorem toGaugeAlgebra_injective : Function.Injective (toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := fun x y h => by
  rw [← ofGaugeAlgebra_toGaugeAlgebra x, h, ofGaugeAlgebra_toGaugeAlgebra]
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (toGaugeAlgebra ξ) = -toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd]
theorem toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star (g : GaugeAmbientAlgebra r s) : toGaugeAlgebra (ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst, ofGaugeAlgebra_inl, imCoords] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd, ofGaugeAlgebra_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : toGaugeAlgebra (ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : toGaugeAlgebra (adjointAction g ξ) = g * toGaugeAlgebra ξ * star g := by
  rw [adjointAction_def, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem toGaugeAlgebra_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : toGaugeAlgebra (bracket ξ η) = toGaugeAlgebra ξ * toGaugeAlgebra η - toGaugeAlgebra η * toGaugeAlgebra ξ := by
  rw [bracket_def, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  rw [star_sub, star_mul, star_mul, star_toGaugeAlgebra, star_toGaugeAlgebra]; noncomm_ring
theorem bracket_inl (ξ η : InfinitesimalGaugeAlgebra r s) (a : Fin r) (k : Fin 3) : bracket ξ η (.inl (a, k)) =
    2 * crossProduct (fun l => ξ (.inl (a, l))) (fun l => η (.inl (a, l))) k := by
  rw [bracket_def, ofGaugeAlgebra_inl]
  fin_cases k <;> simp [imCoords, toGaugeAlgebra_fst, cross_apply] <;> ring
theorem bracket_inr (ξ η : InfinitesimalGaugeAlgebra r s) (b : Fin s) : bracket ξ η (.inr b) = 0 := by
  rw [bracket_def, ofGaugeAlgebra_inr]; simp [toGaugeAlgebra_snd, mul_comm]
theorem adjointAction_inl (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) (k : Fin 3) :
    adjointAction g ξ (.inl (a, k)) = ∑ l, conjImMatrix (g.1 a) k l * ξ (.inl (a, l)) := by
  rw [adjointAction_def, ofGaugeAlgebra_inl]
  fin_cases k <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, toGaugeAlgebra_fst] <;> ring
theorem adjointAction_inr (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : adjointAction g ξ (.inr b) = ‖g.2 b‖ ^ 2 * ξ (.inr b) := by
  rw [adjointAction_def, ofGaugeAlgebra_inr, Complex.sq_norm]
  simp [toGaugeAlgebra_snd, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring
theorem bracket_anticomm (ξ η : InfinitesimalGaugeAlgebra r s) : bracket ξ η = -bracket η ξ := by
  apply toGaugeAlgebra_injective; rw [map_neg, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket]; noncomm_ring
theorem bracket_self (ξ : InfinitesimalGaugeAlgebra r s) : bracket ξ ξ = 0 := by
  apply toGaugeAlgebra_injective; simp [toGaugeAlgebra_bracket]
theorem bracket_bracket_cyclic_sum_eq_zero (ξ η ζ : InfinitesimalGaugeAlgebra r s) : bracket ξ (bracket η ζ) + bracket η (bracket ζ ξ) + bracket ζ (bracket ξ η) = 0 := by
  apply toGaugeAlgebra_injective; simp only [map_add, toGaugeAlgebra_bracket, map_zero]; noncomm_ring
theorem bracket_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : bracket (bracket ξ η) = bracket ξ * bracket η - bracket η * bracket ξ := by
  refine ContinuousLinearMap.ext fun ζ => toGaugeAlgebra_injective ?_
  simp only [ContinuousLinearMap.sub_apply, continuousLinearMap_mul_apply, map_sub, toGaugeAlgebra_bracket]
  noncomm_ring

theorem inner_bracket_eq_inner_bracket (ξ η ζ : InfinitesimalGaugeAlgebra r s) : ⟪bracket ξ η, ζ⟫ = ⟪ξ, bracket η ζ⟫ := by
  rw [inner_def, inner_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · simp [bracket_inl, Fin.sum_univ_three, cross_apply]; ring
  · simp [bracket_inr]
theorem inner_bracket_eq_neg_inner_bracket (ξ η ζ : InfinitesimalGaugeAlgebra r s) : ⟪bracket ξ η, ζ⟫ = -⟪η, bracket ξ ζ⟫ := by
  rw [inner_def, inner_def, neg_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    simp [bracket_inl, Fin.sum_univ_three, cross_apply]; ring
  · simp [bracket_inr]
theorem adjointAction_one : adjointAction (1 : GaugeAmbientAlgebra r s) = 1 := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  simp [toGaugeAlgebra_adjointAction]
theorem adjointAction_mul (g h : GaugeAmbientAlgebra r s) : adjointAction (g * h) = adjointAction g * adjointAction h := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  rw [continuousLinearMap_mul_apply, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, star_mul]; noncomm_ring
theorem inner_adjointAction_eq_inner_star (g : GaugeAmbientAlgebra r s) (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪adjointAction g ξ, η⟫ = ⟪ξ, adjointAction (star g) η⟫ := by
  rw [inner_def, inner_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun b _ => ?_)
  · simp only [adjointAction_inl, Prod.fst_star, Pi.star_apply, conjImMatrix_star_apply, Fin.sum_univ_three]; ring
  · simp only [adjointAction_inr, Prod.snd_star, Pi.star_apply, norm_star]; ring
theorem inner_adjointAction_adjointAction_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ η : InfinitesimalGaugeAlgebra r s) :
    ⟪adjointAction g ξ, adjointAction g η⟫ = ⟪ξ, η⟫ := by
  rw [inner_adjointAction_eq_inner_star, ← continuousLinearMap_mul_apply, ← adjointAction_mul, Unitary.star_mul_self_of_mem hg, adjointAction_one]; rfl
theorem norm_adjointAction_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) : ‖adjointAction g ξ‖ = ‖ξ‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_adjointAction_adjointAction_of_mem_unitary hg]
theorem adjointAction_bracket_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ η : InfinitesimalGaugeAlgebra r s) :
    adjointAction g (bracket ξ η) = bracket (adjointAction g ξ) (adjointAction g η) := by
  have h1 := Unitary.star_mul_self_of_mem hg
  have key : ∀ A B : GaugeAmbientAlgebra r s, g * A * star g * (g * B * star g) = g * (A * B) * star g := by
    intro A B
    calc g * A * star g * (g * B * star g) = g * A * (star g * g) * B * star g := by noncomm_ring
      _ = _ := by rw [h1]; noncomm_ring
  apply toGaugeAlgebra_injective
  rw [toGaugeAlgebra_adjointAction, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, key, key]; noncomm_ring
theorem contDiff_adjointAction : ContDiff ℝ ∞ (adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) := by
  rw [adjointAction_eq_mulLeftRight]
  exact contDiff_const.clm_comp (((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).contDiff.clm_apply
    starCLM.contDiff).clm_comp contDiff_const)
theorem fderiv_adjointAction_toGaugeAlgebra_mul (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    fderiv ℝ (adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) g (toGaugeAlgebra ξ * g) = bracket ξ * adjointAction g := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  rw [fderiv_adjointAction_apply, continuousLinearMap_mul_apply, bracket_def, toGaugeAlgebra_adjointAction]
  congr 1
  rw [star_mul, star_toGaugeAlgebra]; noncomm_ring
theorem couplingScale_adjointAction (t : GaugeFactor r s → ℝ) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : couplingScale t (adjointAction g ξ) = adjointAction g (couplingScale t ξ) := by
  ext (⟨a, k⟩ | b)
  · simp only [couplingScale_apply, adjointAction_inl, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [couplingScale_apply, adjointAction_inr, GaugeAlgebraBasisIndex.factor, Sum.map_inr]; ring
theorem couplingScale_bracket (t : GaugeFactor r s → ℝ) (ξ η : InfinitesimalGaugeAlgebra r s) : couplingScale t (bracket ξ η) = bracket ξ (couplingScale t η) := by
  ext (⟨a, k⟩ | b)
  · simp only [couplingScale_apply, bracket_inl, GaugeAlgebraBasisIndex.factor, Sum.map_inl]
    fin_cases k <;> simp [cross_apply] <;> ring
  · simp [couplingScale_apply, bracket_inr]
theorem couplingScale_couplingScale (t u : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : couplingScale t (couplingScale u ξ) = couplingScale (t * u) ξ := by
  ext α; simp only [couplingScale_apply, Pi.mul_apply]; ring
theorem couplingScale_one (ξ : InfinitesimalGaugeAlgebra r s) : couplingScale 1 ξ = ξ := by
  ext α; simp [couplingScale_apply]
theorem inner_couplingScale (t : GaugeFactor r s → ℝ) (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪couplingScale t ξ, η⟫ = ⟪ξ, couplingScale t η⟫ := by
  rw [inner_def, inner_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_)
    (Finset.sum_congr rfl fun b _ => ?_) <;> simp only [couplingScale_apply] <;> ring
theorem inner_couplingScale_self (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : ⟪couplingScale t ξ, ξ⟫ = ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * ξ α ^ 2 := by
  rw [inner_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_)
    (Finset.sum_congr rfl fun b _ => ?_) <;> simp only [couplingScale_apply] <;> ring
end InfinitesimalGaugeAlgebra
end MonopoleEquations
