import MonopoleEquations.GaugeRepresentations.BifundamentalIrreducible
import MonopoleEquations.GaugeRepresentations.DoubletTrifundamentalIrreducible
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicInvariantSubspace
open UnitChargeBlockCriterion
variable {r s : ℕ}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def toLpLinearMap : (ι → ℍ) →ₗ[ℝ] QuaternionInnerProductSpace ι where
  toFun w := WithLp.toLp 2 w
  map_add' x y := rfl
  map_smul' c x := rfl

def inlLinearMap : (ι → ℍ) →ₗ[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) where
  toFun w := WithLp.toLp 2 (Sum.elim w 0)
  map_add' x y := by refine PiLp.ext fun j => ?_; rcases j with i | i <;> simp
  map_smul' c x := by refine PiLp.ext fun j => ?_; rcases j with i | i <;> simp

def inrLinearMap : (κ → ℍ) →ₗ[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) where
  toFun w := WithLp.toLp 2 (Sum.elim 0 w)
  map_add' x y := by refine PiLp.ext fun j => ?_; rcases j with i | i <;> simp
  map_smul' c x := by refine PiLp.ext fun j => ?_; rcases j with i | i <;> simp

@[simp] theorem toLpLinearMap_apply (w : ι → ℍ) (i : ι) : toLpLinearMap w i = w i := rfl
@[simp] theorem inlLinearMap_apply_inl (w : ι → ℍ) (i : ι) : (inlLinearMap w : QuaternionInnerProductSpace (ι ⊕ κ)) (.inl i) = w i := rfl
@[simp] theorem inlLinearMap_apply_inr (w : ι → ℍ) (i : κ) : (inlLinearMap w : QuaternionInnerProductSpace (ι ⊕ κ)) (.inr i) = 0 := rfl
@[simp] theorem inrLinearMap_apply_inl (w : κ → ℍ) (i : ι) : (inrLinearMap w : QuaternionInnerProductSpace (ι ⊕ κ)) (.inl i) = 0 := rfl
@[simp] theorem inrLinearMap_apply_inr (w : κ → ℍ) (i : κ) : (inrLinearMap w : QuaternionInnerProductSpace (ι ⊕ κ)) (.inr i) = w i := rfl
end

theorem spComponent_basisVector_inl (a b : Fin r) (k : Fin 3) :
    (InfinitesimalGaugeAlgebra.basisVector (.inl (a, k)) : InfinitesimalGaugeAlgebra r s).spComponent b = if b = a then imaginaryUnits k else 0 := by
  split_ifs with h
  · subst h; ext <;> fin_cases k <;> simp [InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, imaginaryUnits]
  · ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, h]

theorem basisVector_inl_apply_inr (p : Fin r × Fin 3) (b : Fin s) : (InfinitesimalGaugeAlgebra.basisVector (.inl p) : InfinitesimalGaugeAlgebra r s) (.inr b) = 0 := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]

theorem bifundamentalAction_zero (x y : ℍ) (θ : ℝ) (i : BifundamentalIndex) : bifundamentalAction x y θ (fun _ => 0) i = 0 := by simp [bifundamentalAction]
theorem doubletAction_zero_right (x : ℍ) (θ : ℝ) (a : Fin 2) : doubletAction x θ (fun _ => 0) a = 0 := by simp [doubletAction]
theorem trifundamentalAction_zero_right (x y z : ℍ) (m : Fin 4) : trifundamentalAction x y z (fun _ => 0) m = 0 := by simp [trifundamentalAction]

theorem submodule_trivial_or_top_of_bifundamentalAction_mem (i0 i1 : Fin r) (h : i1 ≠ i0) (c : Fin s) (N : Submodule ℝ (BifundamentalIndex → ℍ))
    (hN : ∀ w ∈ N, (∀ a : ℍ, (fun i => a * w i) ∈ N) ∧
      ∀ ξ : InfinitesimalGaugeAlgebra r s, (fun i => bifundamentalAction (ξ.spComponent i0) (ξ.spComponent i1) (ξ (.inr c)) w i) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine bifundamental_submodule_trivial_or_eq_top N (fun w hw => (hN w hw).1) (fun w hw k => ?_) (fun w hw k => ?_) (fun w hw => ?_)
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inl (i0, k)))
    simpa [spComponent_basisVector_inl, basisVector_inl_apply_inr, h] using this
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inl (i1, k)))
    simpa [spComponent_basisVector_inl, basisVector_inl_apply_inr, h, Ne.symm h] using this
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inr c))
    simpa [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr] using this

theorem submodule_trivial_or_top_of_doubletAction_mem (i0 : Fin r) (c : Fin s) (N : Submodule ℝ (Fin 2 → ℍ))
    (hN : ∀ w ∈ N, (∀ a : ℍ, (fun i => a * w i) ∈ N) ∧
      ∀ ξ : InfinitesimalGaugeAlgebra r s, (fun a => doubletAction (ξ.spComponent i0) (ξ (.inr c)) w a) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine doublet_submodule_trivial_or_eq_top N (fun w hw => (hN w hw).1) (fun w hw k => ?_) (fun w hw => ?_)
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inl (i0, k)))
    simpa [spComponent_basisVector_inl, basisVector_inl_apply_inr] using this
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inr c))
    simpa [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr] using this

theorem submodule_trivial_or_top_of_trifundamentalAction_mem (i0 i1 i2 : Fin r) (h10 : i1 ≠ i0) (h20 : i2 ≠ i0) (h21 : i2 ≠ i1)
    (N : Submodule ℝ (Fin 4 → ℍ))
    (hN : ∀ w ∈ N, (∀ a : ℍ, (fun i => a * w i) ∈ N) ∧
      ∀ ξ : InfinitesimalGaugeAlgebra r s, (fun m => trifundamentalAction (ξ.spComponent i0) (ξ.spComponent i1) (ξ.spComponent i2) w m) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine trifundamental_submodule_trivial_or_eq_top N (fun w hw => (hN w hw).1) (fun w hw k => ?_) (fun w hw k => ?_)
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inl (i0, k)))
    simpa [spComponent_basisVector_inl, h10, h20] using this
  · have := (hN w hw).2 (InfinitesimalGaugeAlgebra.basisVector (.inl (i1, k)))
    simpa [spComponent_basisVector_inl, Ne.symm h10, h21] using this

end QuaternionicInvariantSubspace
end MonopoleEquations
