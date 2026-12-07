import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BasedChainComplex
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Dimension.Localization

open Module

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleChainComplex

section

variable (ι : Type) [Fintype ι]

def intCastPi : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) := (Int.castRingHom ℚ).toIntAlgHom.toLinearMap.compLeft ι

omit [Fintype ι] in
@[simp] lemma intCastPi_apply (x : ι → ℤ) (i : ι) : intCastPi ι x i = (x i : ℚ) := rfl

instance instIsLocalizedModuleIntCastPi : IsLocalizedModule (nonZeroDivisors ℤ) (intCastPi ι) where
  map_units s := by
    have hs : ((s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero s.2
    refine (Module.End.isUnit_iff _).2 ⟨fun x y hxy => ?_, fun y => ⟨fun i => ((s : ℤ) : ℚ)⁻¹ * y i, ?_⟩⟩
    · ext i
      have := congrFun hxy i
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, zsmul_eq_mul] at this
      exact mul_left_cancel₀ hs this
    · ext i; simp [zsmul_eq_mul]
  surj y := by
    classical
    let D : ℕ := ∏ i, (y i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (y i).den_pos
    have hdvd : ∀ i, (y i).den ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hint : ∀ i, ∃ z : ℤ, (D : ℚ) * y i = z := by
      intro i
      obtain ⟨c, hc⟩ := hdvd i
      refine ⟨c * (y i).num, ?_⟩
      rw [hc]; push_cast
      rw [mul_comm ((y i).den : ℚ) c, mul_assoc, Rat.den_mul_eq_num]
    choose z hz using hint
    refine ⟨⟨z, ⟨D, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hDpos.ne')⟩⟩, ?_⟩
    ext i
    simp only [intCastPi_apply]
    rw [← hz i]
    show ((D : ℤ) • y) i = _
    simp [zsmul_eq_mul]
  exists_of_eq {x₁ x₂} h := ⟨1, by
    have : x₁ = x₂ := by ext i; have := congrFun h i; simpa using this
    rw [this]⟩

end

namespace BasedChainComplex

variable {m : ℕ} (H : BasedChainComplex m)

lemma intCastPi_comp_boundary (k : ℕ) : intCastPi (H.cells k) ∘ₗ H.boundary ℤ k = (H.boundary ℚ k).restrictScalars ℤ ∘ₗ intCastPi (H.cells (k + 1)) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  simp [boundary_apply, Matrix.mulVec, dotProduct, castBoundaryMatrix_apply]

lemma intCastPi_comp_boundaryToPred (k : ℕ) : intCastPi (H.cells (k - 1)) ∘ₗ H.boundaryToPred ℤ k = (H.boundaryToPred ℚ k).restrictScalars ℤ ∘ₗ intCastPi (H.cells k) := by
  cases k with
  | zero => refine LinearMap.ext fun x => funext fun i => ?_; simp [boundaryToPred]
  | succ k => exact H.intCastPi_comp_boundary k

lemma localizedMap_eq_restrictScalars {ι κ : Type} [Fintype ι] [Fintype κ] (g : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (g' : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (h : intCastPi κ ∘ₗ g = g'.restrictScalars ℤ ∘ₗ intCastPi ι) :
    IsLocalizedModule.map (nonZeroDivisors ℤ) (intCastPi ι) (intCastPi κ) g = g'.restrictScalars ℤ :=
  IsLocalizedModule.linearMap_ext (nonZeroDivisors ℤ) (intCastPi ι) (intCastPi κ) (by rw [IsLocalizedModule.map_comp, h])

lemma extendScalars_localizedMap_eq {ι κ : Type} [Fintype ι] [Fintype κ] (g : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (g' : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (h : intCastPi κ ∘ₗ g = g'.restrictScalars ℤ ∘ₗ intCastPi ι) :
    (IsLocalizedModule.map (nonZeroDivisors ℤ) (intCastPi ι) (intCastPi κ) g).extendScalarsOfIsLocalization (nonZeroDivisors ℤ) ℚ = g' := by
  apply LinearMap.restrictScalars_injective ℤ
  rw [LinearMap.restrictScalars_extendScalarsOfIsLocalization, localizedMap_eq_restrictScalars g g' h]

lemma localized_ker_boundaryToPred (k : ℕ) :
    (LinearMap.ker (H.boundaryToPred ℤ k)).localized' ℚ (nonZeroDivisors ℤ) (intCastPi (H.cells k)) = LinearMap.ker (H.boundaryToPred ℚ k) := by
  rw [LinearMap.localized'_ker_eq_ker_localizedMap ℚ (nonZeroDivisors ℤ) (intCastPi (H.cells k)) (intCastPi (H.cells (k - 1))),
    extendScalars_localizedMap_eq _ _ (H.intCastPi_comp_boundaryToPred k)]

lemma localized_range_boundary (k : ℕ) :
    (LinearMap.range (H.boundary ℤ k)).localized' ℚ (nonZeroDivisors ℤ) (intCastPi (H.cells k)) = LinearMap.range (H.boundary ℚ k) := by
  rw [LinearMap.localized'_range_eq_range_localizedMap ℚ (nonZeroDivisors ℤ) (intCastPi (H.cells (k + 1))) (intCastPi (H.cells k)),
    extendScalars_localizedMap_eq _ _ (H.intCastPi_comp_boundary k)]

lemma finrank_localized_intCastPi {ι : Type} [Fintype ι] (S : Submodule ℤ (ι → ℤ)) :
    finrank ℚ (S.localized' ℚ (nonZeroDivisors ℤ) (intCastPi ι)) = finrank ℤ S := by
  rw [IsLocalization.finrank_eq ℚ (nonZeroDivisors ℤ) le_rfl,
    IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) (S.toLocalized' ℚ (nonZeroDivisors ℤ) (intCastPi ι)) le_rfl]

lemma finrank_ker_boundaryToPred_rat_eq (k : ℕ) : finrank ℚ (LinearMap.ker (H.boundaryToPred ℚ k)) = finrank ℤ (LinearMap.ker (H.boundaryToPred ℤ k)) := by
  rw [← H.localized_ker_boundaryToPred k, finrank_localized_intCastPi]

lemma finrank_range_boundary_rat_eq (k : ℕ) : finrank ℚ (LinearMap.range (H.boundary ℚ k)) = finrank ℤ (LinearMap.range (H.boundary ℤ k)) := by
  rw [← H.localized_range_boundary k, finrank_localized_intCastPi]

section

variable (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]

omit [IsDomain R] [IsNoetherianRing R] in
lemma finrank_range_boundaryToCycles (k : ℕ) : finrank R (LinearMap.range (H.boundaryToCycles R k)) = finrank R (LinearMap.range (H.boundary R k)) := by
  have hle : LinearMap.range (H.boundary R k) ≤ LinearMap.ker (H.boundaryToPred R k) := by rintro _ ⟨x, rfl⟩; exact H.boundary_mem_ker_boundaryToPred R k x
  rw [range_boundaryToCycles, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]

theorem finrank_homology_eq_sub (k : ℕ) :
    finrank R (H.homology R k) = finrank R (LinearMap.ker (H.boundaryToPred R k)) - finrank R (LinearMap.range (H.boundary R k)) := by
  rw [(H.homologyEquivQuotient R k).finrank_eq, ← H.finrank_range_boundaryToCycles R k,
    ← Submodule.finrank_quotient_add_finrank (LinearMap.range (H.boundaryToCycles R k))]
  omega

end

theorem finrank_int_homology_eq_finrank_rat_homology (k : ℕ) : finrank ℤ (H.homology ℤ k) = finrank ℚ (H.homology ℚ k) := by
  rw [H.finrank_homology_eq_sub ℤ, H.finrank_homology_eq_sub ℚ, finrank_ker_boundaryToPred_rat_eq, finrank_range_boundary_rat_eq]

theorem Duality.finrank_int_homology_eq {H H' : BasedChainComplex m} (ρ : Duality H H') (k l : ℕ) (h : k + l = m) :
    finrank ℤ (H'.homology ℤ k) = finrank ℤ (H.homology ℤ l) := by
  rw [H'.finrank_int_homology_eq_finrank_rat_homology, H.finrank_int_homology_eq_finrank_rat_homology]
  exact ρ.finrank_rat_homology_eq k l h

end BasedChainComplex

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleChainComplex
