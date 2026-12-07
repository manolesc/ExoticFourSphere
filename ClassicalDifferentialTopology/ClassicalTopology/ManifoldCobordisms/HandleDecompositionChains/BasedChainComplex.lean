import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleChainComplex

structure BasedChainComplex (m : ℕ) : Type 1 where
  cells : ℕ → Type
  [instFintypeCells : ∀ k, Fintype (cells k)]
  [instDecidableEqCells : ∀ k, DecidableEq (cells k)]
  boundaryMatrix : ∀ k, Matrix (cells k) (cells (k + 1)) ℤ
  boundaryMatrix_mul_boundaryMatrix : ∀ k, boundaryMatrix k * boundaryMatrix (k + 1) = 0
  isEmpty_cells_of_lt : ∀ k, m < k → IsEmpty (cells k)

namespace BasedChainComplex

attribute [instance] instFintypeCells instDecidableEqCells

variable {m : ℕ} (H : BasedChainComplex m) (R : Type u) [CommRing R]

abbrev Chains (k : ℕ) : Type u := H.cells k → R

def castBoundaryMatrix (k : ℕ) : Matrix (H.cells k) (H.cells (k + 1)) R := (H.boundaryMatrix k).map (Int.castRingHom R)

lemma castBoundaryMatrix_apply (k : ℕ) (i : H.cells k) (j : H.cells (k + 1)) : H.castBoundaryMatrix R k i j = ((H.boundaryMatrix k i j : ℤ) : R) := rfl

lemma castBoundaryMatrix_mul_castBoundaryMatrix (k : ℕ) : H.castBoundaryMatrix R k * H.castBoundaryMatrix R (k + 1) = 0 := by
  rw [castBoundaryMatrix, castBoundaryMatrix, ← Matrix.map_mul, H.boundaryMatrix_mul_boundaryMatrix]
  ext i j
  simp

def boundary (k : ℕ) : H.Chains R (k + 1) →ₗ[R] H.Chains R k := (H.castBoundaryMatrix R k).mulVecLin

lemma boundary_apply (k : ℕ) (x : H.Chains R (k + 1)) : H.boundary R k x = H.castBoundaryMatrix R k *ᵥ x := rfl

lemma boundary_comp_boundary (k : ℕ) : H.boundary R k ∘ₗ H.boundary R (k + 1) = 0 := by
  rw [boundary, boundary, ← Matrix.mulVecLin_mul, castBoundaryMatrix_mul_castBoundaryMatrix, Matrix.mulVecLin_zero]

@[simp] lemma boundary_boundary_apply (k : ℕ) (x : H.Chains R (k + 2)) : H.boundary R k (H.boundary R (k + 1) x) = 0 := by
  rw [← LinearMap.comp_apply, boundary_comp_boundary, LinearMap.zero_apply]

def boundaryToPred : ∀ k : ℕ, H.Chains R k →ₗ[R] H.Chains R (k - 1)
  | 0 => 0
  | k + 1 => H.boundary R k

@[simp] lemma boundaryToPred_zero : H.boundaryToPred R 0 = 0 := rfl
@[simp] lemma boundaryToPred_succ (k : ℕ) : H.boundaryToPred R (k + 1) = H.boundary R k := rfl

lemma boundaryToPred_comp_boundary (k : ℕ) : H.boundaryToPred R k ∘ₗ H.boundary R k = 0 := by
  cases k with
  | zero => rfl
  | succ k => exact H.boundary_comp_boundary R k

def coboundary (k : ℕ) : H.Chains R k →ₗ[R] H.Chains R (k + 1) := (H.castBoundaryMatrix R k)ᵀ.mulVecLin

lemma coboundary_apply (k : ℕ) (y : H.Chains R k) : H.coboundary R k y = (H.castBoundaryMatrix R k)ᵀ *ᵥ y := rfl

def coboundaryFromPred : ∀ k : ℕ, H.Chains R (k - 1) →ₗ[R] H.Chains R k
  | 0 => 0
  | k + 1 => H.coboundary R k

@[simp] lemma coboundaryFromPred_zero : H.coboundaryFromPred R 0 = 0 := rfl
@[simp] lemma coboundaryFromPred_succ (k : ℕ) : H.coboundaryFromPred R (k + 1) = H.coboundary R k := rfl

@[simp] lemma ker_boundaryToPred_zero : LinearMap.ker (H.boundaryToPred R 0) = ⊤ := LinearMap.ker_zero
lemma ker_boundaryToPred_succ (k : ℕ) : LinearMap.ker (H.boundaryToPred R (k + 1)) = LinearMap.ker (H.boundary R k) := rfl
@[simp] lemma range_coboundaryFromPred_zero : LinearMap.range (H.coboundaryFromPred R 0) = ⊥ := LinearMap.range_zero
lemma range_coboundaryFromPred_succ (k : ℕ) : LinearMap.range (H.coboundaryFromPred R (k + 1)) = LinearMap.range (H.coboundary R k) := rfl

lemma coboundary_comp_coboundary (k : ℕ) : H.coboundary R (k + 1) ∘ₗ H.coboundary R k = 0 := by
  rw [coboundary, coboundary, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, castBoundaryMatrix_mul_castBoundaryMatrix, Matrix.transpose_zero,
    Matrix.mulVecLin_zero]

omit [CommRing R] in
lemma subsingleton_chains_of_lt {k : ℕ} (hk : m < k) : Subsingleton (H.Chains R k) := by
  have := H.isEmpty_cells_of_lt k hk
  infer_instance

lemma eq_zero_of_lt {k : ℕ} (hk : m < k) (x : H.Chains R k) : x = 0 :=
  (H.subsingleton_chains_of_lt R hk).elim x 0

lemma boundary_mem_ker_boundaryToPred (k : ℕ) (x : H.Chains R (k + 1)) : H.boundary R k x ∈ LinearMap.ker (H.boundaryToPred R k) := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, H.boundaryToPred_comp_boundary R k, LinearMap.zero_apply]

def boundaryToCycles (k : ℕ) : H.Chains R (k + 1) →ₗ[R] LinearMap.ker (H.boundaryToPred R k) := (H.boundary R k).codRestrict _ (H.boundary_mem_ker_boundaryToPred R k)

@[simp] lemma boundaryToCycles_apply_coe (k : ℕ) (x : H.Chains R (k + 1)) : (H.boundaryToCycles R k x : H.Chains R k) = H.boundary R k x := rfl

lemma range_boundaryToCycles (k : ℕ) :
    LinearMap.range (H.boundaryToCycles R k) = (LinearMap.range (H.boundary R k)).comap (LinearMap.ker (H.boundaryToPred R k)).subtype :=
  LinearMap.range_codRestrict _ _ _

noncomputable def toChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of R (H.Chains R k)) (fun k => ModuleCat.ofHom (H.boundary R k)) fun k => by
    rw [← ModuleCat.ofHom_comp, H.boundary_comp_boundary]; rfl

lemma toChainComplex_d_succ (k : ℕ) : (H.toChainComplex R).d (k + 1) k = ModuleCat.ofHom (H.boundary R k) := by
  simp [toChainComplex]

lemma toChainComplex_d_eq_zero (i j : ℕ) (h : i ≠ j + 1) : (H.toChainComplex R).d i j = 0 := by
  dsimp [toChainComplex]
  exact ChainComplex.of_d_ne _ _ h

noncomputable abbrev homology (k : ℕ) : ModuleCat.{u} R := (H.toChainComplex R).homology k

noncomputable def shortComplex (k : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (H.boundary R k) (H.boundaryToPred R k) (H.boundaryToPred_comp_boundary R k)

noncomputable def shortComplexIso (k : ℕ) : (H.toChainComplex R).sc' (k + 1) k (k - 1) ≅ H.shortComplex R k :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ ModuleCat.ofHom (H.boundary R k) = (H.toChainComplex R).d (k + 1) k ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp, toChainComplex_d_succ])
    (by
      cases k with
      | zero =>
        change 𝟙 _ ≫ ModuleCat.ofHom (H.boundaryToPred R 0) = (H.toChainComplex R).d 0 0 ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp, H.toChainComplex_d_eq_zero R 0 0 (by omega), boundaryToPred_zero,
          ModuleCat.ofHom_zero]
      | succ k =>
        change 𝟙 _ ≫ ModuleCat.ofHom (H.boundaryToPred R (k + 1)) = (H.toChainComplex R).d (k + 1) k ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp, toChainComplex_d_succ, boundaryToPred_succ])

noncomputable def homologyIsoShortComplex (k : ℕ) : H.homology R k ≅ (H.shortComplex R k).homology :=
  (H.toChainComplex R).homologyIsoSc' (k + 1) k (k - 1) (by simp) (by cases k <;> simp) ≪≫
    ShortComplex.homologyMapIso (H.shortComplexIso R k)

theorem isZero_homology_iff (k : ℕ) :
    IsZero (H.homology R k) ↔ LinearMap.range (H.boundary R k) = LinearMap.ker (H.boundaryToPred R k) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (k + 1) k (k - 1) (by simp) (by cases k <;> simp),
    ShortComplex.exact_iff_of_iso (H.shortComplexIso R k), shortComplex, ShortComplex.moduleCat_exact_iff_range_eq_ker]
  rfl

noncomputable def homologyEquivQuotient (k : ℕ) :
    H.homology R k ≃ₗ[R] (LinearMap.ker (H.boundaryToPred R k) ⧸ LinearMap.range (H.boundaryToCycles R k)) :=
  (H.homologyIsoShortComplex R k ≪≫ (H.shortComplex R k).moduleCatHomologyIso).toLinearEquiv

section

variable (F : Type u) [Field F]

noncomputable def boundaryRank : ℕ → ℕ
  | 0 => 0
  | k + 1 => (H.castBoundaryMatrix F k).rank

lemma finrank_range_boundaryToPred (k : ℕ) : Module.finrank F (LinearMap.range (H.boundaryToPred F k)) = H.boundaryRank F k := by
  cases k with
  | zero => rw [boundaryRank, boundaryToPred_zero, LinearMap.range_zero, finrank_bot]
  | succ k => rfl

lemma finrank_ker_boundaryToPred_add_boundaryRank (k : ℕ) :
    Module.finrank F (LinearMap.ker (H.boundaryToPred F k)) + H.boundaryRank F k = Fintype.card (H.cells k) := by
  rw [← finrank_range_boundaryToPred, add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

theorem finrank_homology_add_rank_add_boundaryRank (k : ℕ) :
    Module.finrank F (H.homology F k) + (H.castBoundaryMatrix F k).rank + H.boundaryRank F k = Fintype.card (H.cells k) := by
  have hle : LinearMap.range (H.boundary F k) ≤ LinearMap.ker (H.boundaryToPred F k) := by
    rintro _ ⟨x, rfl⟩; exact H.boundary_mem_ker_boundaryToPred F k x
  have h3 : Module.finrank F (LinearMap.range (H.boundaryToCycles F k)) = (H.castBoundaryMatrix F k).rank := by
    rw [range_boundaryToCycles, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]; rfl
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (H.boundaryToCycles F k))
  rw [(H.homologyEquivQuotient F k).finrank_eq, ← H.finrank_ker_boundaryToPred_add_boundaryRank F k, ← h1, h3]

lemma rank_eq_zero_of_isEmpty {ι κ : Type} [Fintype ι] [Fintype κ] [IsEmpty κ] (A : Matrix ι κ F) :
    A.rank = 0 := by
  have h := A.rank_le_card_width
  rw [Fintype.card_eq_zero] at h
  exact Nat.le_zero.mp h

end

def castUnit (u : ℤˣ) : R := ((u : ℤ) : R)

@[simp] lemma castUnit_mul_self (u : ℤˣ) : castUnit R u * castUnit R u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [castUnit]

structure Duality (H H' : BasedChainComplex m) where
  cellEquiv : ∀ k l, k + l = m → (H'.cells k ≃ H.cells l)
  cellSign : ∀ k, H'.cells k → ℤˣ
  degreeSign : ℕ → ℤˣ
  bd_eq_signed_transpose : ∀ (k l : ℕ) (h : k + 1 + l = m) (i : H'.cells k) (j : H'.cells (k + 1)),
    H'.boundaryMatrix k i j = degreeSign k * cellSign k i * H.boundaryMatrix l (cellEquiv (k + 1) l h j) (cellEquiv k (l + 1) (by omega) i) * cellSign (k + 1) j

namespace Duality

variable {R} {H H' : BasedChainComplex m} (ρ : Duality H H')

include ρ

def cumulativeDegreeSign (k : ℕ) : ℤˣ := ∏ j ∈ Finset.range k, ρ.degreeSign j

lemma cumulativeDegreeSign_succ (k : ℕ) : ρ.cumulativeDegreeSign (k + 1) = ρ.cumulativeDegreeSign k * ρ.degreeSign k := Finset.prod_range_succ _ _

variable (R)

def chainEquiv (k l : ℕ) (h : k + l = m) : H'.Chains R k ≃ₗ[R] H.Chains R l where
  toFun c a := castUnit R (ρ.cumulativeDegreeSign k) * castUnit R (ρ.cellSign k ((ρ.cellEquiv k l h).symm a)) * c ((ρ.cellEquiv k l h).symm a)
  invFun c i := castUnit R (ρ.cumulativeDegreeSign k) * castUnit R (ρ.cellSign k i) * c (ρ.cellEquiv k l h i)
  map_add' c c' := by ext a; simp only [Pi.add_apply]; ring
  map_smul' r c := by ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv c := by
    ext i
    simp only [Equiv.symm_apply_apply]
    calc _ = (castUnit R (ρ.cumulativeDegreeSign k) * castUnit R (ρ.cumulativeDegreeSign k)) * ((castUnit R (ρ.cellSign k i) * castUnit R (ρ.cellSign k i)) * c i) := by
          ring
      _ = c i := by rw [castUnit_mul_self, castUnit_mul_self, one_mul, one_mul]
  right_inv c := by
    ext a
    simp only [Equiv.apply_symm_apply]
    calc _ = (castUnit R (ρ.cumulativeDegreeSign k) * castUnit R (ρ.cumulativeDegreeSign k)) *
          ((castUnit R (ρ.cellSign k ((ρ.cellEquiv k l h).symm a)) * castUnit R (ρ.cellSign k ((ρ.cellEquiv k l h).symm a))) * c a) := by
          ring
      _ = c a := by rw [castUnit_mul_self, castUnit_mul_self, one_mul, one_mul]

lemma chainEquiv_apply (k l : ℕ) (h : k + l = m) (c : H'.Chains R k) (a : H.cells l) :
    ρ.chainEquiv R k l h c a =
      castUnit R (ρ.cumulativeDegreeSign k) * castUnit R (ρ.cellSign k ((ρ.cellEquiv k l h).symm a)) * c ((ρ.cellEquiv k l h).symm a) := rfl

lemma castBoundaryMatrix_eq (k l : ℕ) (h : k + 1 + l = m) (i : H'.cells k) (j : H'.cells (k + 1)) :
    H'.castBoundaryMatrix R k i j = castUnit R (ρ.degreeSign k) * castUnit R (ρ.cellSign k i) *
      H.castBoundaryMatrix R l (ρ.cellEquiv (k + 1) l h j) (ρ.cellEquiv k (l + 1) (by omega) i) * castUnit R (ρ.cellSign (k + 1) j) := by
  simp only [castBoundaryMatrix_apply, ρ.bd_eq_signed_transpose k l h i j, Int.cast_mul, castUnit]

theorem chainEquiv_boundary (k l : ℕ) (h : k + 1 + l = m) (c : H'.Chains R (k + 1)) :
    ρ.chainEquiv R k (l + 1) (by omega) (H'.boundary R k c) = H.coboundary R l (ρ.chainEquiv R (k + 1) l h c) := by
  ext a
  simp only [chainEquiv_apply, boundary_apply, coboundary_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (ρ.cellEquiv (k + 1) l h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply, ρ.castBoundaryMatrix_eq R k l h, Equiv.apply_symm_apply, cumulativeDegreeSign_succ]
  simp only [castUnit, Units.val_mul, Int.cast_mul]
  set s := ((ρ.cellSign k ((ρ.cellEquiv k (l + 1) (by omega)).symm a) : ℤ) : R) with hs
  have hss : s * s = 1 := by rw [hs]; exact castUnit_mul_self R _
  set p := ((ρ.cumulativeDegreeSign k : ℤ) : R)
  set q := ((ρ.degreeSign k : ℤ) : R)
  set t := ((ρ.cellSign (k + 1) j : ℤ) : R)
  set b := H.castBoundaryMatrix R l (ρ.cellEquiv (k + 1) l h j) a
  set x := c j
  calc p * s * (q * s * b * t * x) = (s * s) * (p * q * b * t * x) := by ring
    _ = p * q * b * t * x := by rw [hss, one_mul]
    _ = b * (p * q * t * x) := by ring

theorem map_ker_boundaryToPred (k l : ℕ) (h : k + l = m) :
    (LinearMap.ker (H'.boundaryToPred R k)).map (ρ.chainEquiv R k l h).toLinearMap = LinearMap.ker (H.coboundary R l) := by
  cases k with
  | zero =>
    have h1 : LinearMap.ker (H'.boundaryToPred R 0) = ⊤ := by simp
    have h2 : LinearMap.ker (H.coboundary R l) = ⊤ := by
      rw [eq_top_iff]; intro y _; rw [LinearMap.mem_ker]
      exact H.eq_zero_of_lt R (by omega) _
    rw [h1, h2, Submodule.map_top, LinearMap.range_eq_top]
    exact (ρ.chainEquiv R 0 l h).surjective
  | succ k =>
    rw [ker_boundaryToPred_succ]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have key := ρ.chainEquiv_boundary R k l (by omega) c
      rw [hc, map_zero] at key
      exact key.symm
    · intro hy
      refine ⟨(ρ.chainEquiv R (k + 1) l h).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      have key := ρ.chainEquiv_boundary R k l (by omega) ((ρ.chainEquiv R (k + 1) l h).symm y)
      rw [LinearEquiv.apply_symm_apply, hy] at key
      exact (ρ.chainEquiv R k (l + 1) (by omega)).injective (key.trans (map_zero _).symm)

theorem map_range_boundary (k l : ℕ) (h : k + l = m) :
    (LinearMap.range (H'.boundary R k)).map (ρ.chainEquiv R k l h).toLinearMap = LinearMap.range (H.coboundaryFromPred R l) := by
  cases l with
  | zero =>
    have h1 : LinearMap.range (H'.boundary R k) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨c, rfl⟩
      rw [H'.eq_zero_of_lt R (by omega) c, map_zero]; exact zero_mem _
    have h2 : LinearMap.range (H.coboundaryFromPred R 0) = ⊥ := by simp
    rw [h1, h2, Submodule.map_bot]
  | succ l =>
    rw [range_coboundaryFromPred_succ, LinearMap.range_eq_map, LinearMap.range_eq_map, ← Submodule.map_comp]
    have hsurj : Submodule.map (ρ.chainEquiv R (k + 1) l (by omega)).toLinearMap ⊤ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]; exact (ρ.chainEquiv R (k + 1) l _).surjective
    rw [← hsurj, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun c => ρ.chainEquiv_boundary R k l (by omega) c

section

variable (F : Type u) [Field F]

lemma rank_castBoundaryMatrix_eq (k l : ℕ) (h : k + 1 + l = m) : (H'.castBoundaryMatrix F k).rank = (H.castBoundaryMatrix F l).rank := by
  set B : Matrix (H'.cells k) (H'.cells (k + 1)) F :=
    (H.castBoundaryMatrix F l)ᵀ.submatrix (ρ.cellEquiv k (l + 1) (by omega)) (ρ.cellEquiv (k + 1) l h) with hB
  have hfac : H'.castBoundaryMatrix F k = Matrix.diagonal (fun i => castUnit F (ρ.degreeSign k) * castUnit F (ρ.cellSign k i)) * B *
      Matrix.diagonal (fun j => castUnit F (ρ.cellSign (k + 1) j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hB, Matrix.submatrix_apply, Matrix.transpose_apply,
      ρ.castBoundaryMatrix_eq F k l h]
  have hu : ∀ u : ℤˣ, IsUnit (castUnit F u) := fun u =>
    isUnit_iff_exists_inv.mpr ⟨_, castUnit_mul_self F u⟩
  have hD1 : IsUnit (Matrix.diagonal (fun i => castUnit F (ρ.degreeSign k) * castUnit F (ρ.cellSign k i))).det := by
    rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr fun i => (hu _).mul (hu _)
  have hD2 : IsUnit (Matrix.diagonal (fun j : H'.cells (k + 1) => castUnit F (ρ.cellSign (k + 1) j))).det := by
    rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr fun j => hu _
  rw [hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD2, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD1,
    hB, Matrix.rank_submatrix, Matrix.rank_transpose]

theorem finrank_homology_eq (k l : ℕ) (h : k + l = m) :
    Module.finrank F (H'.homology F k) = Module.finrank F (H.homology F l) := by
  have h1 := H'.finrank_homology_add_rank_add_boundaryRank F k
  have h2 := H.finrank_homology_add_rank_add_boundaryRank F l
  have hcard : Fintype.card (H'.cells k) = Fintype.card (H.cells l) := Fintype.card_congr (ρ.cellEquiv k l h)
  have hin : (H'.castBoundaryMatrix F k).rank = H.boundaryRank F l := by
    cases l with
    | zero =>
      have := H'.isEmpty_cells_of_lt (k + 1) (by omega)
      rw [boundaryRank]
      exact BasedChainComplex.rank_eq_zero_of_isEmpty F _
    | succ l => rw [boundaryRank]; exact ρ.rank_castBoundaryMatrix_eq F k l (by omega)
  have hout : H'.boundaryRank F k = (H.castBoundaryMatrix F l).rank := by
    cases k with
    | zero =>
      have := H.isEmpty_cells_of_lt (l + 1) (by omega)
      rw [boundaryRank]
      exact (BasedChainComplex.rank_eq_zero_of_isEmpty F _).symm
    | succ k => rw [boundaryRank]; exact ρ.rank_castBoundaryMatrix_eq F k l (by omega)
  omega

end

theorem finrank_rat_homology_eq (k l : ℕ) (h : k + l = m) :
    Module.finrank ℚ (H'.homology ℚ k) = Module.finrank ℚ (H.homology ℚ l) :=
  ρ.finrank_homology_eq ℚ k l h

end Duality

end BasedChainComplex

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleChainComplex
