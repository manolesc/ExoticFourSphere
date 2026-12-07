import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SubdivisionDiameter
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SimplicialChainComplex
set_option backward.isDefEq.respectTransparency false

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex AffineSingularSimplices LinearChain
open scoped Simplicial

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Set X} {n k : ℕ}

lemma range_toContinuousMap_app_subset (τ : Simplex X n) (ν : Simplex (SimplexCategory.toTop.{w}.obj ⦋n⦌) k) :
    Set.range (Simplex.toContinuousMap ((TopCat.toSSet.map τ.hom).app (op ⦋k⦌) ν)) ⊆ Set.range τ.toContinuousMap := by
  rintro _ ⟨p, rfl⟩
  rw [Simplex.toContinuousMap_toSSet_map_apply]
  exact ⟨(ν.toContinuousMap p).down, rfl⟩

lemma IsSmall.map_hom_app {τ : Simplex X n} (hτ : IsSmall U τ) (ν : Simplex (SimplexCategory.toTop.{w}.obj ⦋n⦌) k) :
    IsSmall U ((TopCat.toSSet.map τ.hom).app (op ⦋k⦌) ν) := by
  obtain ⟨j, hj⟩ := hτ
  exact ⟨j, (range_toContinuousMap_app_subset τ ν).trans hj⟩

lemma IsSmall.forallMemSupport_pushforward_hom {τ : Simplex X n} (hτ : IsSmall U τ)
    (c : Chain (SimplexCategory.toTop.{w}.obj ⦋n⦌) k) : ForallMemSupport (IsSmall U) (pushforward τ.hom k c) := by
  rw [pushforward, Finsupp.lmapDomain_apply]
  exact ForallMemSupport.mapDomain (P := fun _ => True) (fun _ _ => trivial) _ fun ν _ => hτ.map_hom_app ν

lemma ForallMemSupport.isSmall_singularSubdivisionHomotopy {c : Chain X n} (hc : ForallMemSupport (IsSmall U) c) : ForallMemSupport (IsSmall U) (singularSubdivisionHomotopy X n c) :=
  ForallMemSupport.of_linearMap (singularSubdivisionHomotopy X n) (fun τ hτ => by rw [← single, singularSubdivisionHomotopy_single]; exact hτ.forallMemSupport_pushforward_hom _) hc

lemma IsSmall.face {σ : Simplex X (n + 1)} (hσ : IsSmall U σ) (i : Fin (n + 2)) :
    IsSmall U ((TopCat.toSSet.obj X).δ i σ) := by
  obtain ⟨j, hj⟩ := hσ
  refine ⟨j, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [SimplicialObject.δ, Simplex.toContinuousMap_map]
  exact hj ⟨_, rfl⟩

lemma ForallMemSupport.isSmall_boundary {c : Chain X (n + 1)} (hc : ForallMemSupport (IsSmall U) c) : ForallMemSupport (IsSmall U) (boundary X n c) := by
  refine ForallMemSupport.of_linearMap (boundary X n) (fun τ hτ => ?_) hc
  rw [boundary_single]
  exact ForallMemSupport.sum _ fun i _ => (forallMemSupport_single (hτ.face i)).zsmul _

variable (U) (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ)

def finenessSubdivisionHomotopy (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.lift _ ℤ _ fun σ : Simplex X n => subdivisionHomotopy X (fineness U hU hcov σ) n (single σ)

lemma finenessSubdivisionHomotopy_single (σ : Simplex X n) :
    finenessSubdivisionHomotopy U hU hcov n (single σ) = subdivisionHomotopy X (fineness U hU hcov σ) n (single σ) := by
  simp [finenessSubdivisionHomotopy, Finsupp.lift_apply]

lemma finenessSubdivisionHomotopy_single_of_isSmall {σ : Simplex X n} (hσ : IsSmall U σ) : finenessSubdivisionHomotopy U hU hcov n (single σ) = 0 := by
  rw [finenessSubdivisionHomotopy_single, fineness_eq_zero_of_isSmall hU hcov hσ, subdivisionHomotopy_zero, LinearMap.zero_apply]

def idSubBoundaryHomotopy (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n :=
  match n with
  | 0 => LinearMap.id - boundary X 0 ∘ₗ finenessSubdivisionHomotopy U hU hcov 0
  | n + 1 => LinearMap.id - boundary X (n + 1) ∘ₗ finenessSubdivisionHomotopy U hU hcov (n + 1) - finenessSubdivisionHomotopy U hU hcov n ∘ₗ boundary X n

lemma subdivisionChainMap_zero : idSubBoundaryHomotopy U hU hcov 0 = LinearMap.id - boundary X 0 ∘ₗ finenessSubdivisionHomotopy U hU hcov 0 := rfl
lemma subdivisionChainMap_succ (n : ℕ) : idSubBoundaryHomotopy U hU hcov (n + 1) =
    LinearMap.id - boundary X (n + 1) ∘ₗ finenessSubdivisionHomotopy U hU hcov (n + 1) - finenessSubdivisionHomotopy U hU hcov n ∘ₗ boundary X n := rfl

theorem boundary_comp_subdivisionChainMap (n : ℕ) : boundary X n ∘ₗ idSubBoundaryHomotopy U hU hcov (n + 1) = idSubBoundaryHomotopy U hU hcov n ∘ₗ boundary X n := by
  cases n with
  | zero =>
    rw [subdivisionChainMap_succ, subdivisionChainMap_zero, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_id, LinearMap.id_comp, ← LinearMap.comp_assoc, boundary_comp_boundary, LinearMap.zero_comp,
      sub_zero, LinearMap.comp_assoc]
  | succ n =>
    rw [subdivisionChainMap_succ, subdivisionChainMap_succ, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp]
    have h1 : boundary X (n + 1) ∘ₗ (boundary X (n + 1 + 1) ∘ₗ finenessSubdivisionHomotopy U hU hcov (n + 1 + 1)) = 0 := by
      rw [← LinearMap.comp_assoc, boundary_comp_boundary, LinearMap.zero_comp]
    have h2 : (finenessSubdivisionHomotopy U hU hcov n ∘ₗ boundary X n) ∘ₗ boundary X (n + 1) = 0 := by
      rw [LinearMap.comp_assoc, boundary_comp_boundary, LinearMap.comp_zero]
    rw [h1, h2, sub_zero, sub_zero, LinearMap.comp_assoc]

lemma id_sub_subdivisionChainMap_succ (n : ℕ) :
    LinearMap.id - idSubBoundaryHomotopy U hU hcov (n + 1) = boundary X (n + 1) ∘ₗ finenessSubdivisionHomotopy U hU hcov (n + 1) + finenessSubdivisionHomotopy U hU hcov n ∘ₗ boundary X n := by
  rw [subdivisionChainMap_succ]; abel

lemma id_sub_subdivisionChainMap_zero : LinearMap.id - idSubBoundaryHomotopy U hU hcov 0 = boundary X 0 ∘ₗ finenessSubdivisionHomotopy U hU hcov 0 := by
  rw [subdivisionChainMap_zero]; abel

theorem subdivisionChainMap_eq_self_of_forallMemSupport_isSmall {c : Chain X n} (hc : ForallMemSupport (IsSmall U) c) : idSubBoundaryHomotopy U hU hcov n c = c := by
  have hD : ∀ {k : ℕ} {c : Chain X k}, ForallMemSupport (IsSmall U) c → finenessSubdivisionHomotopy U hU hcov k c = 0 := by
    intro k c hc
    classical
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    rw [← Finsupp.smul_single_one, map_zsmul, ← single, finenessSubdivisionHomotopy_single_of_isSmall U hU hcov (hc τ hτ), smul_zero]
  cases n with
  | zero => rw [subdivisionChainMap_zero, LinearMap.sub_apply, LinearMap.comp_apply, hD hc, map_zero, sub_zero, LinearMap.id_apply]
  | succ n =>
    rw [subdivisionChainMap_succ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hD hc, hD hc.isSmall_boundary, map_zero, sub_zero, sub_zero, LinearMap.id_apply]

theorem forallMemSupport_isSmall_subdivisionChainMap_single (σ : Simplex X n) : ForallMemSupport (IsSmall U) (idSubBoundaryHomotopy U hU hcov n (single σ)) := by
  cases n with
  | zero =>
    rw [subdivisionChainMap_zero, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, finenessSubdivisionHomotopy_single,
      ← LinearMap.comp_apply, boundary_comp_subdivisionHomotopy_zero, LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    exact (isFine_fineness hU hcov σ).forallMemSupport_isSmall_iteratedSubdivision
  | succ n =>
    set m := fineness U hU hcov σ with hm
    have key : idSubBoundaryHomotopy U hU hcov (n + 1) (single σ) =
        iteratedSubdivision X m (n + 1) (single σ) + (subdivisionHomotopy X m n (boundary X n (single σ)) - finenessSubdivisionHomotopy U hU hcov n (boundary X n (single σ))) := by
      have h := LinearMap.congr_fun (boundary_comp_subdivisionHomotopy_succ X m n) (single σ)
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at h
      rw [subdivisionChainMap_succ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, finenessSubdivisionHomotopy_single, ← hm, eq_sub_of_add_eq h]
      abel
    rw [key]
    refine ForallMemSupport.add (isFine_fineness hU hcov σ).forallMemSupport_isSmall_iteratedSubdivision ?_
    rw [← LinearMap.sub_apply, boundary_single, map_sum]
    refine ForallMemSupport.sum _ fun i _ => ?_
    rw [map_zsmul]
    refine ForallMemSupport.zsmul ?_ _
    rw [LinearMap.sub_apply, ← single, finenessSubdivisionHomotopy_single]
    have hle : fineness U hU hcov ((TopCat.toSSet.obj X).δ i σ) ≤ m := fineness_face_le hU hcov σ i
    rw [subdivisionHomotopy, subdivisionHomotopy, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_range_add_sum_Ico _ hle,
      add_sub_cancel_left]
    refine ForallMemSupport.sum _ fun j hj => ?_
    rw [LinearMap.comp_apply]
    refine ForallMemSupport.isSmall_singularSubdivisionHomotopy ?_
    exact (isFine_of_fineness_le hU hcov (Finset.mem_Ico.mp hj).1).forallMemSupport_isSmall_iteratedSubdivision

theorem forallMemSupport_isSmall_subdivisionChainMap (c : Chain X n) : ForallMemSupport (IsSmall U) (idSubBoundaryHomotopy U hU hcov n c) :=
  ForallMemSupport.of_linearMap (P := fun _ => True) (idSubBoundaryHomotopy U hU hcov n)
    (fun σ _ => forallMemSupport_isSmall_subdivisionChainMap_single U hU hcov σ) (fun _ _ => trivial)

def smallChainRestriction (n : ℕ) : Chain X n →ₗ[ℤ] IntegralChain (smallSimplicialSet X U) n :=
  Finsupp.lsubtypeDomain ((smallSubcomplex X U).obj (op ⦋n⦌))

lemma smallChainRestriction_apply (c : Chain X n) (s : (smallSimplicialSet X U).obj (op ⦋n⦌)) : smallChainRestriction U n c s = c s.val := rfl

abbrev smallChainInclusion (n : ℕ) : IntegralChain (smallSimplicialSet X U) n →ₗ[ℤ] Chain X n := simplicialChainPushforward (smallSimplicialSetInclusion X U) n

lemma smallChainInclusion_apply (c : IntegralChain (smallSimplicialSet X U) n) : smallChainInclusion U n c = Finsupp.mapDomain Subtype.val c := rfl

lemma smallChainInclusion_injective : Function.Injective (smallChainInclusion U n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

lemma forallMemSupport_isSmall_smallChainInclusion (c : IntegralChain (smallSimplicialSet X U) n) : ForallMemSupport (IsSmall U) (smallChainInclusion U n c) := by
  rw [smallChainInclusion_apply]
  exact ForallMemSupport.mapDomain (P := fun _ => True) (fun _ _ => trivial) _ fun s _ => s.2

lemma smallChainRestriction_smallChainInclusion (c : IntegralChain (smallSimplicialSet X U) n) : smallChainRestriction U n (smallChainInclusion U n c) = c := by
  ext s
  rw [smallChainRestriction_apply, smallChainInclusion_apply, Finsupp.mapDomain_apply Subtype.val_injective]
  rfl

lemma smallChainInclusion_smallChainRestriction {c : Chain X n} (hc : ForallMemSupport (IsSmall U) c) : smallChainInclusion U n (smallChainRestriction U n c) = c := by
  classical
  ext σ
  rw [smallChainInclusion_apply]
  by_cases hσ : IsSmall U σ
  · have : σ = (⟨σ, hσ⟩ : (smallSimplicialSet X U).obj (op ⦋n⦌)).val := rfl
    rw [this, Finsupp.mapDomain_apply Subtype.val_injective]
    rfl
  · rw [Finsupp.mapDomain_notin_range]
    · by_contra h
      exact hσ (hc σ (Finsupp.mem_support_iff.mpr (Ne.symm h)))
    · rintro ⟨s, rfl⟩; exact hσ s.2

def deformToSmallChain (n : ℕ) : Chain X n →ₗ[ℤ] IntegralChain (smallSimplicialSet X U) n := smallChainRestriction U n ∘ₗ idSubBoundaryHomotopy U hU hcov n

lemma smallChainInclusion_comp_deformToSmallChain (n : ℕ) : smallChainInclusion U n ∘ₗ deformToSmallChain U hU hcov n = idSubBoundaryHomotopy U hU hcov n :=
  LinearMap.ext fun c => smallChainInclusion_smallChainRestriction U (forallMemSupport_isSmall_subdivisionChainMap U hU hcov c)

lemma smallChainInclusion_comp_simplicialBoundary (n : ℕ) : smallChainInclusion U n ∘ₗ simplicialBoundary (smallSimplicialSet X U) n = boundary X n ∘ₗ smallChainInclusion U (n + 1) :=
  (simplicialBoundary_comp_simplicialChainPushforward (smallSimplicialSetInclusion X U) n).symm

theorem simplicialBoundary_comp_deformToSmallChain (n : ℕ) : simplicialBoundary (smallSimplicialSet X U) n ∘ₗ deformToSmallChain U hU hcov (n + 1) = deformToSmallChain U hU hcov n ∘ₗ boundary X n := by
  apply LinearMap.ext; intro c
  apply smallChainInclusion_injective U
  have h := LinearMap.congr_fun (smallChainInclusion_comp_simplicialBoundary U n) (deformToSmallChain U hU hcov (n + 1) c)
  rw [LinearMap.comp_apply] at h
  rw [LinearMap.comp_apply, h, LinearMap.comp_apply, ← LinearMap.comp_apply (smallChainInclusion U (n + 1)),
    smallChainInclusion_comp_deformToSmallChain, LinearMap.comp_apply, ← LinearMap.comp_apply (smallChainInclusion U n), smallChainInclusion_comp_deformToSmallChain,
    ← LinearMap.comp_apply, boundary_comp_subdivisionChainMap, LinearMap.comp_apply]

theorem deformToSmallChain_comp_smallChainInclusion (n : ℕ) : deformToSmallChain U hU hcov n ∘ₗ smallChainInclusion U n = LinearMap.id := by
  apply LinearMap.ext; intro c
  rw [LinearMap.comp_apply, deformToSmallChain, LinearMap.comp_apply,
    subdivisionChainMap_eq_self_of_forallMemSupport_isSmall U hU hcov (forallMemSupport_isSmall_smallChainInclusion U c), smallChainRestriction_smallChainInclusion, LinearMap.id_apply]

theorem id_sub_smallChainInclusion_comp_deformToSmallChain_zero : LinearMap.id - smallChainInclusion U 0 ∘ₗ deformToSmallChain U hU hcov 0 = boundary X 0 ∘ₗ finenessSubdivisionHomotopy U hU hcov 0 := by
  rw [smallChainInclusion_comp_deformToSmallChain, id_sub_subdivisionChainMap_zero]

theorem id_sub_smallChainInclusion_comp_deformToSmallChain_succ (n : ℕ) : LinearMap.id - smallChainInclusion U (n + 1) ∘ₗ deformToSmallChain U hU hcov (n + 1) =
    boundary X (n + 1) ∘ₗ finenessSubdivisionHomotopy U hU hcov (n + 1) + finenessSubdivisionHomotopy U hU hcov n ∘ₗ boundary X n := by
  rw [smallChainInclusion_comp_deformToSmallChain, id_sub_subdivisionChainMap_succ]

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
