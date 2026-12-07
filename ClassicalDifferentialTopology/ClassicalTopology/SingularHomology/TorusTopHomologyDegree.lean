import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusIntegralHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.LinearTorusMap
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CircleFirstHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TransvectionDiagonalReduction

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace TorusTopHomologyDegree

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap)
open ClassicalDifferentialTopology.ClassicalTopology.TorusMonodromy (linearTorusMap_mul linearTorusMap_one)
open TorusIntegralHomology (IsBlockDiagonalWithOneLast upperLeftBlock torusTopDegreeIso torusTopDegreeIso_naturality
  map_linearTorusMap_transvection_eq_id finrank_integralHomology_self free_integralHomology finite_integralHomology)
open LinearTorusMap (permHomeomorph linearTorusMap_submatrix_perm transvection_submatrix_perm diagonal_submatrix_perm)

section

theorem zsmul_linearMap_apply {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (s : ℤ) (f : M →ₗ[ℤ] N) (x : M) : (s • f) x = s • f x := rfl

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [AddCommGroup N] [Module ℤ N] [Module.Free ℤ N] [Module.Finite ℤ N]

theorem exists_generator_of_finrank_eq_one (h : Module.finrank ℤ M = 1) :
    ∃ x₀ : M, (∀ x : M, ∃ c : ℤ, x = c • x₀) ∧ ∀ c c' : ℤ, c • x₀ = c' • x₀ → c = c' := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h]
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  refine ⟨b i₀, fun x => ⟨b.repr x i₀, ?_⟩, fun c c' hc => ?_⟩
  · have hx := b.sum_repr x
    rw [Fintype.sum_eq_single i₀ (fun j hj => absurd (hi₀ j) hj)] at hx
    have h1 := Int.cast_smul_eq_zsmul (R := ℤ) (b.repr x i₀) (b i₀)
    simp only [Int.cast_id] at h1
    rw [← h1]
    exact hx.symm
  · have h' := congrArg (fun y => b.repr y i₀) hc
    simpa using h'

theorem existsUnique_eq_smul_id (h : Module.finrank ℤ M = 1) (φ : M →ₗ[ℤ] M) :
    ∃! s : ℤ, φ = s • LinearMap.id := by
  obtain ⟨x₀, hgen, hinj⟩ := exists_generator_of_finrank_eq_one h
  obtain ⟨s, hs⟩ := hgen (φ x₀)
  refine ⟨s, ?_, fun s' hs' => ?_⟩
  · ext x
    obtain ⟨c, rfl⟩ := hgen x
    rw [map_zsmul, hs, zsmul_linearMap_apply, LinearMap.id_apply, zsmul_comm]
  · have h1 : φ x₀ = s' • x₀ := by rw [hs', zsmul_linearMap_apply, LinearMap.id_apply]
    exact hinj _ _ (h1.symm.trans hs)

def scalarOfEndRankOne (h : Module.finrank ℤ M = 1) (φ : M →ₗ[ℤ] M) : ℤ :=
  (existsUnique_eq_smul_id h φ).exists.choose

theorem eq_scalarOfEndRankOne_smul_id (h : Module.finrank ℤ M = 1) (φ : M →ₗ[ℤ] M) :
    φ = scalarOfEndRankOne h φ • LinearMap.id :=
  (existsUnique_eq_smul_id h φ).exists.choose_spec

theorem apply_eq_scalarOfEndRankOne_smul (h : Module.finrank ℤ M = 1) (φ : M →ₗ[ℤ] M) (x : M) :
    φ x = scalarOfEndRankOne h φ • x := by
  have h' := LinearMap.congr_fun (eq_scalarOfEndRankOne_smul_id h φ) x
  rwa [zsmul_linearMap_apply, LinearMap.id_apply] at h'

theorem scalarOfEndRankOne_eq_of_eq_smul_id (h : Module.finrank ℤ M = 1) {φ : M →ₗ[ℤ] M} {s : ℤ}
    (hs : φ = s • LinearMap.id) : scalarOfEndRankOne h φ = s :=
  (existsUnique_eq_smul_id h φ).unique (eq_scalarOfEndRankOne_smul_id h φ) hs

theorem scalarOfEndRankOne_eq_of_semiconj (hM : Module.finrank ℤ M = 1) (hN : Module.finrank ℤ N = 1)
    (e : M ≃ₗ[ℤ] N) {φ : M →ₗ[ℤ] M} {ψ : N →ₗ[ℤ] N}
    (heq : e.toLinearMap ∘ₗ φ = ψ ∘ₗ e.toLinearMap) : scalarOfEndRankOne hM φ = scalarOfEndRankOne hN ψ := by
  refine (scalarOfEndRankOne_eq_of_eq_smul_id hN ?_).symm
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have h' := LinearMap.congr_fun heq x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h'
  rw [zsmul_linearMap_apply, LinearMap.id_apply, ← h', apply_eq_scalarOfEndRankOne_smul hM φ, map_zsmul]

end

section

variable (n : ℕ)

attribute [local instance] TorusIntegralHomology.free_integralHomology TorusIntegralHomology.finite_integralHomology

def topHomologyDegree (f : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) : ℤ :=
  scalarOfEndRankOne (finrank_integralHomology_self n) ((integralSingularHomology n).map (TopCat.ofHom f)).hom

theorem map_eq_topHomologyDegree_smul (f : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) :
    (integralSingularHomology n).map (TopCat.ofHom f) = topHomologyDegree n f • 𝟙 (integralHomology (Fin n → AddCircle (1 : ℝ)) n) := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_zsmul, ModuleCat.hom_id]
  exact eq_scalarOfEndRankOne_smul_id _ _

theorem map_apply_eq_topHomologyDegree_smul (f : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ))))
    (ξ : integralHomology (Fin n → AddCircle (1 : ℝ)) n) :
    ((integralSingularHomology n).map (TopCat.ofHom f)).hom ξ = topHomologyDegree n f • ξ :=
  apply_eq_scalarOfEndRankOne_smul _ _ ξ

theorem topHomologyDegree_eq_of_map_eq_smul {f : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))} {s : ℤ}
    (hs : (integralSingularHomology n).map (TopCat.ofHom f) = s • 𝟙 (integralHomology (Fin n → AddCircle (1 : ℝ)) n)) : topHomologyDegree n f = s :=
  scalarOfEndRankOne_eq_of_eq_smul_id _ (by
    have h' := congrArg ModuleCat.Hom.hom hs
    rwa [ModuleCat.hom_zsmul, ModuleCat.hom_id] at h')

theorem topHomologyDegree_id : topHomologyDegree n (ContinuousMap.id _) = 1 :=
  topHomologyDegree_eq_of_map_eq_smul n (by
    rw [one_smul]
    exact (integralSingularHomology n).map_id (TopCat.of (Fin n → AddCircle (1 : ℝ))))

theorem topHomologyDegree_comp (f g : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) :
    topHomologyDegree n (g.comp f) = topHomologyDegree n g * topHomologyDegree n f := by
  apply topHomologyDegree_eq_of_map_eq_smul
  rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl, Functor.map_comp,
    map_eq_topHomologyDegree_smul, map_eq_topHomologyDegree_smul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul, mul_comm]

theorem topHomologyDegree_conj (h : (Fin n → AddCircle (1 : ℝ)) ≃ₜ (Fin n → AddCircle (1 : ℝ)))
    (f : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) :
    topHomologyDegree n ((h : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))).comp
      (f.comp (h.symm : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))))) =
      topHomologyDegree n f := by
  rw [topHomologyDegree_comp, topHomologyDegree_comp]
  have hc : (h : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))).comp
      (h.symm : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => h.apply_symm_apply x
  have h1 : topHomologyDegree n (h : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) *
      topHomologyDegree n (h.symm : C((Fin n → AddCircle (1 : ℝ)), (Fin n → AddCircle (1 : ℝ)))) = 1 := by
    rw [← topHomologyDegree_comp, hc, topHomologyDegree_id]
  rw [← mul_assoc, mul_comm (topHomologyDegree n _) (topHomologyDegree n f), mul_assoc, h1, mul_one]

theorem topHomologyDegree_linearTorusMap_mul (A B : Matrix (Fin n) (Fin n) ℤ) :
    topHomologyDegree n (linearTorusMap (Fin n) (A * B)) = topHomologyDegree n (linearTorusMap (Fin n) A) * topHomologyDegree n (linearTorusMap (Fin n) B) := by
  have hAB : linearTorusMap (Fin n) (A * B) = (linearTorusMap (Fin n) A).comp (linearTorusMap (Fin n) B) := by
    ext y i; rw [linearTorusMap_mul]; rfl
  rw [hAB, topHomologyDegree_comp]

theorem topHomologyDegree_linearTorusMap_submatrix_perm (M : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) :
    topHomologyDegree n (linearTorusMap (Fin n) (M.submatrix σ σ)) = topHomologyDegree n (linearTorusMap (Fin n) M) := by
  rw [linearTorusMap_submatrix_perm]
  exact topHomologyDegree_conj n (permHomeomorph σ) _

theorem topHomologyDegree_linearTorusMap_of_isBlockDiagonalWithOneLast (m : ℕ) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hA : IsBlockDiagonalWithOneLast m A) :
    topHomologyDegree (m + 1) (linearTorusMap (Fin (m + 1)) A) = topHomologyDegree m (linearTorusMap (Fin m) (upperLeftBlock m A)) := by
  refine scalarOfEndRankOne_eq_of_semiconj _ _ (torusTopDegreeIso m).toLinearEquiv ?_
  have h := congrArg ModuleCat.Hom.hom (torusTopDegreeIso_naturality m hA)
  simp only [ModuleCat.hom_comp] at h
  exact h

def blockDiagonalLastOne (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => Fin.lastCases (Fin.lastCases (1 : ℤ) (fun _ => 0) j)
    (fun i' => Fin.lastCases (0 : ℤ) (fun j' => A' i' j') j) i

@[simp] lemma blockDiagonalLastOne_castSucc_castSucc (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    blockDiagonalLastOne m A' i.castSucc j.castSucc = A' i j := by
  simp [blockDiagonalLastOne]

@[simp] lemma blockDiagonalLastOne_castSucc_last (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    blockDiagonalLastOne m A' i.castSucc (Fin.last m) = 0 := by
  simp [blockDiagonalLastOne]

@[simp] lemma blockDiagonalLastOne_last_castSucc (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    blockDiagonalLastOne m A' (Fin.last m) j.castSucc = 0 := by
  simp [blockDiagonalLastOne]

@[simp] lemma blockDiagonalLastOne_last_last (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) :
    blockDiagonalLastOne m A' (Fin.last m) (Fin.last m) = 1 := by
  simp [blockDiagonalLastOne]

@[simp] theorem upperLeftBlock_blockDiagonalLastOne (m : ℕ) (A' : Matrix (Fin m) (Fin m) ℤ) :
    upperLeftBlock m (blockDiagonalLastOne m A') = A' := by
  ext i j
  exact blockDiagonalLastOne_castSucc_castSucc m A' i j

theorem topHomologyDegree_linearTorusMap_fin_zero (C : Matrix (Fin 0) (Fin 0) ℤ) : topHomologyDegree 0 (linearTorusMap (Fin 0) C) = 1 := by
  have h0 : linearTorusMap (Fin 0) C = ContinuousMap.id _ := by
    ext y i; exact Fin.elim0 i
  rw [h0, topHomologyDegree_id]

theorem topHomologyDegree_linearTorusMap_fin_one (A : Matrix (Fin 1) (Fin 1) ℤ) : topHomologyDegree 1 (linearTorusMap (Fin 1) A) = A 0 0 :=
  topHomologyDegree_eq_of_map_eq_smul 1 (CircleFirstHomology.OneTorusIntegralHomology.integralSingularHomology_map_linearTorusMap_fin_one A)

theorem topHomologyDegree_linearTorusMap_transvection (i j : Fin n) (hij : i ≠ j) (c : ℤ) :
    topHomologyDegree n (linearTorusMap (Fin n) (transvection i j c)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp i.pos)
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
  have hσj : σ j = Fin.last m := Equiv.swap_apply_left _ _
  have hne : σ i ≠ Fin.last m := by
    intro h
    rw [← hσj] at h
    exact hij (σ.injective h)
  have hT : transvection i j c =
      (transvection ((σ i).castPred hne).castSucc (Fin.last m) c).submatrix σ σ := by
    rw [transvection_submatrix_perm, Fin.castSucc_castPred, Equiv.symm_apply_apply,
      σ.symm_apply_eq.mpr hσj.symm]
  rw [hT, topHomologyDegree_linearTorusMap_submatrix_perm]
  exact topHomologyDegree_eq_of_map_eq_smul _ (by
    rw [one_smul]; exact map_linearTorusMap_transvection_eq_id m _ c)

lemma isBlockDiagonalWithOneLast_diagonal (m : ℕ) (E : Fin (m + 1) → ℤ) (hE : E (Fin.last m) = 1) :
    IsBlockDiagonalWithOneLast m (diagonal E) where
  apply_castSucc_last_eq_zero i := diagonal_apply_ne _ (Fin.castSucc_lt_last i).ne
  apply_last_castSucc_eq_zero j := diagonal_apply_ne _ (Fin.castSucc_lt_last j).ne'
  apply_last_last_eq_one := by rw [diagonal_apply_eq, hE]

lemma upperLeftBlock_diagonal (m : ℕ) (E : Fin (m + 1) → ℤ) :
    upperLeftBlock m (diagonal E) = diagonal (E ∘ Fin.castSucc) :=
  submatrix_diagonal _ _ (Fin.castSucc_injective m)

theorem topHomologyDegree_linearTorusMap_diagonal : ∀ (n : ℕ) (D : Fin n → ℤ),
    topHomologyDegree n (linearTorusMap (Fin n) (diagonal D)) = ∏ i, D i
  | 0, D => by rw [topHomologyDegree_linearTorusMap_fin_zero]; simp
  | 1, D => by rw [topHomologyDegree_linearTorusMap_fin_one, diagonal_apply_eq, Fin.prod_univ_one]
  | m + 2, D => by
    classical
    set D₁ : Fin (m + 2) → ℤ := Function.update D (Fin.last (m + 1)) 1
    set D₂ : Fin (m + 2) → ℤ := Function.update (fun _ => (1 : ℤ)) (Fin.last (m + 1)) (D (Fin.last (m + 1)))
    have hsplit : diagonal D = diagonal D₁ * diagonal D₂ := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = Fin.last (m + 1)
      · subst hi; simp [D₁, D₂]
      · simp [D₁, D₂, hi]
    rw [hsplit, topHomologyDegree_linearTorusMap_mul]
    have h1 : topHomologyDegree (m + 2) (linearTorusMap (Fin (m + 2)) (diagonal D₁)) = ∏ i : Fin (m + 1), D i.castSucc := by
      rw [topHomologyDegree_linearTorusMap_of_isBlockDiagonalWithOneLast (m + 1) (isBlockDiagonalWithOneLast_diagonal _ D₁ (by simp [D₁])),
        upperLeftBlock_diagonal, topHomologyDegree_linearTorusMap_diagonal (m + 1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [D₁]
    have h2 : topHomologyDegree (m + 2) (linearTorusMap (Fin (m + 2)) (diagonal D₂)) = D (Fin.last (m + 1)) := by
      set σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.last (m + 1))
      have hlast : (D₂ ∘ σ) (Fin.last (m + 1)) = 1 := by
        simp [D₂, σ, Equiv.swap_apply_right]
      rw [← topHomologyDegree_linearTorusMap_submatrix_perm (m + 2) (diagonal D₂) σ, diagonal_submatrix_perm,
        topHomologyDegree_linearTorusMap_of_isBlockDiagonalWithOneLast (m + 1) (isBlockDiagonalWithOneLast_diagonal _ _ hlast),
        upperLeftBlock_diagonal, topHomologyDegree_linearTorusMap_diagonal (m + 1)]
      have hprod : ∏ j, D₂ (σ j) = (∏ i : Fin (m + 1), D₂ (σ i.castSucc)) * D₂ (σ (Fin.last (m + 1))) :=
        Fin.prod_univ_castSucc (fun j => D₂ (σ j))
      have hσlast : D₂ (σ (Fin.last (m + 1))) = 1 := hlast
      rw [Equiv.prod_comp σ D₂, hσlast, mul_one, Finset.prod_update_of_mem (Finset.mem_univ _)] at hprod
      simp only [Finset.prod_const_one, mul_one] at hprod
      change ∏ i : Fin (m + 1), D₂ (σ i.castSucc) = _
      exact hprod.symm
    rw [h1, h2]
    exact (Fin.prod_univ_castSucc D).symm

theorem topHomologyDegree_linearTorusMap_eq_det (C : Matrix (Fin n) (Fin n) ℤ) :
    topHomologyDegree n (linearTorusMap (Fin n) C) = C.det := by
  refine TransvectionDiagonalReduction.Int.diagonal_transvection_induction
    (fun C => topHomologyDegree n (linearTorusMap (Fin n) C) = C.det) C ?_ ?_ ?_
  · intro D
    rw [topHomologyDegree_linearTorusMap_diagonal, det_diagonal]
  · intro t
    rw [show t.toMatrix = transvection t.i t.j t.c from rfl,
      topHomologyDegree_linearTorusMap_transvection n t.i t.j t.hij, det_transvection_of_ne _ _ t.hij]
  · intro A B hA hB
    rw [topHomologyDegree_linearTorusMap_mul, hA, hB, det_mul]

theorem map_linearTorusMap_topHomology_eq_det_smul (C : Matrix (Fin n) (Fin n) ℤ) (ξ : integralHomology (Fin n → AddCircle (1 : ℝ)) n) :
    ((integralSingularHomology n).map (TopCat.ofHom (linearTorusMap (Fin n) C))).hom ξ = C.det • ξ := by
  rw [map_apply_eq_topHomologyDegree_smul, topHomologyDegree_linearTorusMap_eq_det]

end

end TorusTopHomologyDegree

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
