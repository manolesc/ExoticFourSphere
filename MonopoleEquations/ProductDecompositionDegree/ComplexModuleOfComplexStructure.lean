import Mathlib
noncomputable section
namespace MonopoleEquations.ComplexStructureModule
open Module

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev complexModuleOfComplexStructure (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) : Module ℂ V where
  smul z v := z.re • v + z.im • J v
  one_smul v := by show (1 : ℂ).re • v + (1 : ℂ).im • J v = v; simp
  mul_smul z w v := by
    show (z * w).re • v + (z * w).im • J v =
      z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ, smul_add, smul_neg, sub_smul,
      add_smul, mul_smul]
    abel
  smul_zero z := by show z.re • (0 : V) + z.im • J 0 = 0; simp
  smul_add z v w := by
    show z.re • (v + w) + z.im • J (v + w) = (z.re • v + z.im • J v) + (z.re • w + z.im • J w)
    simp only [map_add, smul_add]; abel
  add_smul z w v := by
    show (z + w).re • v + (z + w).im • J v = (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
    simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul v := by show (0 : ℂ).re • v + (0 : ℂ).im • J v = 0; simp

theorem complexModuleOfComplexStructure_smul (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) (z : ℂ) (v : V) :
    (letI := complexModuleOfComplexStructure J hJ; z • v) = z.re • v + z.im • J v := rfl

theorem complexModuleOfComplexStructure_isScalarTower (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) :
    letI := complexModuleOfComplexStructure J hJ; IsScalarTower ℝ ℂ V := by
  letI := complexModuleOfComplexStructure J hJ
  refine ⟨fun r z v => ?_⟩
  show (r • z).re • v + (r • z).im • J v = r • (z.re • v + z.im • J v)
  simp [smul_add, mul_smul]

theorem complexModuleOfComplexStructure_I_smul (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) (v : V) :
    (letI := complexModuleOfComplexStructure J hJ; (Complex.I : ℂ) • v) = J v := by
  rw [complexModuleOfComplexStructure_smul]; simp

end

theorem exists_surjective_complexLinear_ker_complexLine {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (J : V →ₗ[ℝ] V) (hJ : ∀ v, J (J v) = -v) (J' : W →ₗ[ℝ] W) (hJ' : ∀ w, J' (J' w) = -w)
    (hd : finrank ℝ V = finrank ℝ W + 2) :
    ∃ (k : V →ₗ[ℝ] W) (φ : V), (∀ v, k (J v) = J' (k v)) ∧ Function.Surjective k ∧ φ ≠ 0 ∧
      ∀ v, k v = 0 ↔ ∃ a b : ℝ, v = a • φ + b • J φ := by
  letI iV := complexModuleOfComplexStructure J hJ
  letI iW := complexModuleOfComplexStructure J' hJ'
  haveI tV := complexModuleOfComplexStructure_isScalarTower J hJ
  haveI tW := complexModuleOfComplexStructure_isScalarTower J' hJ'
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  haveI : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  have hV : finrank ℝ V = 2 * finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  have hW : finrank ℝ W = 2 * finrank ℂ W := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex]
  have hc : finrank ℂ V = finrank ℂ W + 1 := by omega
  obtain ⟨φ, hφ⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).1 (by omega)
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl (ℂ ∙ φ)
  have hMr : finrank ℂ M = finrank ℂ W := by
    have := Submodule.finrank_add_eq_of_isCompl hM
    rw [finrank_span_singleton hφ] at this; omega
  let e : M ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq M W hMr
  let kc : V →ₗ[ℂ] W := (e : M →ₗ[ℂ] W) ∘ₗ M.projectionOnto (ℂ ∙ φ) hM.symm
  refine ⟨kc.restrictScalars ℝ, φ, ?_, ?_, hφ, ?_⟩
  · intro v
    show kc (J v) = J' (kc v)
    rw [← complexModuleOfComplexStructure_I_smul J hJ v, ← complexModuleOfComplexStructure_I_smul J' hJ' (kc v), map_smul]
  · intro w
    refine ⟨(e.symm w : V), ?_⟩
    show e (M.projectionOnto (ℂ ∙ φ) hM.symm (e.symm w : V)) = w
    rw [Submodule.projectionOnto_apply_left]; simp
  · intro v
    show kc v = 0 ↔ _
    have h1 : kc v = 0 ↔ v ∈ ℂ ∙ φ := by
      rw [← Submodule.ker_projectionOnto hM.symm, LinearMap.mem_ker]
      show e _ = 0 ↔ _
      simp
    rw [h1, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.re, z.im, complexModuleOfComplexStructure_smul J hJ z φ⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨⟨a, b⟩, complexModuleOfComplexStructure_smul J hJ _ φ⟩

theorem exists_section_mkQ_commute_complexStructure {F : Type} [AddCommGroup F] [Module ℝ F] (J' : F →ₗ[ℝ] F) (hJ' : ∀ w, J' (J' w) = -w)
    (R : Submodule ℝ F) (hR : R ≤ R.comap J') :
    ∃ s : (F ⧸ R) →ₗ[ℝ] F, (∀ y, R.mkQ (s y) = y) ∧ ∀ y, s (R.mapQ R J' hR y) = J' (s y) := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective R.mkQ (Submodule.range_mkQ R)
  have hσ' : ∀ y, R.mkQ (σ y) = y := fun y => LinearMap.congr_fun hσ y
  set JQ := R.mapQ R J' hR
  have hJQ : ∀ y, JQ (JQ y) = -y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ z => simp [JQ, Submodule.mapQ_apply, hJ']
  have hmk : ∀ z, R.mkQ (J' z) = JQ (R.mkQ z) := fun z => by simp [JQ, Submodule.mapQ_apply]
  refine ⟨(1 / 2 : ℝ) • (σ - J' ∘ₗ σ ∘ₗ JQ), ?_, ?_⟩
  · intro y
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
      hmk, hσ', hJQ]
    rw [sub_neg_eq_add, ← two_smul ℝ y, smul_smul]; norm_num
  · intro y
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
      hJQ, hJ', map_neg]
    congr 1; abel

end MonopoleEquations.ComplexStructureModule
