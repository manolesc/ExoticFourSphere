import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorWeightBounds
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem mem_rapidEquivariantSubmodule_iff {σ : W →L[ℝ] W} {f : ℂ → W} :
    f ∈ rapidEquivariantSubmodule σ ↔ IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := Iff.rfl

theorem rapidEquivariantSubmodule_isRapidlyDecaying {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : IsRapidlyDecaying u.1 := (mem_rapidEquivariantSubmodule_iff.1 u.2).1
theorem rapidEquivariantSubmodule_apply_zero {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : u.1 0 = 0 := (mem_rapidEquivariantSubmodule_iff.1 u.2).2.1
theorem rapidEquivariantSubmodule_apply_eq_map_neg {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) (z : ℂ) : u.1 z = σ (u.1 (-z)) := (mem_rapidEquivariantSubmodule_iff.1 u.2).2.2 z
theorem rapidEquivariantSubmodule_contDiffOn {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (rapidEquivariantSubmodule_isRapidlyDecaying u 0).contDiffOn

theorem rapidEquivariantSubmodule_ext_of_eqOn {σ : W →L[ℝ] W} (u v : rapidEquivariantSubmodule σ) (h : Set.EqOn u.1 v.1 originComplement) : u = v := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz; rw [rapidEquivariantSubmodule_apply_zero, rapidEquivariantSubmodule_apply_zero]
  · exact h hz

def zeroAtOrigin (f : ℂ → W) (z : ℂ) : W := if z = 0 then 0 else f z

theorem zeroAtOrigin_apply_of_mem {f : ℂ → W} {z : ℂ} (hz : z ∈ originComplement) : zeroAtOrigin f z = f z := if_neg hz

theorem zeroAtOrigin_mem_rapidEquivariantSubmodule [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {f : ℂ → W} (hf : IsRapidlyDecaying f)
    (he : ∀ z ∈ originComplement, f z = σ (f (-z))) : zeroAtOrigin f ∈ rapidEquivariantSubmodule σ := by
  refine mem_rapidEquivariantSubmodule_iff.2 ⟨fun p => isScaledDerivBounded_of_eqOn (hf p) fun z hz => (zeroAtOrigin_apply_of_mem hz).symm, if_pos rfl, fun z => ?_⟩
  by_cases hz : z = 0
  · subst hz; simp [zeroAtOrigin]
  · have hz' : -z ≠ 0 := neg_ne_zero.2 hz
    rw [zeroAtOrigin_apply_of_mem hz, zeroAtOrigin_apply_of_mem hz']
    exact he z hz

theorem exists_rapidEquivariantSubmodule_eqOn [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (f : ℂ → W) (hf : IsRapidlyDecaying f)
    (he : ∀ z ∈ originComplement, f z = σ (f (-z))) : ∃ u : rapidEquivariantSubmodule σ, Set.EqOn u.1 f originComplement :=
  ⟨⟨zeroAtOrigin f, zeroAtOrigin_mem_rapidEquivariantSubmodule hf he⟩, fun _ hz => zeroAtOrigin_apply_of_mem hz⟩

def multiplicationOperator [Fact ScaledDerivBoundedCalculus] (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') {p : ℝ} (B : ℂ → W →L[ℝ] W') (hB : IsScaledDerivBounded p B)
    (he : ∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' where
  toFun u := ⟨zeroAtOrigin (fun z => B z (u.1 z)), zeroAtOrigin_mem_rapidEquivariantSubmodule (isRapidlyDecaying_bilinear_of_isScaledDerivBounded (ContinuousLinearMap.id ℝ _) hB (rapidEquivariantSubmodule_isRapidlyDecaying u))
    fun z hz => by
      have h1 := congrArg (fun T : W →L[ℝ] W' => T (u.1 (-z))) (he z hz)
      simp only [ContinuousLinearMap.comp_apply] at h1
      show B z (u.1 z) = σ' (B (-z) (u.1 (-z)))
      rw [rapidEquivariantSubmodule_apply_eq_map_neg u z, h1]⟩
  map_add' u v := by
    apply Subtype.ext; funext z
    simp only [zeroAtOrigin, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' c u := by
    apply Subtype.ext; funext z
    simp only [zeroAtOrigin, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

theorem exists_representsMultiplication [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (p : ℝ) (B : ℂ → W →L[ℝ] W')
    (hB : IsScaledDerivBounded p B) (he : ∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) : ∃ K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', RepresentsMultiplication K B :=
  ⟨multiplicationOperator σ σ' B hB he, fun u _ hz => zeroAtOrigin_apply_of_mem (f := fun z => B z (u.1 z)) hz⟩

theorem fderiv_apply_eq_neg_map_fderiv_neg {σ : W →L[ℝ] W} {f : ℂ → W} (hf : ∀ z, f z = σ (f (-z))) {z : ℂ}
    (hd : DifferentiableAt ℝ f (-z)) (e : ℂ) : fderiv ℝ f z e = -σ (fderiv ℝ f (-z) e) := by
  have h1 : HasFDerivAt (fun w => σ (f (-w)))
      (σ.comp ((fderiv ℝ f (-z)).comp (-(ContinuousLinearMap.id ℝ ℂ)))) z :=
    σ.hasFDerivAt.comp z (hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg)
  have h2 : (fun w => σ (f (-w))) = f := funext fun w => (hf w).symm
  rw [h2] at h1
  rw [h1.fderiv]
  simp

def coordContraction (γ : Fin 2 → W →L[ℝ] W') : (ℂ →L[ℝ] W) →L[ℝ] W' :=
  ∑ i, (γ i).comp (ContinuousLinearMap.apply ℝ W (coordDirection i))

theorem coordContraction_apply (γ : Fin 2 → W →L[ℝ] W') (D : ℂ →L[ℝ] W) : coordContraction γ D = ∑ i, γ i (D (coordDirection i)) := by
  simp [coordContraction]

theorem firstOrderOperator_eq (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) (z : ℂ) :
    firstOrderOperator γ B f z = coordContraction γ (lengthScale z • fderiv ℝ f z) + B z (f z) := by
  simp [firstOrderOperator, coordContraction_apply, map_smul]

theorem isScaledDerivBounded_firstOrderOperator [Fact ScaledDerivBoundedCalculus] {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} {p : ℝ} (hB : IsScaledDerivBounded 0 B)
    {f : ℂ → W} (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded p (firstOrderOperator γ B f) := by
  have h1 := isScaledDerivBounded_clm_apply (coordContraction γ) (isScaledDerivBounded_lengthScale_smul_fderiv hf)
  have h2 := isScaledDerivBounded_bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W')) hB hf
  rw [zero_add] at h2
  exact isScaledDerivBounded_of_eqOn (h1.add h2) fun z _ => by simp [firstOrderOperator_eq]

theorem isRapidlyDecaying_slowWeight_smul_firstOrderOperator [Fact ScaledDerivBoundedCalculus] {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B)
    {f : ℂ → W} (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => slowWeight z • firstOrderOperator γ B f z := fun r => by
  have := isScaledDerivBounded_slowWeight_rpow_smul (isScaledDerivBounded_firstOrderOperator (γ := γ) hB (hf (r - 1))) 1
  rw [show (1 : ℝ) + (r - 1) = r by ring] at this
  exact isScaledDerivBounded_of_eqOn this fun z _ => by simp

theorem firstOrderOperator_add {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} {f g : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    firstOrderOperator γ B (f + g) z = firstOrderOperator γ B f z + firstOrderOperator γ B g z := by
  rw [firstOrderOperator_eq, firstOrderOperator_eq, firstOrderOperator_eq, fderiv_add hf hg]
  simp only [smul_add, map_add, Pi.add_apply]
  abel

theorem firstOrderOperator_smul {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} {f : ℂ → W} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (c : ℝ) : firstOrderOperator γ B (c • f) z = c • firstOrderOperator γ B f z := by
  rw [firstOrderOperator_eq, firstOrderOperator_eq, fderiv_const_smul hf]
  simp only [smul_add, map_add, Pi.smul_apply, map_smul]
  rw [smul_comm (lengthScale z) c]

theorem slowWeight_smul_firstOrderOperator_equivariant {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'}
    (hγ : ∀ i, γ i ∘L σ = -σ' ∘L γ i) (he : ∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) (u : rapidEquivariantSubmodule σ) {z : ℂ}
    (hz : z ∈ originComplement) : slowWeight z • firstOrderOperator γ B u.1 z = σ' (slowWeight (-z) • firstOrderOperator γ B u.1 (-z)) := by
  have hz' : -z ∈ originComplement := neg_ne_zero.2 hz
  have hd := differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn u) hz'
  have hD : ∀ i, γ i (fderiv ℝ u.1 z (coordDirection i)) = σ' (γ i (fderiv ℝ u.1 (-z) (coordDirection i))) := fun i => by
    rw [fderiv_apply_eq_neg_map_fderiv_neg (rapidEquivariantSubmodule_apply_eq_map_neg u) hd, map_neg]
    have := congrArg (fun T : W →L[ℝ] W' => T (fderiv ℝ u.1 (-z) (coordDirection i))) (hγ i)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_neg', Pi.neg_apply] at this
    rw [this, neg_neg]
  have hBz : B z (u.1 z) = σ' (B (-z) (u.1 (-z))) := by
    have := congrArg (fun T : W →L[ℝ] W' => T (u.1 (-z))) (he z hz)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [rapidEquivariantSubmodule_apply_eq_map_neg u z, this]
  simp only [firstOrderOperator, slowWeight_neg, lengthScale_neg, hD, hBz, map_smul, map_add, map_sum]

def weightedFirstOrderLinearMap [Fact ScaledDerivBoundedCalculus] (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W')
    (hB : IsScaledDerivBounded 0 B) (hγ : ∀ i, γ i ∘L σ = -σ' ∘L γ i) (he : ∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) :
    rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' where
  toFun u := ⟨zeroAtOrigin (fun z => slowWeight z • firstOrderOperator γ B u.1 z), zeroAtOrigin_mem_rapidEquivariantSubmodule (isRapidlyDecaying_slowWeight_smul_firstOrderOperator hB (rapidEquivariantSubmodule_isRapidlyDecaying u))
    fun z hz => slowWeight_smul_firstOrderOperator_equivariant hγ he u hz⟩
  map_add' u v := by
    apply Subtype.ext; funext z
    simp only [zeroAtOrigin, Submodule.coe_add, Pi.add_apply]
    split_ifs with hz
    · simp
    · rw [firstOrderOperator_add (differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn u) hz) (differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn v) hz), smul_add]
  map_smul' c u := by
    apply Subtype.ext; funext z
    simp only [zeroAtOrigin, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs with hz
    · simp
    · rw [firstOrderOperator_smul (differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn u) hz), smul_comm]

theorem exists_representsFirstOrderOperator [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (γ : Fin 2 → W →L[ℝ] W')
    (B : ℂ → W →L[ℝ] W') (hB : IsScaledDerivBounded 0 B) (hγ : ∀ i, γ i ∘L σ = -σ' ∘L γ i)
    (he : ∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) : ∃ P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', RepresentsFirstOrderOperator P γ B :=
  ⟨weightedFirstOrderLinearMap σ σ' γ B hB hγ he, fun u _ hz => zeroAtOrigin_apply_of_mem (f := fun z => slowWeight z • firstOrderOperator γ B u.1 z) hz⟩

end WeightedFirstOrderOperator
end MonopoleEquations
