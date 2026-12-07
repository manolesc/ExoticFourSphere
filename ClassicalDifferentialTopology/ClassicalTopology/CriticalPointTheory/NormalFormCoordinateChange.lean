import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CriticalPointSecondDerivative
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.IntegralRemainderExpansion
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.LocalDiffeomorphism

open scoped Topology ContDiff
open Set Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

def symmetricPart (y : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := (1 / 2 : ℝ) • (y + y.flip)

@[simp] lemma symmetricPart_apply (y : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    symmetricPart y v w = (1 / 2 : ℝ) * (y v w + y w v) := by
  simp [symmetricPart]; ring

lemma symmetricPart_apply_comm (y : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : symmetricPart y v w = symmetricPart y w v := by
  simp only [symmetricPart_apply]; ring

lemma symmetricPart_eq_self {y : E →L[ℝ] E →L[ℝ] ℝ} (hy : ∀ v w, y v w = y w v) : symmetricPart y = y := by
  ext v w; rw [symmetricPart_apply, hy w v]; ring

@[simp] lemma symmetricPart_zero : symmetricPart (0 : E →L[ℝ] E →L[ℝ] ℝ) = 0 := by
  ext v w; simp

lemma norm_symmetricPart_le (y : E →L[ℝ] E →L[ℝ] ℝ) : ‖symmetricPart y‖ ≤ ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v => ?_
  have hv : symmetricPart y v = (1 / 2 : ℝ) • (y v + y.flip v) := by
    ext w; simp [symmetricPart]
  rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : ‖y v‖ ≤ ‖y‖ * ‖v‖ := y.le_opNorm v
  have h2 : ‖y.flip v‖ ≤ ‖y‖ * ‖v‖ := by
    have := y.flip.le_opNorm v; rwa [ContinuousLinearMap.opNorm_flip] at this
  have h3 : ‖y v + y.flip v‖ ≤ ‖y v‖ + ‖y.flip v‖ := norm_add_le (y v) (y.flip v)
  linarith

lemma isBoundedLinearMap_flip :
    IsBoundedLinearMap ℝ (fun y : E →L[ℝ] E →L[ℝ] ℝ => y.flip) where
  map_add y z := ContinuousLinearMap.flip_add y z
  map_smul c y := ContinuousLinearMap.flip_smul c y
  bound := ⟨1, one_pos, fun y => by rw [ContinuousLinearMap.opNorm_flip, one_mul]⟩

lemma contDiff_flip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {F : X → E →L[ℝ] E →L[ℝ] ℝ} (hF : ContDiff ℝ n F) : ContDiff ℝ n fun x => (F x).flip := by
  have h : ContDiff ℝ n fun y : E →L[ℝ] E →L[ℝ] ℝ => y.flip :=
    IsBoundedLinearMap.contDiff (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ)
      isBoundedLinearMap_flip
  exact h.comp hF

lemma contDiff_symmetricPart {n : WithTop ℕ∞} :
    ContDiff ℝ n (symmetricPart : (E →L[ℝ] E →L[ℝ] ℝ) → E →L[ℝ] E →L[ℝ] ℝ) :=
  (contDiff_id.add (contDiff_flip contDiff_id)).const_smul _

lemma symm_of_add_sub_symmetricPart_eq {P y b : E →L[ℝ] E →L[ℝ] ℝ} (hP : ∀ v w, P v w = P w v)
    (hb : ∀ v w, b v w = b w v) (h : P + (y - symmetricPart y) = b) : ∀ v w, y v w = y w v := by
  intro v w
  have h1 := congrArg (fun z : E →L[ℝ] E →L[ℝ] ℝ => z v w) h
  have h2 := congrArg (fun z : E →L[ℝ] E →L[ℝ] ℝ => z w v) h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, symmetricPart_apply] at h1 h2
  rw [hP w v, hb w v] at h2
  linarith

end

section

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ}

lemma finrank_continuousDual : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq]
  exact Subspace.dual_finrank_eq

def IsNondegenerate.toDualEquiv (hA : IsNondegenerate A) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv <|
    LinearEquiv.ofBijective (A : E →ₗ[ℝ] (E →L[ℝ] ℝ)) <| by
      have hinj : Function.Injective (A : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        exact hA v fun w => by
          have := congrArg (fun ℓ : E →L[ℝ] ℝ => ℓ w) hv
          simpa using this
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        finrank_continuousDual.symm).1 hinj⟩

@[simp] lemma IsNondegenerate.toDualEquiv_apply (hA : IsNondegenerate A) (v : E) :
    hA.toDualEquiv v = A v := rfl

lemma IsNondegenerate.apply_toDualEquiv_symm (hA : IsNondegenerate A) (ℓ : E →L[ℝ] ℝ) (w : E) :
    A (hA.toDualEquiv.symm ℓ) w = ℓ w := by
  rw [← hA.toDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

end

section

variable [FiniteDimensional ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : IsNondegenerate A)

def IsNondegenerate.inv : (E →L[ℝ] ℝ) →L[ℝ] E := (hA.toDualEquiv.symm : (E →L[ℝ] ℝ) →L[ℝ] E)

@[simp] lemma IsNondegenerate.inv_apply_eq_toDualEquiv_symm (ℓ : E →L[ℝ] ℝ) : hA.inv ℓ = hA.toDualEquiv.symm ℓ := rfl

def IsNondegenerate.linearCoordChange (z : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  1 + (1 / 2 : ℝ) • hA.inv.comp z

lemma IsNondegenerate.linearCoordChange_apply (z : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    hA.linearCoordChange z v = v + (1 / 2 : ℝ) • hA.toDualEquiv.symm (z v) := by
  simp [IsNondegenerate.linearCoordChange]

@[simp] lemma IsNondegenerate.linearCoordChange_zero : hA.linearCoordChange 0 = 1 := by
  simp [IsNondegenerate.linearCoordChange]

lemma IsNondegenerate.contDiff_linearCoordChange {n : WithTop ℕ∞} : ContDiff ℝ n hA.linearCoordChange :=
  contDiff_const.add ((contDiff_const.clm_comp contDiff_id).const_smul _)

def IsNondegenerate.quadraticCorrection (z : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  A.bilinearComp (hA.inv.comp z) (hA.inv.comp z)

@[simp] lemma IsNondegenerate.quadraticCorrection_apply (z : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    hA.quadraticCorrection z v w = A (hA.toDualEquiv.symm (z v)) (hA.toDualEquiv.symm (z w)) := by
  simp [IsNondegenerate.quadraticCorrection]

lemma IsNondegenerate.contDiff_quadraticCorrection {n : WithTop ℕ∞} : ContDiff ℝ n hA.quadraticCorrection := by
  have hL : ContDiff ℝ n fun z : E →L[ℝ] E →L[ℝ] ℝ => hA.inv.comp z :=
    contDiff_const.clm_comp contDiff_id
  have h1 : ContDiff ℝ n fun z : E →L[ℝ] E →L[ℝ] ℝ => (A.comp (hA.inv.comp z)).flip :=
    contDiff_flip (contDiff_const.clm_comp hL)
  exact contDiff_flip (h1.clm_comp hL)

lemma IsNondegenerate.norm_quadraticCorrection_le (z : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖hA.quadraticCorrection z‖ ≤ ‖A‖ * ‖hA.inv‖ ^ 2 * ‖z‖ ^ 2 := by
  unfold IsNondegenerate.quadraticCorrection ContinuousLinearMap.bilinearComp
  have hS : ‖hA.inv.comp z‖ ≤ ‖hA.inv‖ * ‖z‖ := ContinuousLinearMap.opNorm_comp_le _ _
  calc ‖((A.comp (hA.inv.comp z)).flip.comp (hA.inv.comp z)).flip‖
      = ‖(A.comp (hA.inv.comp z)).flip.comp (hA.inv.comp z)‖ := ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖(A.comp (hA.inv.comp z)).flip‖ * ‖hA.inv.comp z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖A.comp (hA.inv.comp z)‖ * ‖hA.inv.comp z‖ := by rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ (‖A‖ * ‖hA.inv.comp z‖) * ‖hA.inv.comp z‖ := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖A‖ * (‖hA.inv‖ * ‖z‖)) * (‖hA.inv‖ * ‖z‖) := by gcongr
    _ = ‖A‖ * ‖hA.inv‖ ^ 2 * ‖z‖ ^ 2 := by ring

def IsNondegenerate.normalFormMap (y : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  A + y + (1 / 4 : ℝ) • hA.quadraticCorrection (symmetricPart y)

lemma IsNondegenerate.normalFormMap_apply (y : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    hA.normalFormMap y v w = A v w + y v w + (1 / 4 : ℝ) *
      A (hA.toDualEquiv.symm (symmetricPart y v)) (hA.toDualEquiv.symm (symmetricPart y w)) := by
  simp [IsNondegenerate.normalFormMap]

@[simp] lemma IsNondegenerate.normalFormMap_zero : hA.normalFormMap 0 = A := by
  ext v w; simp [IsNondegenerate.normalFormMap_apply]

lemma IsNondegenerate.contDiff_normalFormMap {n : WithTop ℕ∞} : ContDiff ℝ n hA.normalFormMap :=
  (contDiff_const.add contDiff_id).add ((hA.contDiff_quadraticCorrection.comp contDiff_symmetricPart).const_smul _)

lemma IsNondegenerate.hasFDerivAt_normalFormMap_zero :
    HasFDerivAt hA.normalFormMap ((ContinuousLinearEquiv.refl ℝ (E →L[ℝ] E →L[ℝ] ℝ) :
      (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : _ →L[ℝ] _) 0 := by
  refine (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ) (f := hA.normalFormMap)).2 ?_
  have hrw : (fun h : E →L[ℝ] E →L[ℝ] ℝ => hA.normalFormMap (0 + h) - hA.normalFormMap 0 -
      ((ContinuousLinearEquiv.refl ℝ (E →L[ℝ] E →L[ℝ] ℝ) :
        (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : _ →L[ℝ] _) h)
      = fun h => (1 / 4 : ℝ) • hA.quadraticCorrection (symmetricPart h) := by
    ext h v w
    simp [IsNondegenerate.normalFormMap_apply, zero_add h]
    try ring
  rw [hrw]
  have h1 : (fun h : E →L[ℝ] E →L[ℝ] ℝ => (1 / 4 : ℝ) • hA.quadraticCorrection (symmetricPart h)) =O[𝓝 0]
      fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((1 / 4) * (‖A‖ * ‖hA.inv‖ ^ 2)) (Eventually.of_forall ?_)
    intro h
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖(1 / 4 : ℝ) • hA.quadraticCorrection (symmetricPart h)‖
        ≤ ‖(1 / 4 : ℝ)‖ * ‖hA.quadraticCorrection (symmetricPart h)‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = (1 / 4) * ‖hA.quadraticCorrection (symmetricPart h)‖ := by
          rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ (1 / 4) * (‖A‖ * ‖hA.inv‖ ^ 2 * ‖symmetricPart h‖ ^ 2) := by
          gcongr; exact hA.norm_quadraticCorrection_le _
      _ ≤ (1 / 4) * (‖A‖ * ‖hA.inv‖ ^ 2 * ‖h‖ ^ 2) := by
          gcongr; exact norm_symmetricPart_le h
      _ = (1 / 4) * (‖A‖ * ‖hA.inv‖ ^ 2) * ‖h‖ ^ 2 := by ring
  have h2 : (fun h : E →L[ℝ] E →L[ℝ] ℝ => ‖h‖ ^ 2) =o[𝓝 0] fun h => h :=
    Asymptotics.isLittleO_norm_pow_id (E' := E →L[ℝ] E →L[ℝ] ℝ) one_lt_two
  exact Asymptotics.IsBigO.trans_isLittleO (E := E →L[ℝ] E →L[ℝ] ℝ) (F' := ℝ)
    (G := E →L[ℝ] E →L[ℝ] ℝ) h1 h2

lemma IsNondegenerate.normalFormMap_eq (hAs : ∀ v w, A v w = A w v) (y : E →L[ℝ] E →L[ℝ] ℝ) :
    hA.normalFormMap y = A.bilinearComp (hA.linearCoordChange (symmetricPart y)) (hA.linearCoordChange (symmetricPart y))
      + (y - symmetricPart y) := by
  ext v w
  simp only [IsNondegenerate.normalFormMap_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.bilinearComp_apply,
    IsNondegenerate.linearCoordChange_apply, map_add, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hA.apply_toDualEquiv_symm]
  rw [hAs v (hA.toDualEquiv.symm _), hA.apply_toDualEquiv_symm, symmetricPart_apply_comm y w v]
  ring

lemma IsNondegenerate.bilinearComp_linearCoordChange_eq_of_normalFormMap_eq (hAs : ∀ v w, A v w = A w v)
    {y b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ v w, b v w = b w v) (h : hA.normalFormMap y = b) :
    symmetricPart y = y ∧ A.bilinearComp (hA.linearCoordChange y) (hA.linearCoordChange y) = b := by
  rw [hA.normalFormMap_eq hAs] at h
  have hP : ∀ v w, A.bilinearComp (hA.linearCoordChange (symmetricPart y)) (hA.linearCoordChange (symmetricPart y)) v w =
      A.bilinearComp (hA.linearCoordChange (symmetricPart y)) (hA.linearCoordChange (symmetricPart y)) w v := fun v w => by
    simp only [ContinuousLinearMap.bilinearComp_apply, hAs]
  have hy := symmetricPart_eq_self (symm_of_add_sub_symmetricPart_eq hP hb h)
  refine ⟨hy, ?_⟩
  rwa [hy, sub_self y, add_zero (M := E →L[ℝ] E →L[ℝ] ℝ)] at h

end

section

variable [FiniteDimensional ℝ E] {g : E → ℝ}

omit [FiniteDimensional ℝ E] in
lemma isNondegenerate_smul_iff {B : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0) :
    IsNondegenerate (c • B) ↔ IsNondegenerate B := by
  constructor <;> intro h v hv <;> refine h v fun w => ?_
  · simp [hv w]
  · have := hv w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left hc

theorem exists_localDiffeo_eq_quadratic (hg : ContDiff ℝ ∞ g) {x₀ : E}
    (hcrit : fderiv ℝ g x₀ = 0) (hH : IsNondegenerate (fderiv ℝ (fderiv ℝ g) x₀)) :
    ∃ Φ : OpenPartialHomeomorph E E, x₀ ∈ Φ.source ∧ Φ x₀ = 0 ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) x₀ ∧
      ∀ x ∈ Φ.source,
        g x = g x₀ + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) x₀ (Φ x) (Φ x) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hg2 : ContDiff ℝ 2 g := hg.of_le h2
  set A : E →L[ℝ] E →L[ℝ] ℝ := integralRemainderForm hg2 x₀ x₀ with hAdef
  have hA_eq : A = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) x₀ := integralRemainderForm_self hg2 x₀
  have hA : IsNondegenerate A := by
    rw [hA_eq]; exact (isNondegenerate_smul_iff (by norm_num)).2 hH
  have hAs : ∀ v w, A v w = A w v := integralRemainderForm_symm hg2 x₀ x₀
  set B : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => integralRemainderForm hg2 x₀ x with hBdef
  have hB : ContDiff ℝ ∞ B := by
    have hg' : ContDiff ℝ ((⊤ : ℕ∞) + 2) g := by
      have : ((⊤ : ℕ∞) : WithTop ℕ∞) + 2 = ∞ := by norm_cast
      rw [this]; exact hg
    exact contDiff_integralRemainderForm hg' x₀
  have hBs : ∀ x v w, B x v w = B x w v := fun x => integralRemainderForm_symm hg2 x₀ x
  have hB0 : B x₀ = A := rfl
  obtain ⟨Ψ, hΨf, h0Ψ, -, -, hΨsymm⟩ := exists_openPartialHomeomorph_contDiffOn_symm (n := ∞)
    isOpen_univ (mem_univ _) hA.contDiff_normalFormMap.contDiffOn h1 (ContinuousLinearEquiv.refl ℝ _)
    hA.hasFDerivAt_normalFormMap_zero
  have hΨ0 : Ψ 0 = A := by rw [hΨf, hA.normalFormMap_zero]
  have hAt : A ∈ Ψ.target := hΨ0 ▸ Ψ.map_source h0Ψ
  set V : Set E := B ⁻¹' Ψ.target with hVdef
  have hVo : IsOpen V := Ψ.open_target.preimage hB.continuous
  have hx₀V : x₀ ∈ V := by show B x₀ ∈ Ψ.target; rw [hB0]; exact hAt
  set θ : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => Ψ.symm (B x) with hθdef
  set C : E → E →L[ℝ] E := fun x => hA.linearCoordChange (symmetricPart (θ x)) with hCdef
  set φ : E → E := fun x => C x (x - x₀) with hφdef
  have hθ : ContDiffOn ℝ ∞ θ V := hΨsymm.comp hB.contDiffOn fun x hx => hx
  have hC : ContDiffOn ℝ ∞ C V := (hA.contDiff_linearCoordChange.comp contDiff_symmetricPart).comp_contDiffOn hθ
  have hφ : ContDiffOn ℝ ∞ φ V := hC.clm_apply (contDiffOn_id.sub contDiffOn_const)
  have hident : ∀ x ∈ V, A (φ x) (φ x) = g x - g x₀ := by
    intro x hx
    have hpsi : hA.normalFormMap (θ x) = B x := by
      have := Ψ.right_inv hx
      rwa [hΨf] at this
    obtain ⟨hsy, hcomp⟩ := hA.bilinearComp_linearCoordChange_eq_of_normalFormMap_eq hAs (hBs x) hpsi
    have hC' : C x = hA.linearCoordChange (θ x) := by simp only [hCdef, hsy]
    have happ := congrArg (fun b : E →L[ℝ] E →L[ℝ] ℝ => b (x - x₀) (x - x₀)) hcomp
    simp only [ContinuousLinearMap.bilinearComp_apply] at happ
    rw [hφdef]; dsimp only; rw [hC', happ, eq_add_fderiv_add_integralRemainderForm hg2 x₀ x, hcrit]
    simp [hBdef]
  have hθ0 : θ x₀ = 0 := by
    show Ψ.symm (B x₀) = 0
    rw [hB0, ← hΨ0]; exact Ψ.left_inv h0Ψ
  have hC0 : C x₀ = 1 := by simp only [hCdef, hθ0, symmetricPart_zero, hA.linearCoordChange_zero]
  have hφ' : HasFDerivAt φ (ContinuousLinearMap.id ℝ E) x₀ := by
    have hCd : DifferentiableAt ℝ C x₀ :=
      (hC.contDiffAt (hVo.mem_nhds hx₀V)).differentiableAt (by simp)
    have := hCd.hasFDerivAt.clm_apply ((hasFDerivAt_id x₀).sub_const x₀)
    simp only [hC0, id_eq, sub_self, map_zero, add_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at this
    exact this
  obtain ⟨Φ, hΦf, hx₀Φ, hΦV, hΦsm, hΦsymm⟩ := exists_openPartialHomeomorph_contDiffOn_symm
    (n := ∞) hVo hx₀V hφ h1 (ContinuousLinearEquiv.refl ℝ E) (by simpa using hφ')
  refine ⟨Φ, hx₀Φ, ?_, hΦsm, hΦsymm, ?_, ?_⟩
  · rw [hΦf]; simp [hφdef]
  · rw [hΦf]; exact hφ'
  · intro x hx
    have := hident x (hΦV hx)
    rw [hΦf, hA_eq] at *
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    linarith

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
