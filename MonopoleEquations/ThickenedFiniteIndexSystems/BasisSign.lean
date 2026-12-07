import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisExistence
import MonopoleEquations.ThickenedFiniteIndexSystems.KernelComplementBasisFiniteRankLimit
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace KernelComplementBasis
open ContinuousLinearMap

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

open Classical in
def basisSign {r : ℕ} (M : X →L[ℝ] (Y × L') × RealCoordinateSpace r) (T : X →L[ℝ] Y × L') (d : L →L[ℝ] X)
    (v : RealCoordinateSpace r →L[ℝ] X) : ℤ :=
  if ∀ P : X →L[ℝ] RealCoordinateSpace r, P ∘L v = 1 → P ∘L d = 0 → relativeSign M (T.prod P) = 1 then 1 else -1

variable {D : X →L[ℝ] Y} {δ : X →L[ℝ] L'} {d : L →L[ℝ] X} {r : ℕ} {M : X →L[ℝ] (Y × L') × RealCoordinateSpace r}
  [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom]

lemma isInvertible_prod_of_isAdmissibleProjection (hlap : (δ ∘L d).IsInvertible) (hM : M.IsInvertible)
    (hc : IsFiniteRankLimit ((D.prod δ).prod 0 - M)) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) {P : X →L[ℝ] RealCoordinateSpace r}
    (hP : IsAdmissibleProjection d v P) : ((D.prod δ).prod P).IsInvertible :=
  isInvertible_prod_of_injective hM hc P (injective_prod_prod hlap hv hP)

lemma relativeSign_prod_eq_of_isAdmissibleProjection (hlap : (δ ∘L d).IsInvertible) (hM : M.IsInvertible)
    (hc : IsFiniteRankLimit ((D.prod δ).prod 0 - M)) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) {P0 P1 : X →L[ℝ] RealCoordinateSpace r}
    (hP0 : IsAdmissibleProjection d v P0) (hP1 : IsAdmissibleProjection d v P1) :
    relativeSign M ((D.prod δ).prod P0) = relativeSign M ((D.prod δ).prod P1) := by
  set T := D.prod δ with hT
  let Ps : ℝ → X →L[ℝ] RealCoordinateSpace r := fun s => (1 - s) • P0 + s • P1
  have hVs : ∀ s, IsAdmissibleProjection d v (Ps s) := fun s => by
    constructor
    · ext1 a
      simp only [Ps, comp_apply, one_apply, add_apply, smul_apply, hP0.apply_basis_eq, hP1.apply_basis_eq, ← add_smul]
      simp
    · ext1 ξ
      simp [Ps, hP0.apply_orbit_eq_zero, hP1.apply_orbit_eq_zero]
  let K : X →L[ℝ] (Y × L') × RealCoordinateSpace r := (0 : X →L[ℝ] Y × L').prod (P1 - P0)
  have hpath : ∀ s, T.prod (Ps s) = T.prod P0 + s • K := fun s => by
    ext x <;> simp [Ps, K] <;> ring
  let f : ℝ → ℤ := fun s => relativeSign M (T.prod (Ps s))
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s0
    have hinv := isInvertible_prod_of_isAdmissibleProjection hlap hM hc hv (hVs s0)
    have hev := ((Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)).2.2 M (T.prod (Ps s0)) hM hinv
      (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc _) |>.1
    have hg : Continuous fun s : ℝ => (M, T.prod (Ps s)) := by
      have : (fun s : ℝ => (M, T.prod (Ps s))) = fun s => (M, T.prod P0 + s • K) := by
        funext s; rw [hpath]
      rw [this]
      exact continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    have h2 := (hg.tendsto s0).eventually hev
    rw [ContinuousAt, nhds_discrete ℤ, Filter.tendsto_pure]
    filter_upwards [h2] with s hs
    exact hs (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc _)
  have := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).constant hf.continuousOn
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa [f, Ps] using this

lemma basisSign_eq_relativeSign_prod (hlap : (δ ∘L d).IsInvertible) (hM : M.IsInvertible)
    (hc : IsFiniteRankLimit ((D.prod δ).prod 0 - M)) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v) {P : X →L[ℝ] RealCoordinateSpace r}
    (hP : IsAdmissibleProjection d v P) : basisSign M (D.prod δ) d v = relativeSign M ((D.prod δ).prod P) := by
  unfold basisSign
  rcases relativeSign_eq_one_or_neg_one M ((D.prod δ).prod P) with h | h
  · rw [if_pos, h]
    intro P' h1 h2
    rw [← relativeSign_prod_eq_of_isAdmissibleProjection hlap hM hc hv hP ⟨h1, h2⟩, h]
  · rw [if_neg, h]
    intro hall
    have := hall P hP.1 hP.2
    rw [h] at this
    norm_num at this

lemma basisSign_comp_add_comp (hDd : D ∘L d = 0) (hlap : (δ ∘L d).IsInvertible) (hM : M.IsInvertible)
    (hc : IsFiniteRankLimit ((D.prod δ).prod 0 - M)) {v : RealCoordinateSpace r →L[ℝ] X} (hv : IsKernelComplementBasis D d v)
    (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hA : A.det ≠ 0) (η : RealCoordinateSpace r →L[ℝ] L) :
    IsKernelComplementBasis D d (v ∘L A + d ∘L η) ∧
    basisSign M (D.prod δ) d (v ∘L A + d ∘L η) = basisSign M (D.prod δ) d v * (if 0 < A.det then 1 else -1) := by
  obtain ⟨B, hAB, hBA⟩ := exists_inverse_of_det_ne_zero A hA
  obtain ⟨P, hP⟩ := exists_isAdmissibleProjection hlap hv
  have hv' := isKernelComplementBasis_comp_add_comp hDd hv A B hAB hBA η
  have hP' := isAdmissibleProjection_comp_add_comp hP A B hBA η
  refine ⟨hv', ?_⟩
  rw [basisSign_eq_relativeSign_prod hlap hM hc hv' hP', basisSign_eq_relativeSign_prod hlap hM hc hv hP]
  set T := D.prod δ
  set U := T.prod P
  let Cm : (Y × L') × RealCoordinateSpace r →L[ℝ] (Y × L') × RealCoordinateSpace r := (1 : Y × L' →L[ℝ] Y × L').prodMap B
  have eCU : T.prod (B ∘L P) = Cm ∘L U := by ext x <;> simp [Cm, U]
  have hU : U.IsInvertible := isInvertible_prod_of_isAdmissibleProjection hlap hM hc hv hP
  have hCinv : Cm.IsInvertible := isInvertible_of_two_sided_inverse Cm ((1 : Y × L' →L[ℝ] Y × L').prodMap A)
    (fun ⟨y, w⟩ => by simp [Cm, hBA]) (fun ⟨y, w⟩ => by simp [Cm, hAB])
  have hCU : (Cm ∘L U).IsInvertible := hCinv.comp hU
  have h1 := ((Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace r)).2.1 M U (Cm ∘L U) hM hU hCU
    (isFiniteRankLimit_prod_sub_of_prod_zero_sub hc P) (by rw [← eCU]; exact isFiniteRankLimit_prod_sub_of_prod_zero_sub hc _) |>.1
  rw [eCU, h1]
  congr 1
  have hG : Cm ∈ invertibleCompactPerturbations ((Y × L') × RealCoordinateSpace r) := by
    refine ⟨hCinv, ?_⟩
    have e : Cm - 1 = (ContinuousLinearMap.inr ℝ (Y × L') (RealCoordinateSpace r)) ∘L
        ((B - 1) ∘L ContinuousLinearMap.snd ℝ (Y × L') (RealCoordinateSpace r)) := by
      ext x <;> simp [Cm]
    rw [e]
    exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_of_finiteDimensional_codomain _)
  obtain ⟨Ue, hUe⟩ := hU
  have e2 : U.inverse ∘L (Cm ∘L U) = conjugate Ue.symm Ue.symm Cm := by
    rw [← hUe, inverse_equiv]
    ext x; simp [conjugate]
  have hSA := ((Fact.out : SignIsLocallyConstantHom) ((Y × L') × RealCoordinateSpace r)).2.2.2.1 X Ue.symm Cm hG
  unfold relativeSign
  rw [e2, hSA.2, compactPerturbationSign_one_prodMap B (isInvertible_of_two_sided_inverse B A hBA hAB)]
  simp only [det_pos_iff_det_pos_of_apply_apply A B hAB]

lemma relativeSign_conjugate_eq {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (M U : Z →L[ℝ] W) (e : Z ≃L[ℝ] Z)
    (b : W ≃L[ℝ] W) (hM : M.IsInvertible) (hU : U.IsInvertible) (hUM : IsFiniteRankLimit (U - M))
    (hcU : IsFiniteRankLimit (conjugate e b U - M)) (hg : relativeSign M (conjugate e b M) = 1) :
    relativeSign M (conjugate e b U) = relativeSign M U := by
  have RA := (Fact.out : RelativeSignCalculus) Z W
  have hcM : IsFiniteRankLimit (conjugate e b M - M) := by
    have : conjugate e b M - M = (conjugate e b U - M) - conjugate e b (U - M) := by rw [conjugate_sub]; abel
    rw [this]
    exact isFiniteRankLimit_sub hcU (isFiniteRankLimit_conjugate e b hUM)
  have h1 := (RA.2.1 M (conjugate e b M) (conjugate e b U) hM (isInvertible_conjugate e b hM) (isInvertible_conjugate e b hU) hcM hcU).1
  have h2 := (RA.2.2 M U hM hU hUM).2.1 Z W e b
  rw [h1, hg, h2, one_mul]
