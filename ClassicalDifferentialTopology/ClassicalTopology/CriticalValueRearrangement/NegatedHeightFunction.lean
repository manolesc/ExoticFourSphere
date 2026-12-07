import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormGradientField
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.NegativeIndexOfNeg

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {d : ℕ}

def cyclicShiftPerm (d lam : ℕ) (h : lam ≤ d) : Fin d ≃ Fin d where
  toFun i := if hi : (i : ℕ) + lam < d then ⟨i + lam, hi⟩ else ⟨i + lam - d, by omega⟩
  invFun j := if hj : (j : ℕ) < lam then ⟨j + (d - lam), by omega⟩ else ⟨j - lam, by omega⟩
  left_inv i := by
    ext
    by_cases hi : (i : ℕ) + lam < d
    · simp only [hi, ↓reduceDIte]
      by_cases h2 : (i : ℕ) + lam < lam
      · omega
      · simp only [h2, ↓reduceDIte]; omega
    · simp only [hi, ↓reduceDIte]
      have h2 : (i : ℕ) + lam - d < lam := by omega
      simp only [h2, ↓reduceDIte]; omega
  right_inv j := by
    ext
    by_cases hj : (j : ℕ) < lam
    · simp only [hj, ↓reduceDIte]
      have h2 : ¬ ((j : ℕ) + (d - lam) + lam < d) := by omega
      simp only [h2, ↓reduceDIte]; omega
    · simp only [hj, ↓reduceDIte]
      have h2 : (j : ℕ) - lam + lam < d := by omega
      simp only [h2, ↓reduceDIte]; omega

lemma cyclicShiftPerm_lt_iff {lam : ℕ} (h : lam ≤ d) (i : Fin d) :
    ((cyclicShiftPerm d lam h i : Fin d) : ℕ) < lam ↔ ¬ (i : ℕ) < d - lam := by
  unfold cyclicShiftPerm
  simp only [Equiv.coe_fn_mk]
  by_cases hi : (i : ℕ) + lam < d
  · simp only [hi, ↓reduceDIte]; omega
  · simp only [hi, ↓reduceDIte]; omega

lemma normalFormSign_cyclicShiftPerm {lam : ℕ} (h : lam ≤ d) (i : Fin d) :
    normalFormSign lam (cyclicShiftPerm d lam h i) = -normalFormSign (d - lam) i := by
  unfold normalFormSign
  by_cases hi : (i : ℕ) < d - lam
  · rw [if_neg ((cyclicShiftPerm_lt_iff h i).not.2 (not_not.2 hi)), if_pos hi]; norm_num
  · rw [if_pos ((cyclicShiftPerm_lt_iff h i).2 hi), if_neg hi]

def permuteCoordsCLE (d lam : ℕ) (h : lam ≤ d) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (cyclicShiftPerm d lam h)).toContinuousLinearEquiv

@[simp] lemma permuteCoordsCLE_apply {lam : ℕ} (h : lam ≤ d) (y : Fin d → ℝ) (i : Fin d) :
    permuteCoordsCLE d lam h y i = y (cyclicShiftPerm d lam h i) := rfl

lemma normalFormQuadratic_permuteCoordsCLE {lam : ℕ} (h : lam ≤ d) (y : Fin d → ℝ) :
    normalFormQuadratic (d - lam) (permuteCoordsCLE d lam h y) = -normalFormQuadratic lam y := by
  simp only [normalFormQuadratic, permuteCoordsCLE_apply]
  rw [← Equiv.sum_comp (cyclicShiftPerm d lam h) (fun j => normalFormSign lam j * y j ^ 2), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normalFormSign_cyclicShiftPerm h i]; ring

lemma permuteCoordsCLE_normalFormField {lam : ℕ} (h : lam ≤ d) (y : Fin d → ℝ) :
    permuteCoordsCLE d lam h (normalFormField lam y) = -normalFormField (d - lam) (permuteCoordsCLE d lam h y) := by
  ext i
  simp only [permuteCoordsCLE_apply, normalFormField_apply, Pi.neg_apply, normalFormSign_cyclicShiftPerm h i]
  ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

lemma hasMFDerivAt_const_sub {F : M → ℝ} {x : M} {F' : TangentSpace I x →L[ℝ] ℝ}
    (hF : HasMFDerivAt I 𝓘(ℝ, ℝ) F x F') (c : ℝ) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => c - F y) x (-F') := by
  have h := ((hasDerivAt_id (F x)).const_sub c).hasFDerivAt.hasMFDerivAt.comp x hF
  exact h.congr_mfderiv (by ext v; change F' v • (-1 : ℝ) = -F' v; rw [smul_eq_mul, mul_neg_one])

lemma mfderiv_const_sub {F : M → ℝ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) (c : ℝ) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => c - F y) x = -mfderiv I 𝓘(ℝ, ℝ) F x :=
  (hasMFDerivAt_const_sub hF.hasMFDerivAt c).mfderiv

lemma tangentDeriv_const_sub {F : M → ℝ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) (c : ℝ) (v : TangentSpace I x) :
    tangentDeriv I (fun y => c - F y) x v = -tangentDeriv I F x v := by
  rw [tangentDeriv, tangentDeriv, mfderiv_const_sub hF c]; rfl

lemma directionalDeriv_neg (F : M → ℝ) (x : M) (v : TangentSpace I x) : tangentDeriv I F x (-v) = -tangentDeriv I F x v := by
  rw [show -v = (-1 : ℝ) • v by rw [neg_one_smul], directionalDeriv_smul, neg_one_mul]

lemma isCriticalPoint_const_sub_iff {F : M → ℝ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) (c : ℝ) :
    IsCriticalPoint I (fun y => c - F y) x ↔ IsCriticalPoint I F x := by
  rw [IsCriticalPoint, IsCriticalPoint, mfderiv_const_sub hF c]; exact neg_eq_zero

theorem secondDerivInChart_const_sub (F : M → ℝ) (c : ℝ) (q p : M) :
    secondDerivInChart I (fun y => c - F y) q p = -secondDerivInChart I F q p := by
  unfold secondDerivInChart
  have h1 : fderiv ℝ (writtenInChart I (fun y => c - F y) q) = -fderiv ℝ (writtenInChart I F q) := by
    funext e
    exact fderiv_const_sub c
  rw [h1, fderiv_neg]

theorem secondDeriv_const_sub (F : M → ℝ) (c : ℝ) (p : M) :
    secondDeriv I (fun y => c - F y) p = -secondDeriv I F p :=
  secondDerivInChart_const_sub F c p p

lemma isNondegenerate_secondDeriv_const_sub_iff {F : M → ℝ} {p : M} (c : ℝ) :
    IsNondegenerate (secondDeriv I (fun y => c - F y) p) ↔ IsNondegenerate (secondDeriv I F p) := by
  rw [secondDeriv_const_sub]
  exact ⟨fun h v hv => h v fun w => by rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, hv w, neg_zero],
    fun h v hv => h v fun w => by have := hv w; rwa [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply,
      neg_eq_zero] at this⟩

variable [FiniteDimensional ℝ E]

theorem negativeIndex_secondDeriv_const_sub [I.Boundaryless] [IsManifold I 2 M] {F : M → ℝ} {p : M}
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 F p) (hnd : IsNondegenerate (secondDeriv I F p)) (c : ℝ) :
    negativeIndex (secondDeriv I (fun y => c - F y) p) = Module.finrank ℝ E - negativeIndex (secondDeriv I F p) := by
  rw [negativeIndex_secondDeriv, negativeIndex_secondDeriv, secondDerivInChart_const_sub]
  exact negativeIndex_neg (E := E) hnd (secondDerivInChart_symm hF (mem_extChartAt_source p))

namespace QuadraticFormChart

variable {F : M → ℝ} {p : M} {lam : ℕ} (Ψ : QuadraticFormChart I F p lam)

def constSub (c : ℝ) (h : lam ≤ Module.finrank ℝ E) :
    QuadraticFormChart I (fun y => c - F y) p (Module.finrank ℝ E - lam) where
  chart := Ψ.chart.transHomeomorph (permuteCoordsCLE _ lam h).toHomeomorph
  mem_source := by rw [OpenPartialHomeomorph.transHomeomorph_source]; exact Ψ.mem_source
  apply_eq_zero := by
    rw [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      Ψ.apply_eq_zero, map_zero]
  contMDiffOn := by
    rw [OpenPartialHomeomorph.transHomeomorph_source]
    exact (permuteCoordsCLE _ lam h).contDiff.contMDiff.comp_contMDiffOn Ψ.contMDiffOn
  contMDiffOn_symm := by
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    intro y hy
    have := (Ψ.contMDiffOn_symm _ hy).comp y ((permuteCoordsCLE _ lam h).symm.contDiff.contMDiff y).contMDiffWithinAt
      (fun z hz => hz)
    exact this.congr (fun z _ => rfl) rfl
  eq_add_normalFormQuadratic x hx := by
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hx
    rw [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      normalFormQuadratic_permuteCoordsCLE, Ψ.eq_add_normalFormQuadratic x hx]
    ring

omit [FiniteDimensional ℝ E] in
@[simp] lemma constSub_chart_source (c : ℝ) (h : lam ≤ Module.finrank ℝ E) :
    (Ψ.constSub c h).chart.source = Ψ.chart.source := OpenPartialHomeomorph.transHomeomorph_source _ _

omit [FiniteDimensional ℝ E] in
lemma constSub_chart_apply (c : ℝ) (h : lam ≤ Module.finrank ℝ E) (x : M) :
    (Ψ.constSub c h).chart x = permuteCoordsCLE _ lam h (Ψ.chart x) := rfl

omit [FiniteDimensional ℝ E] in
lemma mfderiv_constSub_chart (c : ℝ) (h : lam ≤ Module.finrank ℝ E) {x : M} (hx : x ∈ Ψ.chart.source)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.constSub c h).chart x v =
      permuteCoordsCLE _ lam h (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x v) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.constSub c h).chart x
      (((permuteCoordsCLE _ lam h : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))).comp
        (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x)) :=
    (permuteCoordsCLE _ lam h).hasFDerivAt.hasMFDerivAt.comp x (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt
  rw [h1.mfderiv]; rfl

omit [FiniteDimensional ℝ E] in
theorem mfderiv_constSub_chart_neg (c : ℝ) (h : lam ≤ Module.finrank ℝ E) {x : M} (hx : x ∈ Ψ.chart.source)
    {v : TangentSpace I x}
    (hv : mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ.chart x v = normalFormField lam (Ψ.chart x)) :
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (Ψ.constSub c h).chart x (-v) =
      normalFormField (Module.finrank ℝ E - lam) ((Ψ.constSub c h).chart x) := by
  rw [map_neg, Ψ.mfderiv_constSub_chart c h hx, hv, permuteCoordsCLE_normalFormField, constSub_chart_apply]
  exact neg_neg _

end QuadraticFormChart

theorem IsGradientAdaptedField.const_sub [I.Boundaryless] [IsManifold I 2 M] {F : M → ℝ} {ξ : (x : M) → TangentSpace I x}
    (h : IsGradientAdaptedField I F ξ) (hF : ContMDiff I 𝓘(ℝ, ℝ) 2 F) (hM : HasNondegenerateCriticalPoints I F) (c : ℝ) :
    IsGradientAdaptedField I (fun y => c - F y) (fun x => -ξ x) where
  directionalDeriv_pos x hx := by
    have hFx : MDifferentiableAt I 𝓘(ℝ, ℝ) F x := (hF x).mdifferentiableAt (by norm_num)
    rw [tangentDeriv_const_sub hFx, directionalDeriv_neg, neg_neg]
    exact h.directionalDeriv_pos x ((isCriticalPoint_const_sub_iff hFx c).not.1 hx)
  exists_normalFormChart r hr := by
    have hFr : MDifferentiableAt I 𝓘(ℝ, ℝ) F r := (hF r).mdifferentiableAt (by norm_num)
    have hrF : IsCriticalPoint I F r := (isCriticalPoint_const_sub_iff hFr c).1 hr
    obtain ⟨Ψ, hΨ⟩ := h.exists_normalFormChart r hrF
    have hidx : negativeIndex (secondDeriv I (fun y => c - F y) r) =
        Module.finrank ℝ E - negativeIndex (secondDeriv I F r) := negativeIndex_secondDeriv_const_sub (hF r) (hM r hrF) c
    have key : ∀ l, l = Module.finrank ℝ E - negativeIndex (secondDeriv I F r) →
        ∃ Ψ' : QuadraticFormChart I (fun y => c - F y) r l, ∀ x ∈ Ψ'.chart.source,
          mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ'.chart x (-ξ x) = normalFormField l (Ψ'.chart x) := by
      rintro l rfl
      refine ⟨Ψ.constSub c (by rw [negativeIndex_secondDeriv]; exact negativeIndex_le_finrank _), fun x hx => ?_⟩
      rw [QuadraticFormChart.constSub_chart_source] at hx
      exact Ψ.mfderiv_constSub_chart_neg c _ hx (hΨ x hx)
    exact key _ hidx

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
