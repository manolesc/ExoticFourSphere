import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.NormalFormCoordinateChange
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.QuadraticFormNegativeIndex
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open scoped Topology ContDiff Manifold
open Set Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ}

omit [FiniteDimensional ℝ E] in
lemma negativeIndex_smul_of_pos {B : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) :
    negativeIndex (c • B) = negativeIndex B := by
  unfold negativeIndex
  congr 1
  ext n
  have : ∀ W : Submodule ℝ E, IsNegDefOn (c • B) W ↔ IsNegDefOn B W := fun W => by
    refine forall₃_congr fun v _ _ => ?_
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun h => neg_of_mul_neg_right h hc.le, fun h => mul_neg_of_pos_of_neg hc h⟩
  simp only [this]

def normalFormSign (k : ℕ) {n : ℕ} (i : Fin n) : ℝ := if (i : ℕ) < k then -1 else 1

theorem exists_localDiffeo_eq_sum_sq (hg : ContDiff ℝ ∞ g) {x₀ : E}
    (hcrit : fderiv ℝ g x₀ = 0) (hH : IsNondegenerate (fderiv ℝ (fderiv ℝ g) x₀)) :
    ∃ Φ : OpenPartialHomeomorph E (Fin (Module.finrank ℝ E) → ℝ), x₀ ∈ Φ.source ∧ Φ x₀ = 0 ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, g x = g x₀ +
        ∑ i, normalFormSign (negativeIndex (fderiv ℝ (fderiv ℝ g) x₀)) i * (Φ x i) ^ 2 := by
  obtain ⟨Φ₀, hx₀, hΦ₀0, hsm, hsymm, -, hquad⟩ := exists_localDiffeo_eq_quadratic hg hcrit hH
  set H := fderiv ℝ (fderiv ℝ g) x₀
  have hg2 : ContDiff ℝ 2 g := hg.of_le ENat.LEInfty.out
  have hHs : ∀ v w, H v w = H w v := fun v w =>
    (hg2.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hA : IsNondegenerate ((1 / 2 : ℝ) • H) := (isNondegenerate_smul_iff (by norm_num)).2 hH
  have hAs : ∀ v w, ((1 / 2 : ℝ) • H) v w = ((1 / 2 : ℝ) • H) w v := fun v w => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hHs v w]
  obtain ⟨L, hL⟩ := hA.exists_equiv_sum_ite_sq hAs
  rw [negativeIndex_smul_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hL
  refine ⟨Φ₀.transHomeomorph L.toHomeomorph, hx₀, ?_, ?_, ?_, ?_⟩
  · simp [hΦ₀0]
  · simpa [OpenPartialHomeomorph.transHomeomorph_source] using
      L.contDiff.comp_contDiffOn hsm
  · rw [OpenPartialHomeomorph.transHomeomorph_target]
    refine (hsymm.comp L.symm.contDiff.contDiffOn fun z hz => ?_).congr fun z hz => ?_
    · simpa using hz
    · simp
  · intro x hx
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hx
    rw [hquad x hx]
    have := hL (Φ₀ x)
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      normalFormSign, Function.comp_apply]
    rw [this]

theorem exists_localDiffeo_eq_sum_sq_of_contDiffOn {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hcrit : fderiv ℝ g x₀ = 0) (hH : IsNondegenerate (fderiv ℝ (fderiv ℝ g) x₀)) :
    ∃ Φ : OpenPartialHomeomorph E (Fin (Module.finrank ℝ E) → ℝ), x₀ ∈ Φ.source ∧ Φ x₀ = 0 ∧
      Φ.source ⊆ U ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, g x = g x₀ +
        ∑ i, normalFormSign (negativeIndex (fderiv ℝ (fderiv ℝ g) x₀)) i * (Φ x i) ^ 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g' : E → ℝ := fun x => b x * g x with hg'def
  have hg' : ContDiff ℝ ∞ g' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        exact hx (hball (closedBall_subset_ball (by change ε / 2 < ε; linarith) h))
      rw [notMem_tsupport_iff_eventuallyEq] at hxs
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hxs] with y hy
      simp [hg'def, hy]
  have heq : g' =ᶠ[𝓝 x₀] g := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by positivity : (0:ℝ) < ε / 4)] with y hy
    simp [hg'def, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have h1 : fderiv ℝ g' x₀ = fderiv ℝ g x₀ := heq.fderiv_eq
  have h2 : fderiv ℝ (fderiv ℝ g') x₀ = fderiv ℝ (fderiv ℝ g) x₀ := heq.fderiv.fderiv_eq
  obtain ⟨Φ₁, hx₀Φ, hΦ0, hsm, hsymm, hquad⟩ :=
    exists_localDiffeo_eq_sum_sq hg' (h1 ▸ hcrit) (h2 ▸ hH)
  refine ⟨Φ₁.restrOpen (ball x₀ (ε / 4)) isOpen_ball, ⟨hx₀Φ, mem_ball_self (by positivity)⟩,
    by simpa using hΦ0, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hball (ball_subset_ball (by linarith) hx.2)
  · rw [OpenPartialHomeomorph.restrOpen_source]
    simpa using hsm.mono inter_subset_left
  · simpa using hsymm.mono inter_subset_left
  · intro x hx
    rw [OpenPartialHomeomorph.restrOpen_source] at hx
    have hgx : g x = g' x := by
      simp [hg'def, b.one_of_mem_closedBall (ball_subset_closedBall hx.2)]
    have hgx₀ : g x₀ = g' x₀ := heq.self_of_nhds.symm
    rw [hgx, hgx₀, ← h2, OpenPartialHomeomorph.coe_restrOpen]
    exact hquad x hx.1

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
def extChartOpenPartialHomeomorph (p : M) : OpenPartialHomeomorph M E :=
  (chartAt H p).transHomeomorph I.toHomeomorph

omit [FiniteDimensional ℝ E] in
@[simp] lemma coe_extChartOpenPartialHomeomorph (p : M) : ⇑(extChartOpenPartialHomeomorph I p) = extChartAt I p := by
  ext x; rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma coe_extChartOpenPartialHomeomorph_symm (p : M) :
    ⇑(extChartOpenPartialHomeomorph I p).symm = (extChartAt I p).symm := by
  ext x; rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma extChartOpenPartialHomeomorph_source (p : M) :
    (extChartOpenPartialHomeomorph I p).source = (extChartAt I p).source := by
  rw [extChartOpenPartialHomeomorph, OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]

omit [FiniteDimensional ℝ E] in
@[simp] lemma extChartOpenPartialHomeomorph_target (p : M) :
    (extChartOpenPartialHomeomorph I p).target = (extChartAt I p).target := by
  rw [extChartOpenPartialHomeomorph, OpenPartialHomeomorph.transHomeomorph_target, extChartAt_target,
    ModelWithCorners.Boundaryless.range_eq_univ, inter_univ]
  rfl

theorem exists_chart_eq_sum_sq [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hp : IsCriticalPoint I f p) (hH : IsNondegenerate (secondDeriv I f p)) :
    ∃ Φ : OpenPartialHomeomorph M (Fin (Module.finrank ℝ E) → ℝ), p ∈ Φ.source ∧ Φ p = 0 ∧
      ContMDiffOn I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I ∞ Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, f x = f p + ∑ i, normalFormSign (negativeIndex (secondDeriv I f p)) i * (Φ x i) ^ 2 := by
  set g : E → ℝ := writtenInChart I f p
  set U : Set E := (extChartAt I p).target
  have hU : IsOpen U := isOpen_extChartAt_target p
  have hx₀ : extChartAt I p p ∈ U := mem_extChartAt_target p
  have hg : ContDiffOn ℝ ∞ g U := by
    intro y hy
    have hy' : (extChartAt I p).symm y ∈ (extChartAt I p).source := (extChartAt I p).map_target hy
    have := contDiffAt_writtenInChart (q := p) (hf ((extChartAt I p).symm y)) hy'
    rw [(extChartAt I p).right_inv hy] at this
    exact this.contDiffWithinAt
  have hcrit : fderiv ℝ g (extChartAt I p p) = 0 :=
    (isCriticalPoint_iff_fderiv_writtenInChart_self_eq_zero ((hf p).mdifferentiableAt (by simp))).1 hp
  obtain ⟨Φ₁, hx₀Φ, hΦ0, hΦU, hsm, hsymm, hquad⟩ :=
    exists_localDiffeo_eq_sum_sq_of_contDiffOn hU hx₀ hg hcrit hH
  refine ⟨(extChartOpenPartialHomeomorph I p).trans Φ₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, extChartOpenPartialHomeomorph_source]
    exact ⟨mem_extChartAt_source p, by simpa using hx₀Φ⟩
  · show Φ₁ (extChartAt I p p) = 0
    exact hΦ0
  · have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
      rw [extChartAt_source]; exact contMDiffOn_extChartAt
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ Φ₁ Φ₁.source :=
      contMDiffOn_iff_contDiffOn.2 hsm
    rw [OpenPartialHomeomorph.trans_source, extChartOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.coe_trans, coe_extChartOpenPartialHomeomorph]
    exact h2.comp (h1.mono inter_subset_left) fun x hx => hx.2
  · have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p).target :=
      contMDiffOn_extChartAt_symm p
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, E) ∞ Φ₁.symm Φ₁.target :=
      contMDiffOn_iff_contDiffOn.2 hsymm
    rw [OpenPartialHomeomorph.trans_target, extChartOpenPartialHomeomorph_target,
      OpenPartialHomeomorph.coe_trans_symm, coe_extChartOpenPartialHomeomorph_symm]
    exact h1.comp (h2.mono inter_subset_left) fun z hz => hz.2
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source, extChartOpenPartialHomeomorph_source] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [mem_preimage, coe_extChartOpenPartialHomeomorph] at hx2
    have hfx : f x = g (extChartAt I p x) := by
      show f x = f ((extChartAt I p).symm (extChartAt I p x))
      rw [(extChartAt I p).left_inv hx1]
    have hfp : f p = g (extChartAt I p p) := by
      show f p = f ((extChartAt I p).symm (extChartAt I p p))
      rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    rw [hfx, hfp, hquad _ hx2]
    simp only [OpenPartialHomeomorph.coe_trans, coe_extChartOpenPartialHomeomorph, Function.comp_apply]
    rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
