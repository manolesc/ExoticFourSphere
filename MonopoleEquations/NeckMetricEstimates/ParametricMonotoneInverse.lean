import MonopoleEquations.NeckMetricEstimates.SincLogProfile
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ParametricMonotoneInverse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isOpen_setOf_mem_and_mem_Ioo (U : Set E) (a b : E → ℝ) (hU : IsOpen U) (ha : ContinuousOn a U)
    (hb : ContinuousOn b U) : IsOpen {p : E × ℝ | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, x⟩ ⟨hp, h1, h2⟩
  have hpn : U ∈ 𝓝 p := hU.mem_nhds hp
  have ca : ContinuousAt (fun q : E × ℝ => a q.1) (p, x) :=
    (ha.continuousAt hpn).comp continuousAt_fst
  have cb : ContinuousAt (fun q : E × ℝ => b q.1) (p, x) :=
    (hb.continuousAt hpn).comp continuousAt_fst
  have e1 : ∀ᶠ q in 𝓝 (p, x), a q.1 < q.2 := ca.eventually_lt continuousAt_snd h1
  have e2 : ∀ᶠ q in 𝓝 (p, x), q.2 < b q.1 := continuousAt_snd.eventually_lt cb h2
  have e0 : ∀ᶠ q in 𝓝 (p, x), q.1 ∈ U := continuousAt_fst.preimage_mem_nhds hpn
  filter_upwards [e0, e1, e2] with q h0 h1 h2 using ⟨h0, h1, h2⟩

theorem strictMonoOn_slice_of_deriv_pos (U : Set E) (a b : E → ℝ) (f : E × ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1})
    (hd : ∀ p ∈ U, ∀ x ∈ Ioo (a p) (b p), 0 < deriv (fun y => f (p, y)) x) (p : E) (hp : p ∈ U) :
    StrictMonoOn (fun y => f (p, y)) (Ioo (a p) (b p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hp, hy.1, hy.2⟩)
  · rw [interior_Ioo]; exact hd p hp

def fstProdContinuousLinearEquiv (L : E × ℝ →L[ℝ] ℝ) (hc : L (0, 1) ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ E ℝ).prod L)
    ((ContinuousLinearMap.fst ℝ E ℝ).prod ((L (0, 1))⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
      L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)))))
    (by
      rintro ⟨h, s⟩
      have e : L (h, s) = L (h, 0) + s * L (0, 1) := by
        rw [← smul_eq_mul, ← L.map_smul, ← L.map_add]; simp
      simp [e]
      field_simp)
    (by
      rintro ⟨h, t⟩
      have e : ∀ s, L (h, s) = L (h, 0) + s * L (0, 1) := fun s => by
        rw [← smul_eq_mul, ← L.map_smul, ← L.map_add]; simp
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq, true_and]
      simp
      rw [e ((L (0, 1))⁻¹ * (t - L (h, 0)))]
      field_simp; ring)

theorem coe_fstProdContinuousLinearEquiv (L : E × ℝ →L[ℝ] ℝ) (hc : L (0, 1) ≠ 0) :
    (fstProdContinuousLinearEquiv L hc : E × ℝ →L[ℝ] E × ℝ) = (ContinuousLinearMap.fst ℝ E ℝ).prod L := rfl

open Classical in
def parametricInverse (a b : E → ℝ) (f : E × ℝ → ℝ) (q : E × ℝ) : ℝ :=
  if h : ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2 then h.choose else 0

variable [FiniteDimensional ℝ E]

theorem parametricInverse_apply_apply (U : Set E) (a b : E → ℝ) (f : E × ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1})
    (hd : ∀ p ∈ U, ∀ x ∈ Ioo (a p) (b p), 0 < deriv (fun y => f (p, y)) x)
    (p : E) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (a p) (b p)) : parametricInverse a b f (p, f (p, x)) = x := by
  have hex : ∃ y ∈ Ioo (a (p, f (p, x)).1) (b (p, f (p, x)).1),
      f ((p, f (p, x)).1, y) = (p, f (p, x)).2 := ⟨x, hx, rfl⟩
  rw [parametricInverse, dif_pos hex]
  exact (strictMonoOn_slice_of_deriv_pos U a b f hf hd p hp).injOn hex.choose_spec.1 hx hex.choose_spec.2

theorem image_mem_nhds_and_contDiffAt_parametricInverse (U : Set E) (a b : E → ℝ) (f : E × ℝ → ℝ) (hU : IsOpen U)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1})
    (hd : ∀ p ∈ U, ∀ x ∈ Ioo (a p) (b p), 0 < deriv (fun y => f (p, y)) x)
    (p : E) (hp : p ∈ U) (x : ℝ) (hx : x ∈ Ioo (a p) (b p)) :
    {q : E × ℝ | q.1 ∈ U ∧ ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2} ∈ 𝓝 (p, f (p, x)) ∧
      ContDiffAt ℝ ∞ (parametricInverse a b f) (p, f (p, x)) := by
  have hΩ := isOpen_setOf_mem_and_mem_Ioo U a b hU ha hb
  have hz : (p, x) ∈ {p : E × ℝ | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1} := ⟨hp, hx.1, hx.2⟩
  have hfz : ContDiffAt ℝ ∞ f (p, x) := hf.contDiffAt (hΩ.mem_nhds hz)
  set L := fderiv ℝ f (p, x) with hLdef
  have hL : HasFDerivAt f L (p, x) := (hfz.differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun y => f (p, y)) (L (0, 1)) x :=
    hL.comp_hasDerivAt x ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
  have hc : L (0, 1) ≠ 0 := by
    rw [← hsl.deriv]; exact (hd p hp x hx).ne'
  set F : E × ℝ → E × ℝ := fun q => (q.1, f q) with hFdef
  have hF : ContDiffAt ℝ ∞ F (p, x) := contDiffAt_fst.prodMk hfz
  have hF' : HasFDerivAt F (fstProdContinuousLinearEquiv L hc : E × ℝ →L[ℝ] E × ℝ) (p, x) := by
    rw [coe_fstProdContinuousLinearEquiv]; exact hasFDerivAt_fst.prodMk hL
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := hF.localInverse hF' hn with hφdef
  have hφ : ContDiffAt ℝ ∞ φ (F (p, x)) := hF.to_localInverse hF' hn
  have hφz : φ (F (p, x)) = (p, x) := hF.localInverse_apply_image hF' hn
  have hright : ∀ᶠ w in 𝓝 (F (p, x)), F (φ w) = w :=
    (hF.hasStrictFDerivAt' hF' hn).eventually_right_inverse
  have hin : ∀ᶠ w in 𝓝 (F (p, x)), φ w ∈ {p : E × ℝ | p.1 ∈ U ∧ a p.1 < p.2 ∧ p.2 < b p.1} :=
    hφ.continuousAt.preimage_mem_nhds (by rw [hφz]; exact hΩ.mem_nhds hz)
  have hev : ∀ᶠ w in 𝓝 (F (p, x)),
      (w.1 ∈ U ∧ ∃ x ∈ Ioo (a w.1) (b w.1), f (w.1, x) = w.2) ∧ parametricInverse a b f w = (φ w).2 := by
    filter_upwards [hright, hin] with w h1 h2
    obtain ⟨w1, w2⟩ := w
    rcases hφw : φ (w1, w2) with ⟨p', x'⟩
    rw [hφw] at h1 h2
    simp only [hFdef, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨⟨h2.1, x', ⟨h2.2.1, h2.2.2⟩, rfl⟩, ?_⟩
    exact parametricInverse_apply_apply U a b f hf hd p' h2.1 x' ⟨h2.2.1, h2.2.2⟩
  refine ⟨(hev.mono fun w h => h.1), ?_⟩
  exact (contDiffAt_snd.comp _ hφ).congr_of_eventuallyEq (hev.mono fun w h => h.2)

end ParametricMonotoneInverse

theorem existsSmoothParametricInverse_holds : ExistsSmoothParametricInverse := by
  intro E _ _ _ U a b f hU ha hb hf hd
  have key : ∀ q ∈ {q : E × ℝ | q.1 ∈ U ∧ ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2},
      {q : E × ℝ | q.1 ∈ U ∧ ∃ x ∈ Ioo (a q.1) (b q.1), f (q.1, x) = q.2} ∈ 𝓝 q ∧
        ContDiffAt ℝ ∞ (ParametricMonotoneInverse.parametricInverse a b f) q := by
    rintro ⟨p, t⟩ ⟨hp, x, hx, ht⟩
    simp only at hp hx ht
    subst ht
    exact ParametricMonotoneInverse.image_mem_nhds_and_contDiffAt_parametricInverse U a b f hU ha hb hf hd p hp x hx
  refine ⟨ParametricMonotoneInverse.parametricInverse a b f, ?_, ?_, ?_⟩
  · exact isOpen_iff_mem_nhds.2 fun q hq => (key q hq).1
  · exact fun q hq => (key q hq).2.contDiffWithinAt
  · exact fun p hp x hx => ParametricMonotoneInverse.parametricInverse_apply_apply U a b f hf hd p hp x hx

instance instFactExistsSmoothParametricInverse : Fact ExistsSmoothParametricInverse := ⟨existsSmoothParametricInverse_holds⟩

end MonopoleEquations
