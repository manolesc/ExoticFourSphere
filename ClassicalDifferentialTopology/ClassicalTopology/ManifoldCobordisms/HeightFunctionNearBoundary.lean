import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NormalizedInwardField
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

universe u

variable {n : ℕ} (C : ManifoldTriad.{u} n)

def triadProfile (t : ℝ) : ℝ := (1 - Real.exp (-t)) / 2

lemma triadProfile_zero : triadProfile 0 = 0 := by simp [triadProfile]

lemma triadProfile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ triadProfile t := by
  unfold triadProfile
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma triadProfile_lt_half (t : ℝ) : triadProfile t < 1 / 2 := by
  unfold triadProfile
  have := Real.exp_pos (-t)
  linarith

lemma triadProfile_eq_zero_iff {t : ℝ} : triadProfile t = 0 ↔ t = 0 := by
  unfold triadProfile
  constructor
  · intro h
    have h1 : Real.exp (-t) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h1
    linarith
  · rintro rfl; simp

lemma hasDerivAt_triadProfile (t : ℝ) : HasDerivAt triadProfile (Real.exp (-t) / 2) t := by
  unfold triadProfile
  have := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1
  exact (this.div_const 2).congr_deriv (by ring)

lemma contDiff_triadProfile : ContDiff ℝ ∞ triadProfile := by
  unfold triadProfile
  exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

section

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

omit C in
lemma directionalDeriv_comp {g : ℝ → ℝ} {g' : ℝ} {β : W → ℝ} {z : W} (hg : HasDerivAt g g' (β z))
    (hβ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β z) (v : TangentSpace (𝓡∂ (n + 1)) z) :
    directionalDeriv (g ∘ β) z v = g' * directionalDeriv β z v := by
  have h := (hg.hasFDerivAt.hasMFDerivAt).comp z hβ.hasMFDerivAt
  unfold directionalDeriv
  rw [h.mfderiv]
  change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β z v) = _
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_comm]

omit C in
lemma directionalDeriv_congr_of_eventuallyEq {f g : W → ℝ} {z : W} (h : f =ᶠ[𝓝 z] g)
    (v : TangentSpace (𝓡∂ (n + 1)) z) : directionalDeriv f z v = directionalDeriv g z v := by
  unfold directionalDeriv; rw [h.mfderiv_eq]; rfl

omit C in
lemma mfderiv_ne_zero_of_directionalDeriv_ne_zero {f : W → ℝ} {z : W} {v : TangentSpace (𝓡∂ (n + 1)) z}
    (h : directionalDeriv f z v ≠ 0) : mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0 := by
  intro h0; apply h; unfold directionalDeriv; rw [h0]; rfl

end

lemma isCompact_range_incomingInclusion : IsCompact (range C.incomingInclusion) := isCompact_range C.continuous_incomingInclusion
lemma isCompact_range_outgoingInclusion : IsCompact (range C.outgoingInclusion) := isCompact_range C.continuous_outgoingInclusion

theorem exists_heightFunction_regular_nhds_boundary :
    ∃ f : C.total → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      f ⁻¹' {0} = range C.incomingInclusion ∧ f ⁻¹' {1} = range C.outgoingInclusion ∧
      (∀ z ∈ range C.incomingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → 0 < directionalDeriv f z v) ∧
      (∀ z ∈ range C.outgoingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → directionalDeriv f z v < 0) ∧
      (∀ z ∈ (𝓡∂ (n + 1)).boundary C.total, mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0) ∧
      ∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f z ≠ 0 := by
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1))
    (n := (⊤ : ℕ∞)) C.isCompact_range_incomingInclusion.isClosed C.isCompact_range_outgoingInclusion.isClosed C.disjoint_range
  set β : C.total → ℝ := boundaryDefiningFunction n with hβ_def
  have hβs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ β := contMDiff_boundaryDefiningFunction
  let f : C.total → ℝ := fun x => χ x + (1 - 2 * χ x) * triadProfile (β x)
  have hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f :=
    χ.contMDiff.add ((contMDiff_const.sub (contMDiff_const.mul χ.contMDiff)).mul
      (contDiff_triadProfile.comp_contMDiff hβs))
  have hh0 : ∀ x, 0 ≤ triadProfile (β x) := fun x => triadProfile_nonneg (boundaryDefiningFunction_nonneg x)
  have hh1 : ∀ x, triadProfile (β x) < 1 / 2 := fun x => triadProfile_lt_half _
  have hconv : ∀ x, f x = (1 - χ x) * triadProfile (β x) + χ x * (1 - triadProfile (β x)) :=
    fun x => by simp only [f]; ring
  have h12 : ∀ x, 0 ≤ 1 - 2 * triadProfile (β x) := fun x => by linarith [hh1 x]
  have hkey : ∀ x, χ x * (1 - 2 * triadProfile (β x)) ≤ 1 - 2 * triadProfile (β x) :=
    fun x => mul_le_of_le_one_left (h12 x) (hχ01 x).2
  have hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    intro x
    obtain ⟨hc0, hc1⟩ := hχ01 x
    rw [hconv]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (hh0 x)) (mul_nonneg hc0 (by linarith [hh1 x]))
    · nlinarith [hkey x, hh0 x]
  have hχ0' : ∀ x ∈ range C.incomingInclusion, χ x = 0 := fun x hx => (hχ0.self_of_nhdsSet) x hx
  have hχ1' : ∀ x ∈ range C.outgoingInclusion, χ x = 1 := fun x hx => (hχ1.self_of_nhdsSet) x hx
  have hβ0 : ∀ x, β x = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary C.total := boundaryDefiningFunction_eq_zero_iff
  have hbd : ∀ x, x ∈ (𝓡∂ (n + 1)).boundary C.total ↔ x ∈ range C.incomingInclusion ∨ x ∈ range C.outgoingInclusion := by
    intro x; rw [← C.range_union_range_eq_boundary]; rfl
  have hinc : ∀ z ∈ range C.incomingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → 0 < directionalDeriv f z v := by
    intro z hz v hv
    have hloc : f =ᶠ[𝓝 z] (triadProfile ∘ β) := by
      have hz' : ∀ᶠ x in 𝓝 z, χ x = 0 := (mem_nhdsSet_iff_forall.1 hχ0) z hz
      filter_upwards [hz'] with x hx
      simp only [f, hx, comp_apply]; ring
    rw [directionalDeriv_congr_of_eventuallyEq hloc,
      directionalDeriv_comp (hasDerivAt_triadProfile (β z)) (hβs.mdifferentiableAt (by simp))]
    exact mul_pos (by positivity) (boundaryDefiningFunction_deriv_pos_of_normalCoord_pos (C.range_incomingInclusion_subset_boundary hz) hv)
  have hdec : ∀ z ∈ range C.outgoingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → directionalDeriv f z v < 0 := by
    intro z hz v hv
    have hloc : f =ᶠ[𝓝 z] ((fun t => 1 - triadProfile t) ∘ β) := by
      have hz' : ∀ᶠ x in 𝓝 z, χ x = 1 := (mem_nhdsSet_iff_forall.1 hχ1) z hz
      filter_upwards [hz'] with x hx
      simp only [f, hx, comp_apply]; ring
    rw [directionalDeriv_congr_of_eventuallyEq hloc,
      directionalDeriv_comp ((hasDerivAt_triadProfile (β z)).const_sub 1) (hβs.mdifferentiableAt (by simp))]
    have h1 := boundaryDefiningFunction_deriv_pos_of_normalCoord_pos (C.range_outgoingInclusion_subset_boundary hz) hv
    have h2 : 0 < Real.exp (-β z) / 2 := by positivity
    nlinarith
  refine ⟨f, hf, hf01, ?_, ?_, hinc, hdec, ?_, ?_⟩
  · ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      rw [hconv] at hx
      obtain ⟨hc0, hc1⟩ := hχ01 x
      have hA : 0 ≤ (1 - χ x) * triadProfile (β x) := mul_nonneg (by linarith) (hh0 x)
      have hB : 0 ≤ χ x * (1 - triadProfile (β x)) := mul_nonneg hc0 (by linarith [hh1 x])
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hA hB).1 hx
      have hχx : χ x = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · linarith [hh1 x]
      rw [hχx, sub_zero, one_mul, triadProfile_eq_zero_iff, hβ0, hbd] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (hχ1' x h1) (by rw [hχx]; norm_num)
    · intro hx
      have : β x = 0 := (hβ0 x).2 (C.range_incomingInclusion_subset_boundary hx)
      simp only [f, hχ0' x hx, this, triadProfile_zero]; ring
  · ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      rw [hconv] at hx
      have htp : triadProfile (β x) = 0 := by nlinarith [hkey x, hh0 x]
      have hχx : χ x = 1 := by rw [htp] at hx; linarith
      have h1 : triadProfile (β x) = 0 := htp
      rw [triadProfile_eq_zero_iff, hβ0, hbd] at h1
      rcases h1 with h1 | h1
      · exact absurd (hχ0' x h1) (by rw [hχx]; norm_num)
      · exact h1
    · intro hx
      have : β x = 0 := (hβ0 x).2 (C.range_outgoingInclusion_subset_boundary hx)
      simp only [f, hχ1' x hx, this, triadProfile_zero]; ring
  · intro z hz
    rcases (hbd z).1 hz with hz' | hz'
    · exact mfderiv_ne_zero_of_directionalDeriv_ne_zero (hinc z hz' _ (normalCoord_inwardVectorField_pos hz)).ne'
    · exact mfderiv_ne_zero_of_directionalDeriv_ne_zero (hdec z hz' _ (normalCoord_inwardVectorField_pos hz)).ne
  · obtain ⟨U₀, hU₀, hU₀sub, hχU₀⟩ :
        ∃ U, IsOpen U ∧ range C.incomingInclusion ⊆ U ∧ ∀ x ∈ U, χ x = 0 := by
      obtain ⟨U, hU, hsub, h⟩ := mem_nhdsSet_iff_exists.1 hχ0
      exact ⟨U, hU, hsub, fun x hx => h hx⟩
    obtain ⟨U₁, hU₁, hU₁sub, hχU₁⟩ :
        ∃ U, IsOpen U ∧ range C.outgoingInclusion ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
      obtain ⟨U, hU, hsub, h⟩ := mem_nhdsSet_iff_exists.1 hχ1
      exact ⟨U, hU, hsub, fun x hx => h hx⟩
    obtain ⟨V, hV, hVsub, hYV⟩ : ∃ V, IsOpen V ∧ (𝓡∂ (n + 1)).boundary C.total ⊆ V ∧
        ∀ x ∈ V, directionalDeriv β x (normalizedInwardField n x) = 1 := by
      obtain ⟨V, hV, hsub, h⟩ := mem_nhdsSet_iff_exists.1
        (eventually_directionalDeriv_normalizedInwardField_eq_one (n := n) (W := C.total))
      exact ⟨V, hV, hsub, fun x hx => h hx⟩
    have hopen : IsOpen ((U₀ ∪ U₁) ∩ V) := (hU₀.union hU₁).inter hV
    have hsub : (𝓡∂ (n + 1)).boundary C.total ⊆ (U₀ ∪ U₁) ∩ V := fun z hz =>
      ⟨((hbd z).1 hz).elim (fun h => Or.inl (hU₀sub h)) (fun h => Or.inr (hU₁sub h)), hVsub hz⟩
    refine mem_nhdsSet_iff_exists.2 ⟨_, hopen, hsub, fun z hz => ?_⟩
    have hβz : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β z := hβs.mdifferentiableAt (by simp)
    have hpos : 0 < Real.exp (-β z) / 2 := by positivity
    rcases hz.1 with hz0 | hz1
    · have hloc : f =ᶠ[𝓝 z] (triadProfile ∘ β) := by
        filter_upwards [hU₀.mem_nhds hz0] with x hx
        simp only [f, hχU₀ x hx, comp_apply]; ring
      apply mfderiv_ne_zero_of_directionalDeriv_ne_zero (v := normalizedInwardField n z)
      rw [directionalDeriv_congr_of_eventuallyEq hloc, directionalDeriv_comp (hasDerivAt_triadProfile (β z)) hβz, hYV z hz.2]
      positivity
    · have hloc : f =ᶠ[𝓝 z] ((fun t => 1 - triadProfile t) ∘ β) := by
        filter_upwards [hU₁.mem_nhds hz1] with x hx
        simp only [f, hχU₁ x hx, comp_apply]; ring
      apply mfderiv_ne_zero_of_directionalDeriv_ne_zero (v := normalizedInwardField n z)
      rw [directionalDeriv_congr_of_eventuallyEq hloc,
        directionalDeriv_comp ((hasDerivAt_triadProfile (β z)).const_sub 1) hβz, hYV z hz.2]
      linarith

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
