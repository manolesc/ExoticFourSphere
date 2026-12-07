import MonopoleEquations.RadialAndCylinderGauges.ExteriorWeightedL2Closure
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

lemma allDerivsBoundedAwayFromOrigin_bilinear {f : ℂ → A} {g : ℂ → B} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hg : ContDiffOn ℝ ∞ g puncturedPlane)
    (hbf : AllDerivsBoundedAwayFromOrigin f) (hbg : AllDerivsBoundedAwayFromOrigin g) (L : A →L[ℝ] B →L[ℝ] C) : AllDerivsBoundedAwayFromOrigin fun z => L (f z) (g z) := by
  choose cf hcf using hbf
  choose cg hcg using hbg
  intro n
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * max (cf i) 0 * max (cg (n - i)) 0,
    fun z hz => (iteratedFDerivNorm_bilinear_le isOpen_puncturedPlane L hf hg (mem_puncturedPlane_of_mem_halfNormExterior hz) n).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
  have a := (hcf i z hz).trans (le_max_left _ (0 : ℝ))
  have b := (hcg (n - i) z hz).trans (le_max_left _ (0 : ℝ))
  have b0 := iteratedFDerivNorm_nonneg (n - i) g z
  have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
  have m1 : (n.choose i : ℝ) * iteratedFDerivNorm i f z ≤ (n.choose i : ℝ) * max (cf i) 0 :=
    mul_le_mul_of_nonneg_left a hch
  exact mul_le_mul m1 b b0 (mul_nonneg hch (le_max_right _ _))

lemma allDerivsBoundedAwayFromOrigin_prod {f : ℂ → A} {g : ℂ → B} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hg : ContDiffOn ℝ ∞ g puncturedPlane)
    (hbf : AllDerivsBoundedAwayFromOrigin f) (hbg : AllDerivsBoundedAwayFromOrigin g) : AllDerivsBoundedAwayFromOrigin fun z => (f z, g z) := by
  have e : (fun z => (f z, g z)) = fun z =>
      ContinuousLinearMap.inl ℝ A B (f z) + ContinuousLinearMap.inr ℝ A B (g z) := by
    funext z; simp
  rw [e]
  choose cf hcf using hbf
  choose cg hcg using hbg
  intro j
  refine ⟨‖ContinuousLinearMap.inl ℝ A B‖ * cf j + ‖ContinuousLinearMap.inr ℝ A B‖ * cg j,
    fun z hz => ?_⟩
  have h := iteratedFDerivNorm_add_le isOpen_puncturedPlane (contDiffOn_clm_comp hf (ContinuousLinearMap.inl ℝ A B))
    (contDiffOn_clm_comp hg (ContinuousLinearMap.inr ℝ A B)) (mem_puncturedPlane_of_mem_halfNormExterior hz) j
  have h1 := iteratedFDerivNorm_clm_comp_le isOpen_puncturedPlane hf (ContinuousLinearMap.inl ℝ A B) (mem_puncturedPlane_of_mem_halfNormExterior hz) j
  have h2 := iteratedFDerivNorm_clm_comp_le isOpen_puncturedPlane hg (ContinuousLinearMap.inr ℝ A B) (mem_puncturedPlane_of_mem_halfNormExterior hz) j
  have h3 := mul_le_mul_of_nonneg_left (hcf j z hz) (norm_nonneg (ContinuousLinearMap.inl ℝ A B))
  have h4 := mul_le_mul_of_nonneg_left (hcg j z hz) (norm_nonneg (ContinuousLinearMap.inr ℝ A B))
  linarith

lemma allDerivsBoundedAwayFromOrigin_comp_contDiff [FiniteDimensional ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hb : AllDerivsBoundedAwayFromOrigin f)
    (G : A → C) (hG : ContDiff ℝ ∞ G) : AllDerivsBoundedAwayFromOrigin fun z => G (f z) := by
  choose c hc using hb
  intro j
  obtain ⟨CG, hCG⟩ : ∃ CG, ∀ y ∈ closedBall (0 : A) (c 0), ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i G y‖ ≤ CG := by
    have hcont : Continuous fun y => ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i G y‖ :=
      continuous_finsetSum _ fun i _ => (ContDiff.continuous_iteratedFDeriv (natCast_le_infty i) hG).norm
    obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : A) (c 0)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨CG, fun y hy i hi => ?_⟩
    have := hCG y hy
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
    exact (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))).trans this
  set D := 1 + ∑ i ∈ Finset.range (j + 1), |c i| with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (j + 1), |c i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(j.factorial : ℝ) * CG * D ^ j, fun z hz => ?_⟩
  have hzO : z ∈ puncturedPlane := mem_puncturedPlane_of_mem_halfNormExterior hz
  have h := norm_iteratedFDerivWithin_comp_le (g := G) (f := f) (s := puncturedPlane) (t := univ) (n := j)
    hG.contDiffOn hf (natCast_le_infty j) uniqueDiffOn_univ isOpen_puncturedPlane.uniqueDiffOn (mapsTo_univ _ _) hzO
    (C := CG) (D := D) ?_ ?_
  · rw [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen isOpen_puncturedPlane hzO] at h; exact h
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    refine hCG _ ?_ i hi
    rw [mem_closedBall_zero_iff]
    have := hc 0 z hz
    rwa [iteratedFDerivNorm_zero] at this
  · intro i hi1 hij
    rw [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen isOpen_puncturedPlane hzO]
    have hci : c i ≤ D := by
      have : |c i| ≤ ∑ i ∈ Finset.range (j + 1), |c i| :=
        Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      linarith [le_abs_self (c i)]
    exact (hc i z hz).trans (hci.trans (le_self_pow₀ hD1 (by omega)))

end ExteriorWeightedDerivBounds
end MonopoleEquations
