import MonopoleEquations.CuspNeckDensities.LatticeTransplantBasic
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplant
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

lemma contDiffAt_latticePoint_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : E → ℝ} {p0 : E}
    (hl : ContDiffAt ℝ ∞ l p0) (z0 : ℂ) (j k : ℤ) :
    ContDiffAt ℝ ∞ (fun q : E × ℂ => rectangularLatticePoint (l q.1) j k) (p0, z0) := by
  simp only [rectangularLatticePoint]
  have h1 : ContDiffAt ℝ ∞ (fun q : E × ℂ => ((l q.1 : ℝ) : ℂ)) (p0, z0) :=
    ofRealCLM.contDiff.contDiffAt.comp (p0, z0) (hl.comp (p0, z0) contDiffAt_fst)
  exact (contDiffAt_const.mul h1).add contDiffAt_const

variable (hA : TwoArtanhHalfProperties)
include hA

lemma contDiffOn_latticeTransplant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E} {l : E → ℝ}
    {F : E → ℂ → ℂ} (hW : IsOpen W) (hl : ContDiffOn ℝ ∞ l W) (hl4 : ∀ p ∈ W, 4 ≤ l p)
    (hF : ContDiffOn ℝ ∞ (fun q : E × ℂ => F q.1 q.2) (W ×ˢ univ)) (hG : ∀ p ∈ W, FixesOutsideSmallDisc (F p)) :
    ContDiffOn ℝ ∞ (fun q : E × ℂ => latticeTransplant (l q.1) (F q.1) q.2) (W ×ˢ univ) := by
  rintro ⟨p0, z0⟩ ⟨hp0, -⟩
  apply ContDiffAt.contDiffWithinAt
  have hlp : ContDiffAt ℝ ∞ l p0 := hl.contDiffAt (hW.mem_nhds hp0)
  have hWn : ∀ᶠ q : E × ℂ in 𝓝 (p0, z0), q.1 ∈ W :=
    continuousAt_fst.preimage_mem_nhds (hW.mem_nhds hp0)
  set L0 := l p0
  set j := realLatticeIndex L0 z0
  set k := imagLatticeIndex z0
  by_cases h : ‖z0 - rectangularLatticePoint L0 j k‖ < 1
  · have hla := contDiffAt_latticePoint_comp hlp z0 j k
    have hw : ContDiffAt ℝ ∞ (fun q : E × ℂ => q.2 - rectangularLatticePoint (l q.1) j k) (p0, z0) :=
      contDiffAt_snd.sub hla
    have hX : ContDiffAt ℝ ∞ (fun y => localCoordAtOne (exp y)) (z0 - rectangularLatticePoint L0 j k) :=
      (hA.twoArtanhHalf_localCoord_exp _ (by linarith)).2.1.contDiffAt.restrict_scalars ℝ
    have hXq : ContDiffAt ℝ ∞ (fun q : E × ℂ => localCoordAtOne (exp (q.2 - rectangularLatticePoint (l q.1) j k))) (p0, z0) :=
      ContDiffAt.comp (g := fun y => localCoordAtOne (exp y)) (p0, z0) hX hw
    have hFp : ContDiffAt ℝ ∞ (fun q : E × ℂ => F q.1 q.2) (p0, localCoordAtOne (exp (z0 - rectangularLatticePoint L0 j k))) :=
      hF.contDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hp0, trivial⟩)
    have hFq : ContDiffAt ℝ ∞ (fun q : E × ℂ => F q.1 (localCoordAtOne (exp (q.2 - rectangularLatticePoint (l q.1) j k)))) (p0, z0) :=
      ContDiffAt.comp (g := fun q : E × ℂ => F q.1 q.2) (p0, z0) hFp (contDiffAt_fst.prodMk hXq)
    have hp := twoArtanhHalf_apply_localCoordAtOne_exp_bounds hA (hG p0 hp0) h
    have hath : ContDiffAt ℝ ∞ twoArtanhHalf (F p0 (localCoordAtOne (exp (z0 - rectangularLatticePoint L0 j k)))) :=
      (hA.localCoord_exp_twoArtanhHalf _ hp.2.1).2.1.contDiffAt.restrict_scalars ℝ
    have hΨ := hla.add (ContDiffAt.comp (g := twoArtanhHalf) (p0, z0) hath hFq)
    apply hΨ.congr_of_eventuallyEq
    have hc : ∀ᶠ q : E × ℂ in 𝓝 (p0, z0), ‖q.2 - rectangularLatticePoint (l q.1) j k‖ < 1 :=
      hw.continuousAt.norm.eventually (gt_mem_nhds h)
    filter_upwards [hWn, hc] with q hq hq'
    exact (latticeTransplant_eq_of_norm_sub_latticePoint_lt hA (hl4 _ hq) (hG _ hq) hq').1
  · have h1 : ∀ j' k' : ℤ, 1 ≤ ‖z0 - rectangularLatticePoint L0 j' k'‖ := by
      intro j' k'
      by_contra h2
      rw [not_le] at h2
      obtain ⟨hj, hk, -⟩ := latticeIndex_eq_and_latticeReduce_eq_of_near hA (hl4 p0 hp0) (h2.trans (by norm_num))
      rw [← hj, ← hk] at h2
      exact h h2
    set M := |z0.re| / 4 + 1
    have hM : 0 < M := by positivity
    have hlc : ∀ᶠ q : E × ℂ in 𝓝 (p0, z0), |l q.1 - L0| * M < 1 / 4 := by
      have hc : ContinuousAt (fun q : E × ℂ => |l q.1 - L0| * M) (p0, z0) :=
        (((hlp.continuousAt.comp continuousAt_fst).sub continuousAt_const).abs).mul continuousAt_const
      have h0 : (fun q : E × ℂ => |l q.1 - L0| * M) (p0, z0) < 1 / 4 := by simp [L0]
      exact hc.eventually (gt_mem_nhds h0)
    have hzc : ∀ᶠ q : E × ℂ in 𝓝 (p0, z0), ‖q.2 - z0‖ < 1 / 4 := by
      have hc : ContinuousAt (fun q : E × ℂ => ‖q.2 - z0‖) (p0, z0) :=
        (continuousAt_snd.sub continuousAt_const).norm
      have h0 : (fun q : E × ℂ => ‖q.2 - z0‖) (p0, z0) < 1 / 4 := by simp
      exact hc.eventually (gt_mem_nhds h0)
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [hWn, hlc, hzc] with q hq hq1 hq2
    exact latticeTransplant_eq_self_of_le_norm_latticeReduce hA (hl4 _ hq) (hG _ hq) (le_norm_latticeReduce_of_near_point_far_from_lattice hA (hl4 _ hq) h1 hq2 hq1)

end MonopoleEquations.LatticeTransplant
