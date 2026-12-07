import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.ThinTubeGluing.JetNormCompositionEstimate
import MonopoleEquations.ThinTubeGluing.JetNormProductEstimate
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeExponentialExpansion

variable {W W' : Type}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_isCompact_interior_between {K K' : Set RealFourSpace} (hK : IsCompact K) (hKK : K ⊆ interior K') :
    ∃ K₁, IsCompact K₁ ∧ K ⊆ interior K₁ ∧ K₁ ⊆ interior K' := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKK
  refine ⟨cthickening (δ / 2) K, hK.cthickening, ?_, ?_⟩
  · exact (self_subset_thickening (by positivity) K).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  · exact (cthickening_mono (by linarith) K).trans hsub

theorem natCast_le_top (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem jetNormSq_clm_comp_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : RealFourSpace → X} {x : RealFourSpace} (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    jetNormSq k (fun y => L (f y)) x ≤ ‖L‖ ^ 2 * jetNormSq k f x := by
  unfold jetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := L.norm_iteratedFDeriv_comp_left hf (n := j) (natCast_le_top j)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem jetNormSq_neg {f : RealFourSpace → W} {x : RealFourSpace} (k : ℕ) : jetNormSq k (fun y => -f y) x = jetNormSq k f x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (fun y => -f y) = -f := rfl
  rw [this, iteratedFDeriv_neg_apply, norm_neg]

theorem jetNormLeOn_clm_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {P : RealFourSpace → X} {U K : Set RealFourSpace} (hU : IsOpen U) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ ∞ P U) {k : ℕ} {M : ℝ} (h : DeckPeriodicTubeSolutions.JetNormLeOn K k M P) :
    DeckPeriodicTubeSolutions.JetNormLeOn K k (‖L‖ * M) (fun y => L (P y)) := by
  intro x hx j hj
  have hc : ContDiffAt ℝ ∞ P x := hP.contDiffAt (hU.mem_nhds (hKU hx))
  exact (L.norm_iteratedFDeriv_comp_left hc (n := j) (natCast_le_top j)).trans
    (mul_le_mul_of_nonneg_left (h x hx j hj) (norm_nonneg _))

theorem jetNormLeOn_of_le_order {K : Set RealFourSpace} {k k' : ℕ} {M : ℝ} {P : RealFourSpace → W} (h : DeckPeriodicTubeSolutions.JetNormLeOn K k M P) (hk : k' ≤ k) :
    DeckPeriodicTubeSolutions.JetNormLeOn K k' M P := fun x hx j hj => h x hx j (hj.trans hk)

theorem integralJetNormSq_le_of_forall_jetNormSq_le [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : RealFourSpace → W'} {f : RealFourSpace → W} {k k' : ℕ} {C : ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (h : ∀ x ∈ K, jetNormSq k g x ≤ C * jetNormSq k' f x) : integralJetNormSq K k g ≤ C * integralJetNormSq K k' f := by
  unfold integralJetNormSq
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => NonlinearCompositionEstimate.jetNormSq_nonneg k g x)
    ((NonlinearCompositionEstimate.integrableOn_jetNormSq hK hU hKU k' hf).const_mul C) ?_
  exact (ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall h)

end GaugeExponentialExpansion
end MonopoleEquations
