import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.IteratedDerivativeSpaceTopology
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

instance instFiniteDimensionalContinuousMultilinearMap (j : ℕ) : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (A := ℝ) (R' := ℝ)
    (M₁ := fun _ : Fin j => RealFourSpace) (M₂ := W))
    ContinuousMultilinearMap.toMultilinearMap_injective

theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

abbrev IteratedDerivativeSpace (U : Set RealFourSpace) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  ∀ j : ℕ, C(U, ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W)

theorem continuousOn_iteratedFDeriv (U : Set RealFourSpace) (hU : IsOpen U) (f : RealFourSpace → W) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (natCast_le_top j) hU.uniqueDiffOn).congr
    (fun _ hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm)

def iteratedFDerivFamily (U : Set RealFourSpace) (hU : IsOpen U) (f : {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U}) : IteratedDerivativeSpace U W :=
  fun j => ⟨fun y => iteratedFDeriv ℝ j f.1 y.1,
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_iteratedFDeriv U hU f.1 f.2 j))⟩

@[simp] theorem iteratedFDerivFamily_apply (U : Set RealFourSpace) (hU : IsOpen U) (f : {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U})
    (j : ℕ) (y : U) : iteratedFDerivFamily U hU f j y = iteratedFDeriv ℝ j f.1 y.1 := rfl

theorem secondCountableTopology_iteratedDerivativeSpace (U : Set RealFourSpace) (hU : IsOpen U) : SecondCountableTopology (IteratedDerivativeSpace U W) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  infer_instance

end MonopoleEquations.IteratedDerivativeSpaceTopology
namespace MonopoleEquations
open IteratedDerivativeSpaceTopology in
theorem smoothConvergenceSecondCountable : SmoothConvergenceSecondCountable := by
  intro W _ _ _ U hU
  have := secondCountableTopology_iteratedDerivativeSpace (W := W) U hU
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨TopologicalSpace.induced (iteratedFDerivFamily U hU) inferInstance, ?_, ?_⟩
  · exact TopologicalSpace.secondCountableTopology_induced _ _ _
  intro ι l f g hfg
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at hfg
  refine ⟨hU, g.2, ?_⟩
  intro x hx k
  obtain ⟨ε0, hε0, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hcb : closedBall x (ε0 / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε0)).trans hsub
  refine ⟨ε0 / 2, half_pos hε0, ?_⟩
  intro ε hε
  obtain ⟨K, hKdef⟩ : ∃ K : Set U, K = Subtype.val ⁻¹' closedBall x (ε0 / 2) := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef, Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hcb]
    exact isCompact_closedBall x _
  have hj : ∀ j, ∀ᶠ n in l, ∀ y ∈ K, dist (iteratedFDerivFamily U hU g j y) (iteratedFDerivFamily U hU (f n) j y) < ε := by
    intro j
    have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hfg j)) K hK
    exact Metric.tendstoUniformlyOn_iff.1 hu ε hε
  have hall : ∀ᶠ n in l, ∀ j ∈ Finset.range (k + 1), ∀ y ∈ K,
      dist (iteratedFDerivFamily U hU g j y) (iteratedFDerivFamily U hU (f n) j y) < ε :=
    (eventually_all_finset _).2 fun j _ => hj j
  filter_upwards [hall] with n hn
  refine ⟨(f n).2.mono (ball_subset_closedBall.trans hcb), fun j hjk y hy => ?_⟩
  have h2 : y ∈ closedBall x (ε0 / 2) := ball_subset_closedBall hy
  have h3 : y ∈ U := hcb h2
  have hyK : (⟨y, h3⟩ : U) ∈ K := by
    rw [hKdef]; exact h2
  have h1 : dist (iteratedFDerivFamily U hU g j ⟨y, h3⟩) (iteratedFDerivFamily U hU (f n) j ⟨y, h3⟩) < ε :=
    hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)) _ hyK
  rw [iteratedFDerivFamily_apply, iteratedFDerivFamily_apply, dist_comm, dist_eq_norm] at h1
  exact h1.le
instance instFactSmoothConvergenceSecondCountable : Fact SmoothConvergenceSecondCountable := ⟨smoothConvergenceSecondCountable⟩
end MonopoleEquations
