import MonopoleEquations.NeckSplicingLimits.CovariantDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearJetEstimates

structure LinearEstimateData (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] where
  frame : Frame
  region : Set RealFourSpace
  neighborhood : Set RealFourSpace
  zerothOrderTerm : RealFourSpace → W →L[ℝ] W'
  inhomogeneity : RealFourSpace → W'
  solution : RealFourSpace → W

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

structure LinearEstimateData.IsSmoothBoundedSolution (γ : Fin 4 → W →L[ℝ] W') (K : ℕ → ℝ) (D : LinearEstimateData W W') : Prop where
  frame_isSmoothOn : D.frame.IsSmoothOn D.neighborhood
  isOpen_domain : IsOpen D.region
  domain_subset : D.region ⊆ D.neighborhood
  contDiffOn_zerothOrderTerm : ContDiffOn ℝ ∞ D.zerothOrderTerm D.neighborhood
  contDiffOn_inhomogeneity : ContDiffOn ℝ ∞ D.inhomogeneity D.neighborhood
  contDiffOn_solution : ContDiffOn ℝ ∞ D.solution D.region
  frameBoundedOn_and_norm_iteratedFDeriv_le : ∀ k, FrameBoundedOn D.frame D.region k (K k) ∧ ∀ x ∈ D.region,
    ‖iteratedFDeriv ℝ k D.zerothOrderTerm x‖ ≤ K k ∧ ‖iteratedFDeriv ℝ k D.inhomogeneity x‖ ≤ K k
  firstOrderOperator_eq : ∀ x ∈ D.region, firstOrderOperatorWithPotential D.frame γ D.zerothOrderTerm D.solution x = D.inhomogeneity x

theorem LinearEstimateData.IsSmoothBoundedSolution.frame_isSmoothOn_region {γ : Fin 4 → W →L[ℝ] W'} {K : ℕ → ℝ} {D : LinearEstimateData W W'} (hD : D.IsSmoothBoundedSolution γ K) :
    D.frame.IsSmoothOn D.region :=
  ⟨hD.isOpen_domain, hD.frame_isSmoothOn.contDiffOn.mono hD.domain_subset, fun x hx => hD.frame_isSmoothOn.isInvertible x (hD.domain_subset hx)⟩

theorem exists_bound_iteratedCovariantDerivAlong_coeffs (hc : CovariantCoordinateBounds) (hub : UniformContDiffBoundClosure) [FiniteDimensional ℝ W] (γ : Fin 4 → W →L[ℝ] W')
    (K : ℕ → ℝ) : ∃ κ' : ℕ → ℝ, Monotone κ' ∧ (∀ d, 1 ≤ κ' d) ∧ ∀ D : LinearEstimateData W W', D.IsSmoothBoundedSolution γ K →
      (∀ i j m, ContDiffOn ℝ ∞ (D.frame.structureCoeff i j m) D.region) ∧
      ∀ d (I : List (Fin 4)), I.length ≤ d + 1 → ∀ x ∈ D.region,
        (∀ i j m, ‖iteratedCovariantDerivAlong D.frame (0 : Connection ℝ) I (D.frame.structureCoeff i j m) x‖ ≤ κ' d) ∧
        ‖iteratedCovariantDerivAlong D.frame (0 : Connection W') I D.inhomogeneity x‖ ≤ κ' d ∧
        ∀ α, ‖iteratedCovariantDerivAlong D.frame (0 : Connection W') I (fun y => D.zerothOrderTerm y (stdOrthonormalBasis ℝ W α)) x‖ ≤ κ' d := by
  let ι := {D : LinearEstimateData W W' // D.IsSmoothBoundedSolution γ K}
  let S : ι → Set RealFourSpace := fun n => n.1.region
  let e : ι → Frame := fun n => n.1.frame
  have hF : UniformlyBoundedFrames ⊤ S e := fun k => ⟨K k, Filter.eventually_top.2 fun n => ⟨n.2.frame_isSmoothOn_region, (n.2.frameBoundedOn_and_norm_iteratedFDeriv_le k).1⟩⟩
  have hbound := hc ι ℝ ⊤ S e hF
  have hcub : ∀ i j m k, UniformContDiffBound ⊤ S k (fun n => (e n).structureCoeff i j m) := fun i j m k => (hbound.1 k).2.2 i j m
  have hhub : ∀ k, UniformContDiffBound ⊤ S k (fun n => n.1.inhomogeneity) :=
    uniformContDiffBound_of_iteratedFDeriv_le S _ K (fun n => n.2.isOpen_domain) (fun n => n.2.contDiffOn_inhomogeneity.mono n.2.domain_subset)
      (fun n k x hx => ((n.2.frameBoundedOn_and_norm_iteratedFDeriv_le k).2 x hx).2)
  have hbub : ∀ k, UniformContDiffBound ⊤ S k (fun n => n.1.zerothOrderTerm) :=
    uniformContDiffBound_of_iteratedFDeriv_le S _ K (fun n => n.2.isOpen_domain) (fun n => n.2.contDiffOn_zerothOrderTerm.mono n.2.domain_subset)
      (fun n k x hx => ((n.2.frameBoundedOn_and_norm_iteratedFDeriv_le k).2 x hx).1)
  have hbeub : ∀ α k, UniformContDiffBound ⊤ S k (fun n y => n.1.zerothOrderTerm y (stdOrthonormalBasis ℝ W α)) := fun α k => by
    have := (hub ι RealFourSpace (W →L[ℝ] W') W' W' ⊤ S).2.2.2.1 k
      (ContinuousLinearMap.apply ℝ W' (stdOrthonormalBasis ℝ W α)) (fun n => n.1.zerothOrderTerm) (hbub k)
    simpa using this
  have hMc := fun d => exists_le_of_forall_exists_le S
    (fun I (a : Fin 4 × Fin 4 × Fin 4) n x => ‖iteratedCovariantDerivAlong (e n) (0 : Connection ℝ) I ((e n).structureCoeff a.1 a.2.1 a.2.2) x‖)
    (fun I a => exists_norm_iteratedCovariantDerivAlong_zero_le hc hF _ (hcub a.1 a.2.1 a.2.2) I) d
  have hMh := fun d => exists_le_of_forall_exists_le S
    (fun I (_ : Unit) n x => ‖iteratedCovariantDerivAlong (e n) (0 : Connection W') I (n.1.inhomogeneity) x‖)
    (fun I _ => exists_norm_iteratedCovariantDerivAlong_zero_le hc hF _ hhub I) d
  have hMβ := fun d => exists_le_of_forall_exists_le S
    (fun I (α : Fin (Module.finrank ℝ W)) n x =>
      ‖iteratedCovariantDerivAlong (e n) (0 : Connection W') I (fun y => n.1.zerothOrderTerm y (stdOrthonormalBasis ℝ W α)) x‖)
    (fun I α => exists_norm_iteratedCovariantDerivAlong_zero_le hc hF _ (hbeub α) I) d
  choose Mc hMc using hMc
  choose Mh hMh using hMh
  choose Mβ hMβ using hMβ
  refine ⟨fun d => 1 + ∑ d' ∈ Finset.range (d + 2), (|Mc d'| + |Mh d'| + |Mβ d'|), ?_, ?_, ?_⟩
  · intro a b hab
    have hs : Finset.range (a + 2) ⊆ Finset.range (b + 2) := by
      intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hs
      (f := fun d' => |Mc d'| + |Mh d'| + |Mβ d'|) (fun _ _ _ => by positivity)
    simp only
    linarith
  · intro d
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  · intro D hD
    refine ⟨fun i j m => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hcub i j m 0
      exact ((Filter.eventually_top.1 hC) ⟨D, hD⟩).2.1
    intro d I hI x hx
    have key : |Mc (d + 1)| + |Mh (d + 1)| + |Mβ (d + 1)| ≤
        1 + ∑ d' ∈ Finset.range (d + 2), (|Mc d'| + |Mh d'| + |Mβ d'|) := by
      have := Finset.single_le_sum (f := fun d' => |Mc d'| + |Mh d'| + |Mβ d'|)
        (fun _ _ => by positivity) (Finset.mem_range.2 (show d + 1 < d + 2 by omega))
      linarith
    refine ⟨fun i j m => (hMc (d + 1) ⟨D, hD⟩ I hI (i, j, m) x hx).trans ?_,
      (hMh (d + 1) ⟨D, hD⟩ I hI () x hx).trans ?_, fun α => (hMβ (d + 1) ⟨D, hD⟩ I hI α x hx).trans ?_⟩
    · have := le_abs_self (Mc (d + 1))
      have := abs_nonneg (Mh (d + 1)); have := abs_nonneg (Mβ (d + 1))
      linarith
    · have := le_abs_self (Mh (d + 1))
      have := abs_nonneg (Mc (d + 1)); have := abs_nonneg (Mβ (d + 1))
      linarith
    · have := le_abs_self (Mβ (d + 1))
      have := abs_nonneg (Mh (d + 1)); have := abs_nonneg (Mc (d + 1))
      linarith
end

end LinearJetEstimates
end MonopoleEquations
