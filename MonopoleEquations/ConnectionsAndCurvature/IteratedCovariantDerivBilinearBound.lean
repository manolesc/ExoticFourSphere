import MonopoleEquations.ConnectionsAndCurvature.BilinearTensorCovariantDeriv
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivBilinear

def IteratedCovariantDerivBilinearBound (k : ℕ) : Prop := ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W'']
    [InnerProductSpace ℝ W''] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} {u : RealFourSpace → W} {v : RealFourSpace → W'}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Γ' U → IsParallelBilinear U Γ Γ' Γ'' β → ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
    (∀ j ≤ k, ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor e Γ'' j (fun y => β (u y) (v y))) U) ∧ ∀ x ∈ U,
    ‖iteratedCovariantDerivTensor e Γ'' k (fun y => β (u y) (v y)) x‖ ≤
        2 ^ k * ‖β‖ * ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ j u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - j) v x‖ ∧
      ‖iteratedCovariantDerivTensor e Γ'' k (fun y => β (u y) (v y)) x - iteratedTensorMap k 1 (β (u x)) (iteratedCovariantDerivTensor e Γ' k v x)‖ ≤
        2 ^ k * ‖β‖ * ∑ j ∈ Finset.range k, ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - 1 - j) v x‖

theorem iteratedCovariantDerivBilinearBound_zero : IteratedCovariantDerivBilinearBound 0 := by
  intro W W' W'' _ _ _ _ _ _ e U Γ Γ' Γ'' β u v he hΓ hΓ' hβ hu hv
  refine ⟨fun j hj => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · obtain rfl : j = 0 := by omega
    exact contDiffOn_toLp fun _ => contDiffOn_bilinear_apply β hu hv
  · simp only [norm_iteratedCovariantDeriv_zero, pow_zero, one_mul, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero]
    exact (β.le_opNorm₂ _ _).trans (le_of_eq (by ring))
  · have : iteratedCovariantDerivTensor e Γ'' 0 (fun y => β (u y) (v y)) x - iteratedTensorMap 0 1 (β (u x)) (iteratedCovariantDerivTensor e Γ' 0 v x) = 0 :=
      PiLp.ext fun I => by rw [PiLp.sub_apply, iteratedTensorMap_one_apply]; simp
    rw [this]; simp

theorem iteratedCovariantDerivBilinearBound_succ (hT : CotangentTensorPowRebracketing) (hP : ParallelMapProperties) (k : ℕ) (ih : IteratedCovariantDerivBilinearBound k) : IteratedCovariantDerivBilinearBound (k + 1) := by
  intro W W' W'' _ _ _ _ _ _ e U Γ Γ' Γ'' β u v he hΓ hΓ' hβ hu hv
  have hU := he.isOpen
  have hcu := contDiffOn_covariantDeriv he hΓ hu
  have hcv := contDiffOn_covariantDeriv he hΓ' hv
  have I0 := ih he hΓ hΓ' hβ hu hv
  have I1 := ih he (contDiffOn_cotangentTensor he hΓ) hΓ' (isParallelBilinear_bilinTensorLeft (e := e) hβ) hcu hv
  have I2 := ih he hΓ (contDiffOn_cotangentTensor he hΓ') (isParallelBilinear_bilinTensorRight (e := e) hβ) hu hcv
  have hsr := cotangentTensorPowSnoc_iteratedCovariantDerivTensor_succ hT hP hU k (f := fun y => β (u y) (v y))
    fun j hj y hy => differentiableAt_of_contDiffOn hU (I0.1 j hj) hy
  have hmain : ∀ x ∈ U, cotangentTensorPowSnoc W'' k (iteratedCovariantDerivTensor e Γ'' (k + 1) (fun y => β (u y) (v y)) x) =
      iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y)) x +
        iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorRight β (u y) (covariantDeriv e Γ' v y)) x := by
    intro x hx
    have hev : covariantDeriv e Γ'' (fun y => β (u y) (v y)) =ᶠ[𝓝 x]
        fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y) + bilinTensorRight β (u y) (covariantDeriv e Γ' v y) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
        covariantDeriv_bilinear_eq hβ hy (differentiableAt_of_contDiffOn hU hu hy) (differentiableAt_of_contDiffOn hU hv hy)
    rw [hsr x hx, (iteratedCovariantDeriv_congr hev k).eq_of_nhds]
    exact iteratedCovariantDerivTensor_add hU k (fun j hj y hy => differentiableAt_of_contDiffOn hU (I1.1 j (by omega)) hy)
      (fun j hj y hy => differentiableAt_of_contDiffOn hU (I2.1 j (by omega)) hy) x hx
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact I0.1 j (by omega)
    · obtain rfl : j = k + 1 := by omega
      refine ((tensorPowSnocSymm W'' k).contDiff.comp_contDiffOn
        ((I1.1 k le_rfl).add (I2.1 k le_rfl))).congr ?_
      intro y hy
      simp only [Function.comp_apply]
      rw [← hmain y hy, tensorPowSnocSymm_cotangentTensorPowSnoc]
  · have hn : ∀ w : CotangentTensorPow (k + 1) W'', ‖cotangentTensorPowSnoc W'' k w‖ = ‖w‖ := (hT.norm_eq_and_surjective (W := W'') k 0).2.1
    have hnu : ∀ j, ‖iteratedCovariantDerivTensor e (Γ.cotangentTensor e) j (covariantDeriv e Γ u) x‖ = ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ := fun j => by
      rw [← (hT.iteratedCovariantDeriv_snoc_and_append he hΓ hu x hx j 0).1, (hT.norm_eq_and_surjective (W := W) j 0).2.1]
    have hnv : ∀ j, ‖iteratedCovariantDerivTensor e (Γ'.cotangentTensor e) j (covariantDeriv e Γ' v) x‖ = ‖iteratedCovariantDerivTensor e Γ' (j + 1) v x‖ := fun j => by
      rw [← (hT.iteratedCovariantDeriv_snoc_and_append he hΓ' hv x hx j 0).1, (hT.norm_eq_and_surjective (W := W') j 0).2.1]
    obtain ⟨h11, h12⟩ := I1.2 x hx
    obtain ⟨h21, h22⟩ := I2.2 x hx
    simp only [hnu] at h11 h12
    simp only [hnv] at h21 h22
    have ha : ∀ j, 0 ≤ ‖iteratedCovariantDerivTensor e Γ j u x‖ := fun _ => norm_nonneg _
    have hb : ∀ j, 0 ≤ ‖iteratedCovariantDerivTensor e Γ' j v x‖ := fun _ => norm_nonneg _
    have sA := sum_shift_left_mul_le_convolution_succ (fun j => ‖iteratedCovariantDerivTensor e Γ j u x‖) (fun j => ‖iteratedCovariantDerivTensor e Γ' j v x‖) ha hb k
    have sB := sum_mul_shift_right_le_convolution_succ (fun j => ‖iteratedCovariantDerivTensor e Γ j u x‖) (fun j => ‖iteratedCovariantDerivTensor e Γ' j v x‖) ha hb k
    have sC := sum_shift_left_mul_le_shift_left_range_succ (fun j => ‖iteratedCovariantDerivTensor e Γ j u x‖) (fun j => ‖iteratedCovariantDerivTensor e Γ' j v x‖) ha hb k
    have hb1 := norm_bilinTensorLeft_le β
    have hb2 := norm_bilinTensorRight_le β
    have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
    refine ⟨?_, ?_⟩
    · rw [← hn, hmain x hx]
      have e1 : ‖iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y)) x‖ ≤ 2 ^ k * ‖β‖ *
          ∑ j ∈ Finset.range (k + 1 + 1), ‖iteratedCovariantDerivTensor e Γ j u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k + 1 - j) v x‖ := by
        refine h11.trans ?_
        gcongr
      have e2 : ‖iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorRight β (u y) (covariantDeriv e Γ' v y)) x‖ ≤ 2 ^ k * ‖β‖ *
          ∑ j ∈ Finset.range (k + 1 + 1), ‖iteratedCovariantDerivTensor e Γ j u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k + 1 - j) v x‖ := by
        refine h21.trans ?_
        gcongr
      have := norm_add_le (iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y)) x)
        (iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorRight β (u y) (covariantDeriv e Γ' v y)) x)
      rw [pow_succ]
      linarith
    · rw [← hn, map_sub, hmain x hx, cotangentTensorPowSnoc_iteratedTensorMap, cotangentTensorMap_one_eq_bilinTensorRight, (hT.iteratedCovariantDeriv_snoc_and_append he hΓ' hv x hx k 0).1,
        add_sub_assoc]
      have hT : ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k + 1 - 1 - j) v x‖ =
          ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - j) v x‖ := rfl
      rw [hT] at sC ⊢
      have e1 : ‖iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y)) x‖ ≤ 2 ^ k * ‖β‖ *
          ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - j) v x‖ := by
        refine h11.trans ?_
        gcongr
      have e2 : ‖iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorRight β (u y) (covariantDeriv e Γ' v y)) x -
          iteratedTensorMap k 1 (bilinTensorRight β (u x)) (iteratedCovariantDerivTensor e (Γ'.cotangentTensor e) k (covariantDeriv e Γ' v) x)‖ ≤ 2 ^ k * ‖β‖ *
          ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - j) v x‖ := by
        refine h22.trans ?_
        gcongr
      have := norm_add_le (iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y)) x)
        (iteratedCovariantDerivTensor e (Γ''.cotangentTensor e) k (fun y => bilinTensorRight β (u y) (covariantDeriv e Γ' v y)) x -
          iteratedTensorMap k 1 (bilinTensorRight β (u x)) (iteratedCovariantDerivTensor e (Γ'.cotangentTensor e) k (covariantDeriv e Γ' v) x))
      rw [pow_succ]
      linarith

theorem forall_iteratedCovariantDerivBilinearBound (hT : CotangentTensorPowRebracketing) (hP : ParallelMapProperties) : ∀ k, IteratedCovariantDerivBilinearBound k
  | 0 => iteratedCovariantDerivBilinearBound_zero
  | k + 1 => iteratedCovariantDerivBilinearBound_succ hT hP k (forall_iteratedCovariantDerivBilinearBound hT hP k)

end CovariantDerivBilinear
end MonopoleEquations
