import MonopoleEquations.NeckSplicingLimits.LinearEstimateData
import MonopoleEquations.NeckSplicingLimits.SumCovariantDerivSqIdentity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearJetEstimates

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def jetBoundedFamily (γ : Fin 4 → W →L[ℝ] W') (K : ℕ → ℝ) (κ' : ℕ → ℝ) (hm : Monotone κ')
    (h1 : ∀ d, 1 ≤ κ' d) : FramedScaleFamily {D : LinearEstimateData W W' // D.IsSmoothBoundedSolution γ K} where
  domain n := n.1.region
  frame n := n.1.frame
  jetBound n d x t := κ' d ≤ t ∧ JetsBoundedByScale n.1.frame (0 : Connection W) n.1.solution 2 d x t
  frame_isSmoothOn n := n.2.frame_isSmoothOn_region
  jetBound_of_succ _ d _ _ h := ⟨(hm (Nat.le_succ d)).trans h.1, fun I hI => h.2 I (by omega)⟩
  nonneg_of_jetBound _ d _ _ h := (zero_le_one.trans (h1 d)).trans h.1
end

theorem hasWeight_zero {ι X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (F : FramedScaleFamily ι)
    (w d : ℕ) : F.HasWeight (fun _ => (0 : Connection X)) (fun _ _ => (0 : X)) w d where
  contDiffOn_connection _ := contDiffOn_const
  contDiffOn_section _ := contDiffOn_const
  norm_iteratedCovariantDeriv_le _ := ⟨0, fun n x _ t _ I _ => by simp [iteratedCovariantDerivAlong_zero_const_zero]⟩

theorem jetDensityInequalities_mono {C : ℕ → ℝ → ℝ} {N : ℕ} {e : Frame} {S : Set RealFourSpace} {κ κ₂ : ℝ}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityInequalities C N e S κ j) (hk : κ ≤ κ₂) : JetDensityInequalities C N e S κ₂ j :=
  { h with
    scale_nonneg := h.scale_nonneg.trans hk
    le_frameSumSecondDeriv := fun k hk' ε hε x hx t ht hl => h.le_frameSumSecondDeriv k hk' ε hε x hx t (hk.trans ht) hl }

end LinearJetEstimates

open LinearJetEstimates in
theorem linearSolutionJetDensityInequalities_holds [Fact WeightedSectionJetInequalities] [Fact FirstOrderSystemSumCovariantDerivSqHasWeight] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact CovariantDerivCommutatorIdentities]
    [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] : LinearSolutionJetDensityInequalities := by
  intro W _ _ _ W' _ _ _ γ K hγ
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  haveI : CompleteSpace W' := FiniteDimensional.complete ℝ W'
  obtain ⟨κ', hm, h1, hbd⟩ := exists_bound_iteratedCovariantDerivAlong_coeffs (Fact.out : CovariantCoordinateBounds) (Fact.out : UniformContDiffBoundClosure) γ K
  let ι := {D : LinearEstimateData W W' // D.IsSmoothBoundedSolution γ K}
  let F := jetBoundedFamily γ K κ' hm h1
  let ε := stdOrthonormalBasis ℝ W
  let γs : Fin 4 → W' →L[ℝ] W := fun i => ContinuousLinearMap.adjoint (γ i)
  have hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1 := by
    intro i j k
    refine ⟨fun _ => contDiffOn_const, fun n => (hbd n.1 n.2).1 i j k, fun m => ⟨1, ?_⟩⟩
    intro n x hx t ht I hI
    have ht1 : 1 ≤ t := (h1 _).trans ht.1
    calc _ ≤ κ' (1 + m) := ((hbd n.1 n.2).2 (1 + m) I (by omega) x hx).1 i j k
      _ ≤ t := ht.1
      _ ≤ t ^ (1 + m) := le_self_pow₀ ht1 (by omega)
      _ = 1 * t ^ (1 + m) := (one_mul _).symm
  have hu : F.HasWeight (fun _ => (0 : Connection W)) (fun n => n.1.solution) 2 2 := by
    refine ⟨fun _ => contDiffOn_const, fun n => n.2.contDiffOn_solution, fun m => ⟨1, ?_⟩⟩
    intro n x hx t ht I hI
    calc _ ≤ t ^ (I.length + 2) := ht.2 I (by omega)
      _ = 1 * t ^ (2 + m) := by rw [hI, add_comm, one_mul]
  have hh : F.HasWeight (fun _ => (0 : Connection W')) (fun n => n.1.inhomogeneity) 3 2 := by
    refine ⟨fun _ => contDiffOn_const, fun n => n.2.contDiffOn_inhomogeneity.mono n.2.domain_subset, fun m => ⟨1, ?_⟩⟩
    intro n x hx t ht I hI
    have ht1 : 1 ≤ t := (h1 _).trans ht.1
    calc _ ≤ κ' (2 + m) := ((hbd n.1 n.2).2 (2 + m) I (by omega) x hx).2.1
      _ ≤ t := ht.1
      _ ≤ t ^ (3 + m) := le_self_pow₀ ht1 (by omega)
      _ = 1 * t ^ (3 + m) := (one_mul _).symm
  have hbe : ∀ α, F.HasWeight (fun _ => (0 : Connection W')) (fun n y => n.1.zerothOrderTerm y (ε α)) 1 2 := by
    intro α
    refine ⟨fun _ => contDiffOn_const, fun n => (n.2.contDiffOn_zerothOrderTerm.mono n.2.domain_subset).clm_apply contDiffOn_const,
      fun m => ⟨1, ?_⟩⟩
    intro n x hx t ht I hI
    have ht1 : 1 ≤ t := (h1 _).trans ht.1
    calc _ ≤ κ' (2 + m) := ((hbd n.1 n.2).2 (2 + m) I (by omega) x hx).2.2 α
      _ ≤ t := ht.1
      _ ≤ t ^ (1 + m) := le_self_pow₀ ht1 (by omega)
      _ = 1 * t ^ (1 + m) := (one_mul _).symm
  let Bα : Fin (Module.finrank ℝ W) → W →L[ℝ] W' →L[ℝ] W' := fun α =>
    -((ContinuousLinearMap.lsmul ℝ ℝ).comp (innerSL ℝ (ε α)))
  have hmul : ∀ α, F.HasWeight (fun _ => (0 : Connection W')) (fun n x => Bα α (n.1.solution x) (n.1.zerothOrderTerm x (ε α))) 3 2 :=
    fun α => (Fact.out : HasWeightBilinearRule) ι W W' W' F (fun _ => 0) (fun _ => 0) (fun _ => 0) (Bα α)
      (fun _ => contDiffOn_const) (by intro n x i u v; simp) _ _ 2 1 2 hu (hbe α)
  have hWL := (Fact.out : HasWeightLinearityRules) ι W' W' F (fun _ => (0 : Connection W')) (fun _ => (0 : Connection W'))
  have hsum := hWL.2.2.2.1 (Fin (Module.finrank ℝ W)) Finset.univ
    (fun α n x => Bα α (n.1.solution x) (n.1.zerothOrderTerm x (ε α))) 3 2 (fun _ => contDiffOn_const) (fun α _ => hmul α)
  have hadd := hWL.2.2.1 _ _ 3 2 hh hsum
  have hdir : F.HasWeight (fun _ => (0 : Connection W')) (fun n => covariantFirstOrderOperator (F.frame n) (0 : Connection W) γ n.1.solution) 3 2 := by
    refine hWL.1 _ _ 3 2 hadd fun n x hx => ?_
    have heq := n.2.firstOrderOperator_eq x hx
    simp only [firstOrderOperatorWithPotential] at heq
    have hr : ∑ α, Bα α (n.1.solution x) (n.1.zerothOrderTerm x (ε α)) = -(n.1.zerothOrderTerm x (n.1.solution x)) := by
      conv_rhs => rw [← ε.sum_repr' (n.1.solution x)]
      simp [Bα, map_sum, map_smul, Finset.sum_neg_distrib]
    show covariantFirstOrderOperator n.1.frame (0 : Connection W) γ n.1.solution x = n.1.inhomogeneity x + ∑ α, Bα α (n.1.solution x) (n.1.zerothOrderTerm x (ε α))
    rw [hr, ← heq]
    simp only [covariantFirstOrderOperator, covariantDerivAlong_zero]
    abel
  have hcl : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0 :=
    isAnticommutingSymbol_adjoint_add γ hγ
  have hlap : F.HasWeight (fun _ => (0 : Connection W)) (fun n => sumCovariantDerivSq (F.frame n) (0 : Connection W) n.1.solution) 4 3 :=
    ((Fact.out : FirstOrderSystemSumCovariantDerivSqHasWeight) ι ℝ W W' F (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
      (fun _ _ _ _ => 0) γ γs (by intros; simp) (by intros; simp [curvature_zero])
      (fun _ _ => hasWeight_zero F 2 2) hc hcl (by intros; simp) (fun n => n.1.solution) 2 (by norm_num) hu).1 hdir
  obtain ⟨C, hC⟩ := (Fact.out : WeightedSectionJetInequalities) ι ℝ W F (fun _ => 0) (fun _ => 0) 0 (fun _ _ _ _ => 0)
    (fun n => n.1.solution) (fun _ d _ t => κ' d ≤ t) (by intros; simp) (by intros; simp [curvature_zero])
    (fun _ _ => hasWeight_zero F 2 2) hc (fun _ => ⟨contDiffOn_const, fun _ _ _ _ _ => by simp⟩) hu hlap
    (fun _ _ _ _ _ _ hd ht hB => (hm hd).trans (hB.trans ht)) (fun _ _ _ _ _ hB hJ => ⟨hB, hJ⟩)
  let G : ℝ := 1 + ∑ i, ‖γ i‖ + ∑ i, ‖γs i‖
  let M : ℝ := 1 + |K 0| + |K 1| + κ' 0
  refine ⟨C, fun N => max (κ' (N + 3)) (36 * G ^ 2 * M ^ 2), ?_⟩
  intro e U O b h u he hU hUO hb hh hu' hbdK heq
  let D : LinearEstimateData W W' := ⟨e, U, O, b, h, u⟩
  have hD : D.IsSmoothBoundedSolution γ K := ⟨he, hU, hUO, hb, hh, hu', hbdK, heq⟩
  refine ⟨fun N => ?_, fun x hx => ?_⟩
  · have := hC ⟨D, hD⟩ N U (κ' (N + 3)) hU subset_rfl (by linarith [h1 (N + 3)]) (fun _ _ => le_rfl)
    exact jetDensityInequalities_mono this (le_max_left _ _)
  · have hG : 1 ≤ G := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (γ i))
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (γs i))
      simp only [G]; linarith
    have hM : 1 ≤ M := by
      have := abs_nonneg (K 0); have := abs_nonneg (K 1); have := h1 0
      simp only [M]; linarith
    have hγG : ∀ i, ‖γ i‖ ≤ G := by
      intro i
      have := Finset.single_le_sum (f := fun i => ‖γ i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (γs i))
      simp only [G]; linarith
    have hγsG : ∀ i, ‖γs i‖ ≤ G := by
      intro i
      have := Finset.single_le_sum (f := fun i => ‖γs i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (γ i))
      simp only [G]; linarith
    have hK0 : |K 0| ≤ M := by
      have := abs_nonneg (K 1); have := h1 0; simp only [M]; linarith
    have hK1 : |K 1| ≤ M := by
      have := abs_nonneg (K 0); have := h1 0; simp only [M]; linarith
    have hM0 : 0 ≤ M := by linarith
    have hvec : ∀ j, ‖e.basisVector j x‖ ≤ M := by
      intro j
      have h0 := ((hbdK 0).1 x hx).2 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h0
      calc ‖e.basisVector j x‖ ≤ ‖e x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (e x).le_opNorm _
        _ = ‖e x‖ := by simp
        _ ≤ M := h0.trans ((le_abs_self _).trans hK0)
    have hbx : ‖b x‖ ≤ M := by
      have h0 := ((hbdK 0).2 x hx).1
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans ((le_abs_self _).trans hK0)
    have hdb : ∀ j, ‖fderiv ℝ b x (e.basisVector j x)‖ ≤ M * M := by
      intro j
      have h0 := ((hbdK 1).2 x hx).1
      rw [norm_iteratedFDeriv_one] at h0
      exact ((fderiv ℝ b x).le_opNorm _).trans
        (mul_le_mul (h0.trans ((le_abs_self _).trans hK1)) (hvec j) (norm_nonneg _) hM0)
    have hdh : ∀ j, ‖e.directionalDeriv j h x‖ ≤ M * M := by
      intro j
      have h0 := ((hbdK 1).2 x hx).2
      rw [norm_iteratedFDeriv_one] at h0
      exact ((fderiv ℝ h x).le_opNorm _).trans
        (mul_le_mul (h0.trans ((le_abs_self _).trans hK1)) (hvec j) (norm_nonneg _) hM0)
    have hdu : ∀ k, ‖e.directionalDeriv k u x‖ ≤ √(iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x) := by
      intro k
      have hsq : ‖e.directionalDeriv k u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x := by
        have := Finset.single_le_sum
          (f := fun I : Fin 1 → Fin 4 => ‖iteratedCovariantDerivAlong e (0 : Connection W) (List.ofFn I) u x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => k))
        simpa [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong, covariantDerivAlong_zero] using this
      simpa using Real.abs_le_sqrt hsq
    have hcM : ∀ i j k, |e.structureCoeff i j k x| ≤ M := by
      intro i j k
      have := ((hbd D hD).2 0 [] (by simp) x hx).1 i j k
      simp only [iteratedCovariantDerivAlong, Real.norm_eq_abs] at this
      have := abs_nonneg (K 0); have := abs_nonneg (K 1)
      simp only [M]; linarith
    rw [sumCovariantDerivSq_eq_of_firstOrderOperator_eq (Fact.out : CovariantDerivCommutatorIdentities) γ γs hcl e U O b h u hD.frame_isSmoothOn_region hUO he.isOpen hb hh hu' heq x hx]
    refine (norm_sumCovariantDerivSq_rhs_le γ γs G M (√(iteratedCovariantDerivNormSq e (0 : Connection W) 1 u x)) (u x) (fun j => e.directionalDeriv j h x)
      (fun j => fderiv ℝ b x (e.basisVector j x)) (b x) (fun j => e.directionalDeriv j u x) (fun j i k => e.structureCoeff j i k x)
      hG hM (Real.sqrt_nonneg _) hγG hγsG hdh hdb hbx hdu (fun i j k => hcM i j k)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

instance instFactLinearizedJetInequalities
    [Fact WeightedSectionJetInequalities] [Fact FirstOrderSystemSumCovariantDerivSqHasWeight] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact CovariantDerivCommutatorIdentities]
    [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] : Fact LinearSolutionJetDensityInequalities := ⟨linearSolutionJetDensityInequalities_holds⟩

end MonopoleEquations
