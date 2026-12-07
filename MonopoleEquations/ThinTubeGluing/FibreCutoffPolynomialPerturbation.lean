import MonopoleEquations.ThinTubeGluing.RotatedNonlinearityCompactSupport
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RotatedNonlinearity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem eval_zero (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]

theorem norm_positiveAction_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ := by
  obtain ⟨h1, -, h3⟩ := mem_unitary_spinGaugeMonoid_iff.1 hk
  show ‖bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v)‖ = ‖v‖
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 (Unitary.mem_iff.1 h1).1, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction h3]

theorem positiveAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) v = v := by
  show bifundamentalDoubletFirstRep.quaternionMul (1 : ℍ) (bifundamentalDoubletFirstRep.groupAction (1 : GaugeAmbientAlgebra 2 2) v) = v
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl

theorem admissiblePerturbation_smul_add {R₁ R₂ : ℝ} {N N' : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (hN' : AnnularEquivariantPerturbation R₁ R₂ N') (c : ℝ) :
    AnnularEquivariantPerturbation R₁ R₂ (c • N + N') where
  contDiff := by
    show ContDiff ℝ ∞ (fun p : ℂ × MatterSpace => c • N p.1 p.2 + N' p.1 p.2)
    exact (hN.contDiff.const_smul c).add hN'.contDiff
  eq_zero_of_outside_annulus z v h := by
    show c • N z v + N' z v = 0
    rw [hN.eq_zero_of_outside_annulus z v h, hN'.eq_zero_of_outside_annulus z v h, smul_zero, add_zero]
  map_groupAction z g hg v := by
    show c • N z _ + N' z _ = equationSymmetryAction _ (c • N z v + N' z v)
    rw [hN.map_groupAction z g hg, hN'.map_groupAction z g hg, map_add, map_smul]
  map_negationLift z v := by
    show c • N z _ + N' z _ = equationSymmetryAction _ (c • N (-z) v + N' (-z) v)
    rw [hN.map_negationLift, hN'.map_negationLift, map_add, map_smul]

theorem rhsFromZetaFrame_smul_add (N N' : ℂ → MatterSpace → EquationSpace) (c : ℝ) : rhsFromZetaFrame (c • N + N') = c • rhsFromZetaFrame N + rhsFromZetaFrame N' := by
  funext x v
  show equationSymmetryAction _ (c • N _ _ + N' _ _) = c • equationSymmetryAction _ (N _ _) + equationSymmetryAction _ (N' _ _)
  rw [map_add, map_smul]

theorem admissiblePerturbation_mono {R₁ R₂ R₁' R₂' : ℝ} {N : ℂ → MatterSpace → EquationSpace} (h1 : R₁' ≤ R₁) (h2 : R₂ ≤ R₂')
    (hN : AnnularEquivariantPerturbation R₁ R₂ N) : AnnularEquivariantPerturbation R₁' R₂' N :=
  ⟨hN.contDiff, fun z v h => hN.eq_zero_of_outside_annulus z v (by
    rcases h with h | h | h
    · exact Or.inl (h.trans h1)
    · exact Or.inr (Or.inl (h2.trans h))
    · exact Or.inr (Or.inr h)), hN.map_groupAction, hN.map_negationLift⟩

section
variable [hA : Fact FrameChangeActionProperties]

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem contDiff_fibreCutoffPolynomial {R₁ R₂ α : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ α e) :
    ContDiff ℝ ∞ (fun p : ℂ × MatterSpace => fibreCutoffPolynomial e p.1 p.2) := by
  show ContDiff ℝ ∞ (fun p : ℂ × MatterSpace => Real.smoothTransition (10 - ‖p.2‖ ^ 2) • (e p.1).eval p.2)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul
    (contDiff_eval.comp ((he.contDiff.comp contDiff_fst).prodMk contDiff_snd))

theorem admissiblePerturbation_fibreCutoffPolynomial {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) : AnnularEquivariantPerturbation R₁ R₂ (fibreCutoffPolynomial e) where
  contDiff := contDiff_fibreCutoffPolynomial he
  eq_zero_of_outside_annulus z v h := by
    unfold fibreCutoffPolynomial
    rcases h with h | h | h
    · rw [he.eq_zero_of_norm_le_or_ge z (Or.inl h), eval_zero, smul_zero]
    · rw [he.eq_zero_of_norm_le_or_ge z (Or.inr h), eval_zero, smul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg v]), zero_smul]
  map_groupAction z g hg v := by
    unfold fibreCutoffPolynomial
    have h1 : (e z).eval (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) ((e z).eval v) := by
      have := eval_conjugate_positiveAction (mk_one_one_mem_unitary hg) (e z) v
      rwa [he.isEquivariant z g hg, positiveAction_mk_one_one_eq_groupAction] at this
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg, h1, map_smul]
  map_negationLift z v := by
    unfold fibreCutoffPolynomial
    have hez : e z = (e (-z)).conjugate negationLift := by
      rw [conjugate_eq_conjugate_of_isEquivariant negationLift_mem_unitary (he.isEquivariant _)]
      have := he.eq_conj_rotation z
      rw [exp_neg_pi_mul_I, neg_one_mul] at this
      rw [this, negationLift_eq_rotationLift]; rfl
    have h1 : (e z).eval (bifundamentalDoubletFirstRep.positiveAction negationLift v) = equationSymmetryAction negationLift ((e (-z)).eval v) := by
      rw [hez]; exact eval_conjugate_positiveAction negationLift_mem_unitary _ v
    rw [norm_positiveAction_of_mem_unitary negationLift_mem_unitary, h1, map_smul]

theorem rhsFromZetaFrame_fibreCutoffPolynomial_eventuallyEq {e : ℂ → BoundedPolynomialMap} (x : RealFourSpace) (v : MatterSpace) (hv : ‖v‖ < 3) :
    rhsFromZetaFrame (fibreCutoffPolynomial e) x =ᶠ[𝓝 v] (polynomialToBranchedFrame e (planeComplexCoord x)).eval := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show v ∈ {w : MatterSpace | ‖w‖ < 3} from hv)]
    with w hw
  have hw' : ‖w‖ < 3 := hw
  show equationSymmetryAction (spinFrameChange (planeComplexCoord x)) (fibreCutoffPolynomial e (threeHalvesPow (planeComplexCoord x)) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) w)) = _
  unfold fibreCutoffPolynomial
  have hk : star (spinFrameChange (planeComplexCoord x)) = rotationLift (-(Complex.arg (planeComplexCoord x) / 2)) 1 := star_rotationLift_one _
  rw [hk, norm_positiveAction_rotationLift, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]), one_smul, ← hk]
  have hku : spinFrameChange (planeComplexCoord x) ∈ unitary (SpinGaugeMonoid 2 2) := rotationLift_one_mem_unitary _
  have := eval_conjugate_positiveAction hku (e (threeHalvesPow (planeComplexCoord x))) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) w)
  rw [← positiveAction_mul_apply, Unitary.mul_star_self_of_mem hku, positiveAction_one_apply] at this
  exact this.symm

theorem eval_sum_smul {n : ℕ} (l : RealCoordinateSpace n) (p : Fin n → BoundedPolynomialMap) (v : MatterSpace) :
    (∑ j, l j • p j).eval v = ∑ j, l j • (p j).eval v := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eval
  simp only [← hL, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]

theorem fibreCutoffPolynomial_linearCombination {n : ℕ} (l : RealCoordinateSpace n) (e : Fin n → ℂ → BoundedPolynomialMap) :
    (fun p : ℂ × MatterSpace => fibreCutoffPolynomial (linearCombination l e) p.1 p.2) = fun p => ∑ j, l j • fibreCutoffPolynomial (e j) p.1 p.2 := by
  funext p
  simp only [fibreCutoffPolynomial, linearCombination, eval_sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

theorem fibreCutoffPolynomial_linearCombination_smul {n : ℕ} (l : RealCoordinateSpace n) (e : Fin n → ℂ → BoundedPolynomialMap) (s : ℝ) :
    fibreCutoffPolynomial (linearCombination (s • l) e) = s • fibreCutoffPolynomial (linearCombination l e) := by
  funext z v
  have h1 := congrFun (fibreCutoffPolynomial_linearCombination (s • l) e) (z, v)
  have h2 := congrFun (fibreCutoffPolynomial_linearCombination l e) (z, v)
  simp only at h1 h2
  rw [Pi.smul_apply, Pi.smul_apply, h1, h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.smul_apply, smul_smul, smul_eq_mul]

theorem exists_jetBoundedBy_fibreCutoffPolynomial_linearCombination {R₁ R₂ : ℝ} {n : ℕ} (e : Fin n → ℂ → BoundedPolynomialMap) (k : ℕ) (he : ∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) :
    ∃ C, ∀ l : RealCoordinateSpace n, JetBoundedBy k (fun _ => C * ‖l‖) (fibreCutoffPolynomial (linearCombination l e)) ∧
      ∀ s : ℝ, fibreCutoffPolynomial (linearCombination (s • l) e) = s • fibreCutoffPolynomial (linearCombination l e) := by
  have hb : ∀ j, ∃ C, 0 ≤ C ∧ ∀ p, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => fibreCutoffPolynomial (e j) p.1 p.2) p‖ ≤ C := fun j =>
    exists_bound_iteratedFDeriv_of_hasCompactSupport (contDiff_fibreCutoffPolynomial (he j)) (hasCompactSupport_uncurry_of_admissiblePerturbation (admissiblePerturbation_fibreCutoffPolynomial (he j))) k
  choose B hB0 hB using hb
  refine ⟨∑ j, B j, fun l => ⟨fun z v i hi => ?_, fibreCutoffPolynomial_linearCombination_smul l e⟩⟩
  rw [fibreCutoffPolynomial_linearCombination]
  have hs : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ i (fun p : ℂ × MatterSpace => l j • fibreCutoffPolynomial (e j) p.1 p.2) (z, v) := fun j _ =>
    ((contDiff_fibreCutoffPolynomial (he j)).const_smul (l j)).contDiffAt.of_le (natCast_le_top i)
  rw [iteratedFDeriv_fun_sum_apply hs]
  calc ‖∑ j, iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => l j • fibreCutoffPolynomial (e j) p.1 p.2) (z, v)‖
      ≤ ∑ j, ‖iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => l j • fibreCutoffPolynomial (e j) p.1 p.2) (z, v)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖l‖ * B j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [iteratedFDeriv_const_smul_apply' ((contDiff_fibreCutoffPolynomial (he j)).contDiffAt.of_le (natCast_le_top i)), norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le l j) (hB j _ i hi) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ j, B j) * ‖l‖ := by rw [← Finset.mul_sum, mul_comm]
end

end RotatedNonlinearity
end MonopoleEquations
