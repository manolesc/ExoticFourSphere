import MonopoleEquations.ThinTubeGluing.RotationLiftSymmetryAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem fieldSpace_ext {v w : FieldSpace} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

theorem torusVector_neg (Y : Fin 4 → ℝ) : torusVector (-Y) = -torusVector Y := by
  simp only [torusVector, Pi.neg_apply, neg_smul]; abel

theorem torusVector_add (Y Y' : Fin 4 → ℝ) : torusVector (Y + Y') = torusVector Y + torusVector Y' := by
  simp only [torusVector, Pi.add_apply, add_smul]; abel

theorem argDifferentialTerm_fst (Y : Fin 4 → ℝ) (u : ℂ) : (argDifferentialTerm Y u).fst =
    WithLp.toLp 2 ![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusVector Y, 0,
      (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector Y, 0] := rfl
theorem argDifferentialTerm_snd (Y : Fin 4 → ℝ) (u : ℂ) : (argDifferentialTerm Y u).snd = 0 := rfl

theorem argDifferentialTerm_add_argDifferentialTerm (Y Y' : Fin 4 → ℝ) (u : ℂ) : argDifferentialTerm Y u + argDifferentialTerm Y' u = argDifferentialTerm (Y + Y') u := by
  refine fieldSpace_ext ?_ (by simp [argDifferentialTerm_snd])
  rw [WithLp.add_fst, argDifferentialTerm_fst, argDifferentialTerm_fst, argDifferentialTerm_fst, torusVector_add]
  ext i; fin_cases i <;> simp [smul_add]

theorem fieldSymmetryAction_argDifferentialTerm_of_inSpanOneJ [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (g : GaugeAmbientAlgebra 2 2) (hu : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : InSpanOneJ g) (Y : Fin 4 → ℝ) (u : ℂ) :
    fieldSymmetryAction (1, 1, g) (argDifferentialTerm Y u) = argDifferentialTerm Y u := by
  refine fieldSpace_ext ?_ (by rw [fieldSymmetryAction_one_one_snd, argDifferentialTerm_snd, map_zero])
  ext i
  rw [fieldSymmetryAction_one_one_fst, argDifferentialTerm_fst]
  fin_cases i <;> simp [adjointAction_smul_torusVector_of_inSpanOneJ g hu hg]

theorem gaugeAction_torusExp_argBranch [Fact FrameChangeActionProperties] [Fact WarpedFrameFormulas] [Fact BranchedCoverMetricProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β)
    (Y : Fin 4 → ℝ) (c : ℂ → FieldSpace) :
    planarGaugeAction branchedCoverMetric (fun z => torusExp Y (argBranch β z)) c u = fieldSymmetryAction (1, 1, torusExp Y (argBranch β u)) (c u) + argDifferentialTerm (-Y) u := by
  obtain ⟨_, hpz, _, hx⟩ := (Fact.out : WarpedFrameFormulas) branchedCoverMetric Set.univ (Fact.out : BranchedCoverMetricProperties).1
  have hG : HasFDerivAt (fun z => torusExp Y (argBranch β z)) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector Y) * torusExp Y (argBranch β u))).comp (fderiv ℝ (argBranch β) u)) u :=
    (hasDerivAt_torusExp Y (argBranch β u)).hasFDerivAt.comp u (hasFDerivAt_argBranch β hu).differentiableAt.hasFDerivAt
  have hdG : DifferentiableAt ℝ (fun z => torusExp Y (argBranch β z)) (planeComplexCoord (complexEmbedding u)) := by
    rw [hpz]; exact hG.differentiableAt
  obtain ⟨hd0, hd1, hd2, hd3⟩ := (hx (complexEmbedding u) trivial).2.2.1 (GaugeAmbientAlgebra 2 2) (fun z => torusExp Y (argBranch β z)) hdG
  have hdt : derivAlongReal (fun z => torusExp Y (argBranch β z)) u = derivAlongReal (argBranch β) u • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector Y) * torusExp Y (argBranch β u)) := by
    rw [derivAlongReal, hG.fderiv]; rfl
  have hdh : derivAlongImag (fun z => torusExp Y (argBranch β z)) u = derivAlongImag (argBranch β) u • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector Y) * torusExp Y (argBranch β u)) := by
    rw [derivAlongImag, hG.fderiv]; rfl
  have hunit := torusExp_mem_unitary Y (argBranch β u)
  have hof : ∀ a : ℝ, InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((a • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector Y) * torusExp Y (argBranch β u))) * star (torusExp Y (argBranch β u))) =
      a • torusVector Y := by
    intro a
    rw [smul_mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hunit, mul_one, map_smul, ofGaugeAlgebra_toGaugeAlgebra]
  simp only [hpz] at hd0 hd2
  refine fieldSpace_ext ?_ ?_
  · refine PiLp.ext (fun i => ?_)
    show InfinitesimalGaugeAlgebra.adjointAction (torusExp Y (argBranch β (planeComplexCoord (complexEmbedding u)))) ((c (planeComplexCoord (complexEmbedding u))).fst i) -
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra (branchedCoverMetric.orthonormalFrame.directionalDeriv i (fun x => torusExp Y (argBranch β (planeComplexCoord x))) (complexEmbedding u) * star (torusExp Y (argBranch β (planeComplexCoord (complexEmbedding u))))) = _
    rw [hpz, WithLp.add_fst, PiLp.add_apply, fieldSymmetryAction_one_one_fst, argDifferentialTerm_fst, torusVector_neg]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hd0, hdt, smul_smul, hof, derivAlongReal_argBranch β hu]
      simp; module
    · simp [hd1]
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hd2, hdh, smul_smul, hof, derivAlongImag_argBranch β hu]
      simp; module
    · simp [hd3]
  · rw [WithLp.add_snd, fieldSymmetryAction_one_one_snd, argDifferentialTerm_snd, add_zero]; rfl

end SlitPlaneSeedPullback
end MonopoleEquations
