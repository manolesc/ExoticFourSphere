import MonopoleEquations.ThinTubeGluing.ArgDifferentialTerm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def torusDirectionAtZero (Y : Fin 4 → ℝ) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 ![torusVector Y, 0, 0, 0], 0)
def torusDirectionAtTwo (Y : Fin 4 → ℝ) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 ![0, 0, torusVector Y, 0], 0)

theorem argDifferentialTerm_eq_torusDirection (Y : Fin 4 → ℝ) (u : ℂ) : argDifferentialTerm Y u = (-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusDirectionAtZero Y +
    (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusDirectionAtTwo Y := by
  refine fieldSpace_ext ?_ ?_
  · refine PiLp.ext (fun i => ?_)
    rw [argDifferentialTerm_fst]
    fin_cases i <;> simp [torusDirectionAtZero, torusDirectionAtTwo]
  · simp [argDifferentialTerm_snd, torusDirectionAtZero, torusDirectionAtTwo]

theorem contDiffOn_argDifferentialTerm [Fact BranchedCoverMetricProperties] (Y : Fin 4 → ℝ) : ContDiffOn ℝ ∞ (argDifferentialTerm Y) {u | u ≠ 0} := by
  have hσ : ContDiff ℝ ∞ (fun u => Real.exp (-branchedCoverMetric.logConformalFactor u)) :=
    Real.contDiff_exp.comp ((contDiffOn_univ.1 (Fact.out : BranchedCoverMetricProperties).1.contDiffOn_logConformalFactor).neg)
  have hn : ContDiffOn ℝ ∞ (fun u : ℂ => ‖u‖ ^ 2) {u | u ≠ 0} := (contDiff_norm_sq ℝ).contDiffOn
  have hne : ∀ u ∈ {u : ℂ | u ≠ 0}, ‖u‖ ^ 2 ≠ 0 := fun u hu => pow_ne_zero _ (norm_ne_zero_iff.2 hu)
  have ha : ContDiffOn ℝ ∞ (fun u : ℂ => -(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) {u | u ≠ 0} :=
    ((hσ.mul Complex.imCLM.contDiff).contDiffOn.div hn hne).neg
  have hb : ContDiffOn ℝ ∞ (fun u : ℂ => Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) {u | u ≠ 0} :=
    (hσ.mul Complex.reCLM.contDiff).contDiffOn.div hn hne
  have h := (ha.smul (contDiffOn_const (c := torusDirectionAtZero Y))).add (hb.smul (contDiffOn_const (c := torusDirectionAtTwo Y)))
  exact h.congr (fun u _ => argDifferentialTerm_eq_torusDirection Y u)

theorem conformalCoordChange_rotatedThreeHalvesPow [Fact BranchedCoverMetricProperties] (β : ℝ) : ConformalCoordChange (rotatedSlitPlane β) branchedCoverMetric puncturedPlane (warpedMetric 0) (rotatedThreeHalvesPow β) (rotatedHalfArg β) := (Fact.out : BranchedCoverMetricProperties).2.2.2 β

theorem isOpen_rotatedSlitPlane [Fact BranchedCoverMetricProperties] (β : ℝ) : IsOpen (rotatedSlitPlane β) := (conformalCoordChange_rotatedThreeHalvesPow β).isSmoothPositiveOn_source.isOpen

theorem contDiffOn_argBranch [Fact BranchedCoverMetricProperties] (β : ℝ) : ContDiffOn ℝ ∞ (argBranch β) (rotatedSlitPlane β) := by
  have h := (contDiffOn_const (c := (2 : ℝ))).mul (conformalCoordChange_rotatedThreeHalvesPow β).contDiffOn_arg
  exact h.congr (fun u _ => by rw [rotatedHalfArg_eq_argBranch_div_two]; ring)

def pulledBackSeed (β : ℝ) : ℂ → FieldSpace := fieldPullback (rotatedThreeHalvesPow β) (fun z => rotationLift (rotatedHalfArg β z) 1) hyperbolicProductSeed

theorem contDiffOn_pulledBackSeed [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance] [Fact SeedReferenceProperties] (β : ℝ) : ContDiffOn ℝ ∞ (pulledBackSeed β) (rotatedSlitPlane β) :=
  ((Fact.out : ConformalCoordChangeCovariance) _ _ _ _ _ _ (conformalCoordChange_rotatedThreeHalvesPow β) 1 (one_mem _) hyperbolicProductSeed (Fact.out : SeedReferenceProperties).1.contDiffOn).1

theorem toBranchedFrame_seed_eq_pulledBackSeed [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes)
    (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    toBranchedFrame y hyperbolicProductSeed u = fieldSymmetryAction (1, 1, torusExp (-(3 / 2 : ℝ) • y) (argBranch β u)) (pulledBackSeed β u) + argDifferentialTerm ((3 / 2 : ℝ) • y) u := by
  rw [toBranchedFrame_seed_of_mem_rotatedSlitPlane y hy β hu, rotationLift_eq_rotationLift_zero_mul, fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary 0 (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (one_mem _)),
    rotationLift_zero]
  rfl

theorem contDiffOn_toBranchedFrame_seed_rotatedSlitPlane [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (β : ℝ) : ContDiffOn ℝ ∞ (toBranchedFrame y hyperbolicProductSeed) (rotatedSlitPlane β) := by
  have htor : ContDiff ℝ ∞ (torusExp (-(3 / 2 : ℝ) • y)) := ((Fact.out : TypeClassificationProperties).2.2.2.2.2.1 _).1
  have hk : ContDiffOn ℝ ∞ (fun u => ((1 : ℍ), (1 : ℍ), torusExp (-(3 / 2 : ℝ) • y) (argBranch β u)) : ℂ → SpinGaugeMonoid 2 2)
      (rotatedSlitPlane β) := contDiffOn_const.prodMk (contDiffOn_const.prodMk (htor.comp_contDiffOn (contDiffOn_argBranch β)))
  have hA := (contDiff_fieldSymmetryAction.comp_contDiffOn hk).clm_apply (contDiffOn_pulledBackSeed β)
  have hE := (contDiffOn_argDifferentialTerm ((3 / 2 : ℝ) • y)).mono (fun u hu => ne_zero_of_mem_rotatedSlitPlane β hu)
  exact (hA.add hE).congr (fun u hu => toBranchedFrame_seed_eq_pulledBackSeed y hy β hu)

theorem contDiffOn_toBranchedFrame_seed [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) : ContDiffOn ℝ ∞ (toBranchedFrame y hyperbolicProductSeed) {u | u ≠ 0} := by
  refine contDiffOn_of_locally_contDiffOn (fun u hu => ⟨rotatedSlitPlane (Complex.arg u), isOpen_rotatedSlitPlane _, mem_rotatedSlitPlane_arg hu, ?_⟩)
  exact (contDiffOn_toBranchedFrame_seed_rotatedSlitPlane y hy _).mono Set.inter_subset_right

end SlitPlaneSeedPullback
end MonopoleEquations
