import MonopoleEquations.APrioriEstimates.SmoothStepUp
import MonopoleEquations.APrioriEstimates.LocalScaleBoundOfDepth
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.ChartIndependentLocalBounds

theorem isSmoothStructureFamily_const {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S₀ : ConformalStructureData B} {Ω : Set X} (h : S₀.Admissible Ω) :
    IsSmoothStructureFamily (fun _ : ℝ => S₀) :=
  ⟨fun a => (S₀.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun _ hz => hz.2),
    h.contMDiff_conformalFactor.comp contMDiff_snd, h.contMDiff_cutoff.comp contMDiff_snd, h.contMDiff_depth.comp contMDiff_snd⟩

end MonopoleEquations.ChartIndependentLocalBounds

namespace MonopoleEquations
open ChartIndependentLocalBounds

theorem degreeEqBoostedPinnedDegree [Fact DegreeInvariantUnderConformalChange] [Fact CompactModuliUnboosted] [Fact CompactModuliAlongPinnedPath] [Fact UnboostedSolutionEstimates] [Fact PinnedPerturbationAdmissible] [Fact EquationDegreeHomotopyInvariant]
    [Fact EquationDegreeBasicProperties] [Fact VirtualDimensionFormulas] [Fact BifundamentalRepsPreserveOrientation] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance] : DegreeEqBoostedPinnedDegree := by
  intro δ₀ n hT C
  obtain ⟨δ₁, hδ₁, j, K₁, hj, hP⟩ := (Fact.out : CompactModuliAlongPinnedPath) δ₀ n hT C
  obtain ⟨ηs, hηs, hCS⟩ := (Fact.out : CompactModuliUnboosted) δ₀ n hT C
  obtain ⟨K, hK, hSt⟩ := (Fact.out : UnboostedSolutionEstimates) δ₀ n hT C
  refine ⟨δ₁, hδ₁, j, hj, fun δ hδ hδ1 hδ0 => ?_⟩
  obtain ⟨ηp, hηp, hP'⟩ := hP δ hδ hδ1 hδ0
  obtain ⟨ηt, hηt, hSt'⟩ := hSt δ hδ
  refine ⟨min ηp (min ηs ηt), lt_min hηp (lt_min hηs hηt), ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B hconn S Ω R M' hR hG hconf
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hori : bifundamentalDoubletFirstRep.PreservesSpinorOrientation := (Fact.out : BifundamentalRepsPreserveOrientation).2.1
  have hη : ∀ {W e : ℝ}, 0 < W → e ≤ min ηp (min ηs ηt) * W → e ≤ ηp * W ∧ e ≤ ηs * W ∧ e ≤ ηt * W :=
    fun hW h => ⟨h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hW.le),
      h.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hW.le),
      h.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hW.le)⟩
  obtain ⟨ζ, W, ε, v, hW0, hW1, hε0, hεv, hadm, -⟩ := hG.exists_quantitativeControl_univ_zero
  obtain ⟨hεp, hεs, hεt⟩ := hη hW0 hεv
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨p₀, hp₀⟩ := hG.exists_depth_nonneg 0 h01
  have : Nonempty X := ⟨p₀⟩
  have hC : 0 ≤ C := const_nonneg_of_quantitativeControl (hadm 10)
  have hj2 : 2 ≤ j := hj
  have hR4 : 4 ≤ R := by linarith
  obtain ⟨T, hTb⟩ : ∃ T, ∀ p, (S 0).depth p ≤ T := by
    obtain ⟨T, hT⟩ := isCompact_univ.bddAbove_image (hG.qualitative 0).contMDiff_depth.continuous.continuousOn
    exact ⟨T, fun p => hT ⟨p, trivial, rfl⟩⟩
  obtain ⟨L, hL⟩ := exists_localScaleQuantity_le_of_le_depth hG.isSmoothStructureFamily hG.qualitative (R - 3) (by linarith)
  refine ⟨max 1 (|K₁| * L), fun l hl => ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hlL : |K₁| * L ≤ l := le_trans (le_max_right _ _) hl
  have hcp := isSmoothStructureFamily_const (hG.qualitative 0)
  have hPtN := (Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B
  have hPt0 := hPtN (fun _ => S 0) Ω (fun _ => 0) (fun _ _ => 1) hcp (fun _ => hG.qualitative 0) contDiff_const
    contMDiff_const (fun _ _ h => absurd rfl h)
  have hPt1 := hPtN (fun _ => S 0) Ω (fun _ => 1) (fun _ _ => 1) hcp (fun _ => hG.qualitative 0) contDiff_const
    contMDiff_const (fun _ _ h => absurd rfl h)
  have hPtσ := hPtN (fun _ => S 0) Ω id (fun _ _ => 1) hcp (fun _ => hG.qualitative 0) contDiff_id
    contMDiff_const (fun _ _ h => absurd rfl h)
  have hcs := hCS X 𝒜 B hconn (S 0) Ω ζ 10 W ε v (hadm 10) le_rfl hW0 hW1 hε0 hεs ⟨p₀, hp₀⟩
  have hdomC : (S 0).metric.IsAdmissibleDomain {c | (S 0).metric.IsSmoothConfiguration c} := by
    unfold CompatibleMetric.IsAdmissibleDomain; rw [univ_prod_eq_setOf_snd_mem]; exact hPtσ.2.2.2.1
  have hcpt0 : (S 0).metric.IsCompactModuli firstRepCouplings ((S 0).pinnedPerturbation n 0 fun _ => 1) {c | (S 0).metric.IsSmoothConfiguration c} :=
    isCompactModuli_of_isCompactModuliFamily_const (N := fun s => (S 0).pinnedPerturbation n s fun _ => 1) h01 hcs
  have hind0 : B.deformationPair.index (S 0).metric.frameGeometry = 0 := index_eq_zero_of_hasDiagonalTransitions (hG.qualitative 0).hasDiagonalTransitions _
  have hgf0 := (Fact.out : EquationDegreeBasicProperties) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B inferInstance inferInstance hori (S 0).metric firstRepCouplings
    ((S 0).pinnedPerturbation n 0 fun _ => 1) hind0 hPt0.1 {c | (S 0).metric.IsSmoothConfiguration c} hdomC
  obtain ⟨k0, hk0⟩ := hgf0.1 hcpt0
  obtain ⟨m, hm, hM'⟩ := (Fact.out : DegreeInvariantUnderConformalChange) δ₀ n hT X 𝒜 B (S 0) Ω M' (hG.qualitative 0) hconf hcpt0 k0 hk0
  obtain ⟨k1, hk1, hK1⟩ := (Fact.out : EquationDegreeHomotopyInvariant) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hori (fun _ => (S 0).metric)
    (fun _ => firstRepCouplings) (fun s => (S 0).pinnedPerturbation n s fun _ => 1) {z | (S 0).metric.IsSmoothConfiguration z.2} hcp.1 contDiff_const hind0
    hPtσ.1 hPtσ.2.2.2.1 hcs k0 hk0
  have hgf1 := (Fact.out : EquationDegreeBasicProperties) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B inferInstance inferInstance hori (S 0).metric firstRepCouplings
    ((S 0).pinnedPerturbation n 1 fun _ => 1) hind0 hPt1.1 {c | (S 0).metric.IsSmoothConfiguration c} hdomC
  have hdomD : (S 0).metric.IsAdmissibleDomain ((S 0).nearSeedDomain δ) := by
    unfold CompatibleMetric.IsAdmissibleDomain; rw [univ_prod_eq_setOf_snd_mem]; exact hPtσ.2.2.1 δ
  have hsub : (S 0).nearSeedDomain δ ⊆ {c | (S 0).metric.IsSmoothConfiguration c} := fun c hc => hc.1
  have hin : ∀ z ∈ {c | (S 0).metric.IsSmoothConfiguration c}, (S 0).metric.IsPerturbedSolution firstRepCouplings 0 ((S 0).pinnedPerturbation n 1 fun _ => 1) z →
      z ∈ (S 0).nearSeedDomain δ := by
    intro z hz hsol
    refine ⟨hz, fun a x hx => (hSt' X 𝒜 B (S 0) Ω ζ 10 W ε v 1 z (hadm 10) le_rfl hW0 hW1 hε0 hεt
      zero_le_one le_rfl hsol).2.2 a x ⟨hx.1, ?_⟩⟩
    have h0 : 0 ≤ (S 0).depth ((𝒜.chart a).symm x) := hx.2
    show -1 ≤ (S 0).depth ((𝒜.chart a).symm x)
    linarith
  have hk2 : HasEquationDegree (S 0).metric firstRepCouplings ((S 0).pinnedPerturbation n 1 fun _ => 1) ((S 0).nearSeedDomain δ) k1 :=
    ((hgf1.2.2.2.2 _ _ k1 k1 hdomD hdomD hsub hsub).1 hin).1 hK1
  have hu := contDiff_smoothStepUp (R - 4)
  set lamA : ℝ → X → ℝ := fun s p => 1 + s * ((l - 1) * smoothStepUp (R - 4) ((S 0).depth p)) with hlamA_def
  have hlamA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lamA z.1 z.2) :=
    contMDiff_const.add (contMDiff_fst.mul (contMDiff_const.mul
      (hu.contMDiff.comp ((hG.qualitative 0).contMDiff_depth.comp contMDiff_snd))))
  have hlamAΩ : ∀ s p, lamA s p ≠ 1 → p ∈ Ω := fun s p h =>
    mem_of_one_add_mul_smoothStepUp_ne_one (hG.qualitative 0) (c := s * (l - 1)) hR4 (by rw [mul_assoc]; exact h)
  set R' := max R (T + 4) with hR'
  have hRR' : R ≤ R' := le_max_left _ _
  have hTR' : T + 4 ≤ R' := le_max_right _ _
  have hpinA : ∀ s ∈ Icc (0 : ℝ) 1, (S 0).APrioriHypotheses Ω univ ζ (lamA s) 0 C j R' K₁ W ε v ηp := by
    intro s hs
    refine ⟨hadm R', by linarith, ⟨hW0, hW1⟩, ⟨hε0, hεp⟩, ⟨?_, ?_, ?_, ?_⟩, isInteriorPerturbation_zero hC hε0⟩
    · exact contMDiff_const.add (contMDiff_const.mul (contMDiff_const.mul (hu.contMDiff.comp (hG.qualitative 0).contMDiff_depth)))
    · intro p
      have := mul_nonneg hs.1 (mul_nonneg (by linarith : (0 : ℝ) ≤ l - 1) (smoothStepUp_nonneg (R - 4) ((S 0).depth p)))
      simp only [hlamA_def]; linarith
    · intro p hp
      simp only [hlamA_def]; rw [smoothStepUp_eq_zero_of_le (by linarith)]; ring
    · intro a x hx
      have h1 : R' - 3 ≤ (S 0).depth ((𝒜.chart a).symm x) := hx.2
      have h2 := hTb ((𝒜.chart a).symm x)
      exact absurd h1 (by linarith)
  have hcA := hP' X 𝒜 B hconn (fun _ => S 0) Ω lamA (fun _ => 0) hcp (fun _ => hG.qualitative 0) hlamA hlamAΩ
    isEquivariantPointwisePerturbation_zero (fun s hs => ⟨⟨p₀, hp₀⟩, univ, ζ, R', W, ε, v, hpinA s hs⟩)
  have hPtA := hPtN (fun _ => S 0) Ω (fun _ => 1) lamA hcp (fun _ => hG.qualitative 0) contDiff_const hlamA hlamAΩ
  have hA0 : lamA 0 = fun _ => 1 := by funext p; simp [hlamA_def]
  have hK1' : HasEquationDegree (S 0).metric firstRepCouplings ((S 0).pinnedPerturbation n 1 (lamA 0) + 0) ((S 0).nearSeedDomain δ) k1 := by
    rw [hA0, add_zero]; exact hk2
  obtain ⟨k3, hk3, hK3⟩ := (Fact.out : EquationDegreeHomotopyInvariant) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hori (fun _ => (S 0).metric)
    (fun _ => firstRepCouplings) (fun s => (S 0).pinnedPerturbation n 1 (lamA s) + 0) {z | z.2 ∈ (S 0).nearSeedDomain δ} hcp.1 contDiff_const hind0
    (by simpa only [add_zero] using hPtA.1) (hPtA.2.2.1 δ) hcA k1 hK1'
  set lamB : ℝ → X → ℝ := fun s p => 1 + (l - 1) * smoothStepUp (R - 4) ((S s).depth p) with hlamB_def
  have hlamB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => lamB z.1 z.2) :=
    contMDiff_const.add (contMDiff_const.mul (hu.contMDiff.comp hG.isSmoothStructureFamily.2.2.2))
  have hlamBΩ : ∀ s p, lamB s p ≠ 1 → p ∈ Ω := fun s p h => mem_of_one_add_mul_smoothStepUp_ne_one (hG.qualitative s) hR4 h
  have hpinB : ∀ s ∈ Icc (0 : ℝ) 1, (∃ p, 0 ≤ (S s).depth p) ∧ ∃ Y ζ R W ε v,
      (S s).APrioriHypotheses Ω Y ζ (lamB s) ((fun _ => (0 : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace))) s) C j R K₁ W ε v ηp := by
    intro s hs
    obtain ⟨ζs, Ws, εs, vs, hWs0, hWs1, hεs0, hεvs, hadms⟩ := hG.exists_quantitativeControl_sublevel s hs
    refine ⟨hG.exists_depth_nonneg s hs, _, ζs, R, Ws, εs, vs, hadms, hR, ⟨hWs0, hWs1⟩, ⟨hεs0, (hη hWs0 hεvs).1⟩,
      ⟨?_, ?_, ?_, ?_⟩, isInteriorPerturbation_zero (const_nonneg_of_quantitativeControl hadms) hεs0⟩
    · exact contMDiff_const.add (contMDiff_const.mul (hu.contMDiff.comp (hG.qualitative s).contMDiff_depth))
    · intro p
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ l - 1) (smoothStepUp_nonneg (R - 4) ((S s).depth p))
      simp only [hlamB_def]; linarith
    · intro p hp
      simp only [hlamB_def]; rw [smoothStepUp_eq_zero_of_le (by linarith)]; ring
    · intro a x hx
      have h1 : R - 3 ≤ (S s).depth ((𝒜.chart a).symm x) := hx.2
      have hq := hL s hs a x hx
      have hlx : 𝒜.localize (lamB s) a x = l := by
        simp only [FiniteAtlas.localize, Function.comp, hlamB_def]; rw [smoothStepUp_eq_one_of_le (by linarith)]; ring
      rw [hlx]
      have hq0 : 0 ≤ 1 + ‖quarterComplexGradient ((S s).metric.frame a) (𝒜.localize (S s).conformalFactor a) x‖ ^ 2 + ‖((S s).metric.frame a).connectionFormJKPart x‖ ^ 2 +
          ‖quarterTwistSelfDualCurvature ((S s).metric.frame a) (𝒜.localize (S s).conformalFactor a) x‖ := by positivity
      calc K₁ * _ ≤ |K₁| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hq0
        _ ≤ |K₁| * L := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        _ ≤ l := hlL
        _ ≤ l ^ 2 := by nlinarith
  have hcB := hP' X 𝒜 B hconn S Ω lamB (fun _ => 0) hG.isSmoothStructureFamily hG.qualitative hlamB hlamBΩ isEquivariantPointwisePerturbation_zero hpinB
  have hPtB := hPtN S Ω (fun _ => 1) lamB hG.isSmoothStructureFamily hG.qualitative contDiff_const hlamB hlamBΩ
  have hAB : lamA 1 = lamB 0 := by funext p; simp [hlamA_def, hlamB_def]
  have hK3' : HasEquationDegree (S 0).metric firstRepCouplings ((S 0).pinnedPerturbation n 1 (lamB 0) + 0) ((S 0).nearSeedDomain δ) k3 := by
    rw [← hAB]; exact hK3
  obtain ⟨k4, hk4, hK4⟩ := (Fact.out : EquationDegreeHomotopyInvariant) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B hori (fun s => (S s).metric)
    (fun _ => firstRepCouplings) (fun s => (S s).pinnedPerturbation n 1 (lamB s) + 0) {z | z.2 ∈ (S z.1).nearSeedDomain δ} hG.isSmoothStructureFamily.1 contDiff_const
    hind0 (by simpa only [add_zero] using hPtB.1) (hPtB.2.2.1 δ) hcB k3 hK3'
  refine ⟨k4, m, ?_, hM', ?_⟩
  · rcases hm with hm | hm <;> rcases hk1 with hk1 | hk1 <;> rcases hk3 with hk3 | hk3 <;>
      rcases hk4 with hk4 | hk4 <;> omega
  · have h := hK4
    simp only [add_zero] at h
    exact h

instance instFactCompactnessArgument
    [Fact DegreeInvariantUnderConformalChange] [Fact CompactModuliUnboosted] [Fact CompactModuliAlongPinnedPath] [Fact UnboostedSolutionEstimates] [Fact PinnedPerturbationAdmissible] [Fact EquationDegreeHomotopyInvariant]
    [Fact EquationDegreeBasicProperties] [Fact VirtualDimensionFormulas] [Fact BifundamentalRepsPreserveOrientation] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance] : Fact DegreeEqBoostedPinnedDegree := ⟨degreeEqBoostedPinnedDegree⟩

end MonopoleEquations
