import MonopoleEquations.APrioriEstimates.RestrictionMonotonicity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
open RestrictionMonotonicity

theorem nearSeedJetBounds [Fact SmallAntiSelfDualEnergyRegularity] [Fact AntiSelfDualEnergySmallNearSeed] [Fact LocalUnitaryGaugeExistsUnique] [Fact CutoffPerturbedSolutionBounds] [Fact SeedAndUnitaryGaugeReduction]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BasicFieldWeights] : NearSeedJetBounds := by
  obtain ⟨ε₀, hε₀, hSR⟩ := (Fact.out : SmallAntiSelfDualEnergyRegularity) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨δ₁, hδ₁, hHE⟩ := (Fact.out : AntiSelfDualEnergySmallNearSeed) ε₀ hε₀
  refine ⟨δ₁, hδ₁, fun δ₀ n hT K₃ ρ₀ hρ₀ => ?_⟩
  set K₀ : ℝ := ‖firstRepBasePointAtOne‖ + 1 with hK₀
  set Ka : ℝ := max K₃ 1 with hKa
  have hKa1 : 1 ≤ Ka := le_max_right _ _
  have hKa3 : K₃ ≤ Ka := le_max_left _ _
  obtain ⟨K3', hKaK3', hK₀K3', hPB8⟩ := (Fact.out : CutoffPerturbedSolutionBounds) δ₀ n hT K₀ 8 Ka
  obtain ⟨r, hr, hrρ, hHEr⟩ := hHE K₃ (ρ₀ / 2) (by linarith)
  obtain ⟨r₀, hr₀, hr₀r, hSRr⟩ := hSR K3' r hr
  refine ⟨r₀, hr₀, by linarith, fun k K => ?_⟩
  obtain ⟨K4', hK4', -, hPBk⟩ := (Fact.out : CutoffPerturbedSolutionBounds) δ₀ n hT K₀ (k + 3) (max K Ka)
  obtain ⟨t, ht⟩ := hSRr k (max K4' K3')
  refine ⟨t, fun D f lam x hU hPin hd hFr hf hl hFrk hfk hlk z hz => ?_⟩
  have hsmooth := hPin.isSmooth
  have hsmf := hPin.contDiffOn_f
  obtain ⟨hex, -, hinv⟩ := (Fact.out : LocalUnitaryGaugeExistsUnique) δ₀ n hT D f hsmooth hsmf
  obtain ⟨a, φ, hUG, hφ, hLoc⟩ := hex fun y hy => (hd y hy).2.1
  obtain ⟨-, hPin', hinvs⟩ := hinv _ _ hLoc
  have hSB := (Fact.out : SeedAndUnitaryGaugeReduction) D.frame D.domain f hsmooth.frame_isSmoothOn hsmf
  have hUGS : IsUnitaryGaugeSolution D.frame D.domain f lam a φ :=
    hSB.2.2.2.2.2.2.2 δ₀ n (fun _ => 1) lam a φ hT hUG (fun y hy => ⟨hφ y hy, rfl, (hd y hy).1⟩)
      (hPin' _ _ hPin)
  have hφδ : ∀ y ∈ D.domain, ‖φ y‖ ≤ δ₁ := fun y hy => by
    have h1 := (hT.apply_seed_add_of_mem_normalSlice (φ y) (hUG.mem_normalSlice y hy) (hφ y hy)).2
    rw [← h1, (hinvs y hy).1]; exact (hd y hy).2.2
  have hΦ : ∀ y ∈ D.domain, ‖D.spinor y‖ ≤ K₀ := fun y hy => by
    rw [← (hinvs y hy).2.1]
    have := hT.radius_pos_and_le.2
    have := hφ y hy
    calc ‖firstRepBasePointAtOne + φ y‖ ≤ ‖firstRepBasePointAtOne‖ + ‖φ y‖ := norm_add_le _ _
      _ ≤ K₀ := by rw [hK₀]; linarith
  have hrU : ball x r ⊆ D.domain := hU ▸ ball_subset_ball (by linarith)
  have hhU : ball x (ρ₀ / 2) ⊆ D.domain := hU ▸ ball_subset_ball (by linarith)
  have hE := hHEr D.frame f lam a φ x (isUnitaryGaugeSolution_of_subset hUGS isOpen_ball hhU)
    (frameBoundedOn_mono hhU (by norm_num) le_rfl hFr) (iteratedFDerivBoundedOn_mono hhU (by norm_num) le_rfl hf)
    (fun y hy => ⟨le_of_iteratedFDerivBoundedOn hl y (hhU hy), hφδ y (hhU hy)⟩)
  have hEq : (∫ y in ball x r, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) =
      ∫ y in ball x r, ‖antiSelfDualFieldStrength D.frame (fun z => seedPotential D.frame f z + a z) y‖ ^ 2 * D.frame.volumeDensity y := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    simp only [(hinvs y (hrU hy)).2.2.2.2.1]
  have hPinR := isPinnedSolution_restrict hPin isOpen_ball hrU
  have hP8 := hPB8 K3' le_rfl (D.restrict (ball x r)) f (fun _ => 1) lam hPinR
    (frameBoundedOn_mono hrU le_rfl hKa3 hFr) (iteratedFDerivBoundedOn_mono hrU le_rfl hKa3 hf) (iteratedFDerivBoundedOn_const_one hKa1)
    (iteratedFDerivBoundedOn_mono hrU (by norm_num) hKa3 hl) (fun y hy => hΦ y (hrU hy))
  have hPk := hPBk (max K4' K3') (le_max_left _ _) (D.restrict (ball x r)) f (fun _ => 1) lam hPinR
    (frameBoundedOn_mono hrU (by omega) (le_max_left _ _) hFrk) (iteratedFDerivBoundedOn_mono hrU (by omega) (le_max_left _ _) hfk)
    (iteratedFDerivBoundedOn_const_one (hKa1.trans (le_max_right _ _))) (iteratedFDerivBoundedOn_mono hrU (by omega) (le_max_left _ _) hlk)
    (fun y hy => hΦ y (hrU hy))
  have hJ := ht (D.restrict (ball x r)) _ _ x rfl hP8 hPk (le_max_right _ _)
    (fun y hy => by show 2 * ‖D.spinor y‖ ≤ K3'; have := hΦ y (hrU hy); linarith)
    (fun ρ hρ => (antiSelfDualEnergy_ball_mono hsmooth hU (by linarith) hρ.le).trans (hEq ▸ hE)) z hz
  exact ⟨hJ.fieldStrength_jetLe, hJ.spinor_jetLe⟩

instance instFactNearSeedJetBounds
    [Fact SmallAntiSelfDualEnergyRegularity] [Fact AntiSelfDualEnergySmallNearSeed] [Fact LocalUnitaryGaugeExistsUnique] [Fact CutoffPerturbedSolutionBounds] [Fact SeedAndUnitaryGaugeReduction] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact BasicFieldWeights] : Fact NearSeedJetBounds := ⟨nearSeedJetBounds⟩

end MonopoleEquations
