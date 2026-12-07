import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace RestrictionMonotonicity

theorem frameBoundedOn_mono {e : Frame} {S T : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (hTS : T ⊆ S) (hk : k' ≤ k)
    (hK : K ≤ K') (h : FrameBoundedOn e S k K) : FrameBoundedOn e T k' K' := fun x hx =>
  ⟨(h x (hTS hx)).1.trans hK, fun j hj => ((h x (hTS hx)).2 j (hj.trans hk)).trans hK⟩

theorem iteratedFDerivBoundedOn_mono {u : RealFourSpace → ℝ} {S T : Set RealFourSpace} {k k' : ℕ} {K K' : ℝ} (hTS : T ⊆ S) (hk : k' ≤ k)
    (hK : K ≤ K') (h : IteratedFDerivBoundedOn u S k K) : IteratedFDerivBoundedOn u T k' K' := fun x hx j hj =>
  (h x (hTS hx) j (hj.trans hk)).trans hK

theorem iteratedFDerivBoundedOn_const_one {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (hK : 1 ≤ K) : IteratedFDerivBoundedOn (fun _ => (1 : ℝ)) S k K := by
  intro x _ j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; simpa using hK
  · rw [iteratedFDeriv_const_of_ne hj.ne' (1 : ℝ)]; simp only [Pi.zero_apply, norm_zero]; linarith

theorem le_of_iteratedFDerivBoundedOn {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : IteratedFDerivBoundedOn u S k K) :
    ∀ y ∈ S, u y ≤ K := fun y hy => by
  have := h y hy 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem isSmooth_restrict {D : LocalConfiguration 2 2 RepresentationSpace} (h : D.IsSmooth) {S : Set RealFourSpace} (hS : IsOpen S) (hSU : S ⊆ D.domain) :
    (D.restrict S).IsSmooth := ⟨isSmoothOn_mono h.frame_isSmoothOn hS hSU, h.potential_contDiffOn.mono hSU, h.spinor_contDiffOn.mono hSU⟩

theorem isPinnedSolution_restrict {D : LocalConfiguration 2 2 RepresentationSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ lam : RealFourSpace → ℝ} (h : D.IsPinnedSolution n f ρ lam)
    {S : Set RealFourSpace} (hS : IsOpen S) (hSU : S ⊆ D.domain) : (D.restrict S).IsPinnedSolution n f ρ lam :=
  ⟨isSmooth_restrict h.isSmooth hS hSU, h.contDiffOn_f.mono hSU, h.contDiffOn_rho.mono hSU, h.contDiffOn_lam.mono hSU,
    fun a x hx => h.curvatureResidual_eq a x (hSU hx), fun x hx => h.chiralOperator_eq x (hSU hx)⟩

theorem isUnitaryGaugeSolution_of_subset {e : Frame} {U V : Set RealFourSpace} {f lam : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace}
    (h : IsUnitaryGaugeSolution e U f lam a φ) (hV : IsOpen V) (hVU : V ⊆ U) : IsUnitaryGaugeSolution e V f lam a φ :=
  ⟨⟨isSmoothOn_mono h.isUnitaryGauge.frame_isSmoothOn hV hVU, h.isUnitaryGauge.contDiffOn_f.mono hVU, h.isUnitaryGauge.contDiffOn_potential.mono hVU, h.isUnitaryGauge.contDiffOn_spinor.mono hVU,
    fun x hx => h.isUnitaryGauge.mem_normalSlice x (hVU hx)⟩, fun x hx => h.one_le_lam x (hVU hx), fun x hx => h.principalSymbol_eq_zero x (hVU hx),
    fun x hx => h.selfDualFieldStrength_eq x (hVU hx)⟩

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hc : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn h.contDiffOn.continuousOn
  refine (hc.abs).inv₀ fun x hx => ?_
  obtain ⟨E, hE⟩ := h.isInvertible x hx
  rw [abs_ne_zero, ← hE]
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

theorem continuousOn_antiSelfDualEnergyDensity [Fact BasicFieldWeights] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {D : LocalConfiguration 2 2 RepresentationSpace} (hD : D.IsSmooth) :
    ContinuousOn (fun y => ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) D.domain := by
  have hW := (Fact.out : BasicFieldWeights) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hF : ∀ i j, ContDiffOn ℝ ∞ (fun x => fieldStrength D.frame D.potential x i j) D.domain := fun i j =>
    (hW.2.1 i j).contDiffOn_section ⟨D, hD⟩
  have hfs : ContDiffOn ℝ ∞ (fieldStrength D.frame D.potential) D.domain :=
    (contDiffOn_piLp 2).2 fun i => (contDiffOn_piLp 2).2 fun j => hF i j
  have hM : ContinuousOn (antiSelfDualFieldStrength D.frame D.potential) D.domain :=
    ((antiSelfDualComponents (InfinitesimalGaugeAlgebra 2 2)).contDiff.comp_contDiffOn hfs).continuousOn
  exact (hM.norm.pow 2).mul (continuousOn_volumeDensity hD.frame_isSmoothOn)

theorem antiSelfDualEnergy_ball_mono [Fact BasicFieldWeights] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {D : LocalConfiguration 2 2 RepresentationSpace} (hD : D.IsSmooth) {x : RealFourSpace} {ρ₀ r ρ : ℝ}
    (hU : D.domain = ball x ρ₀) (hr : r < ρ₀) (hρ : ρ ≤ r) :
    (∫ y in ball x ρ, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ∫ y in ball x r, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y := by
  have hsub : closedBall x r ⊆ D.domain := hU ▸ closedBall_subset_ball hr
  have hint : IntegrableOn (fun y => ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) (ball x r) :=
    (((continuousOn_antiSelfDualEnergyDensity hD).mono hsub).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  refine setIntegral_mono_set hint ?_ (ball_subset_ball hρ).eventuallyLE
  exact Filter.Eventually.of_forall fun y => mul_nonneg (by positivity) (by unfold Frame.volumeDensity; positivity)

end RestrictionMonotonicity
end MonopoleEquations
