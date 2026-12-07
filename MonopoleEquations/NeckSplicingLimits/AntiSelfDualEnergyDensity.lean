import MonopoleEquations.NeckSplicingLimits.EnergyDensityUniformConvergence
open scoped ContDiff Topology Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EnergyDensityConvergence

theorem continuousOn_antiSelfDualEnergyDensity [Fact GaugeConnectionIdentities] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s}
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) : ContinuousOn (antiSelfDualEnergyDensity e A) U := by
  have := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA).2.1.continuousOn
  exact ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn this).norm.pow 2

theorem antiSelfDualEnergyDensity_le {r s : ℕ} (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    |antiSelfDualEnergyDensity e A x| ≤ ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2 * ‖fieldStrength e A x‖ * ‖fieldStrength e A x‖ := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  rw [abs_of_nonneg (by positivity)]
  have := (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).le_opNorm (fieldStrength e A x)
  calc ‖antiSelfDualComponents _ (fieldStrength e A x)‖ ^ 2 ≤ (‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ * ‖fieldStrength e A x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by ring

theorem tendstoUniformlyOn_rescaled_antiSelfDualEnergyDensity [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι) (U : Set RealFourSpace) (e : ι → Frame)
    (e' : Frame) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ) (x₀ : RealFourSpace)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (K : Set RealFourSpace) (A' : GaugePotential r s) (he' : e'.IsSmoothOn U) (hx₀ : x₀ ∈ U)
    (hconv : TendstoSmoothLocally (l : Filter ι) U e e')
    (hsm : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn U ∧ ContDiffOn ℝ ∞ (A n) U)
    (hscl : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀) (hK : IsClosed K)
    (hV : TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A') :
    ∀ Q ⊆ Kᶜ, IsCompact Q → TendstoUniformlyOn
      (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) pq y))
      (antiSelfDualEnergyDensity Frame.flat A') l Q := by
  obtain ⟨-, -, hrfr, hmaps, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P (fun _ => 0) hP ι l U e e' A z lam pq x₀
    he' hx₀ hconv (hsm.mono fun n h => h.2) hscl
  have hKo : IsOpen Kᶜ := hK.isOpen_compl
  have hrfrK : TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat :=
    ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ _ _).1 l hrfr |>.2.2.2.2 Kᶜ (subset_univ _) hKo
  have hflat : Frame.flat.IsSmoothOn Kᶜ :=
    ⟨hKo, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have hF := ((Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l Kᶜ _ Frame.flat _ A' hflat hrfrK
    hV.tendstoSmoothLocally_gaugeTransform).2.2.2.1
  have hφ : ContDiffOn ℝ ∞ (fun w : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) w‖ ^ 2) univ :=
    ((contDiff_norm_sq ℝ).comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff).contDiffOn
  have hφc := ((Fact.out : TendstoSmoothLocallyClosureProperties) ι (CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) ℝ ℝ ℝ l univ).2.1 _ isOpen_univ hφ
  have hE : TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n y => ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength (rescaledFrame (e n) (z n) (lam n) pq)
      (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)) y)‖ ^ 2)
      (antiSelfDualEnergyDensity Frame.flat A') :=
    ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) ℝ ℝ l Kᶜ).2.2.2.2.2.1 _ _ univ _ _ hF hφc
      (mapsTo_univ _ _)
  have SCE := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ Kᶜ _ _).1 l hE
  refine tendstoUniformlyOn_isCompact_of_locally hKo fun y hy => ?_
  obtain ⟨ρ, hρ, hU⟩ := hV.eventuallyUnitaryLocally_gauge y hy
  obtain ⟨r₀, hr₀, hr₀K⟩ := Metric.isOpen_iff.mp hKo y hy
  obtain ⟨ρ', hρ', hρ'U⟩ := Metric.isOpen_iff.mp he'.isOpen x₀ hx₀
  set r₁ : ℝ := min ρ r₀ / 2 with hr₁
  have hr₁p : 0 < r₁ := by positivity
  have hcb : closedBall y r₁ ⊆ ball y ρ ∩ Kᶜ := fun w hw =>
    ⟨closedBall_subset_ball (by rw [hr₁]; linarith [min_le_left ρ r₀]) hw,
      hr₀K (closedBall_subset_ball (by rw [hr₁]; linarith [min_le_right ρ r₀]) hw)⟩
  refine ⟨r₁, hr₁p, ?_⟩
  refine ((SCE.2.2.2.1 _ (hcb.trans inter_subset_right) (isCompact_closedBall y r₁)).1.mono
    ball_subset_closedBall).congr ?_
  filter_upwards [hU, hsm, hmaps ρ' hρ' (‖y‖ + ρ)] with n hUn hsmn hmn w hw
  have hO : MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball y ρ) U := fun w' hw' => hρ'U (hmn.2 (by
    rw [mem_ball_zero_iff]
    calc ‖w'‖ ≤ ‖y‖ + ‖w' - y‖ := by
          have := norm_sub_norm_le w' y; linarith
      _ < ‖y‖ + ρ := by rw [← dist_eq_norm]; linarith [mem_ball.mp hw']))
  have R := (Fact.out : RescalingNaturality) r s V P (fun _ => 0) hP (e n) U (ball y ρ) (A n) (z n) (lam n) pq (g n)
    hsmn.1 hsmn.2 hmn.1 (hscl.scale_pos n) hscl.norm_rotation_eq_one.1 hscl.norm_rotation_eq_one.2 isOpen_ball hO hUn
  have hw' : w ∈ ball y ρ := hcb (ball_subset_closedBall hw) |>.1
  have := (R.2.2.2.2 w hw').2.2.2.1
  simp only [antiSelfDualEnergyDensity, antiSelfDualFieldStrength] at this ⊢
  rw [this]; ring

end MonopoleEquations.EnergyDensityConvergence
