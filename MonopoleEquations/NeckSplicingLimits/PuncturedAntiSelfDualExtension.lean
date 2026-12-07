import MonopoleEquations.NeckSplicingLimits.ZeroSpinorLimit
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSpinorLimit
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem jetDensityInequalities_flat_limit [Fact StarConvexGaugeLimitExists] [Fact GaugeInvariantsConverge] [Fact JetInequalitiesRestrictLocalLimit] {P : QuaternionicRepresentation r s V}
    {τ : GaugeFactor r s → ℝ} (hP : P.IsQuaternionicUnitary) (C : ℕ → ℝ → ℝ)
    (hC : ∀ (D : LocalConfiguration r s V) (N : ℕ) (S : Set RealFourSpace) (κ : ℝ), D.IsSmooth → IsOpen S → S ⊆ D.domain → 0 ≤ κ →
      D.BackgroundJetBoundOn P τ (N + 3) S κ → JetDensityInequalities C N D.frame S κ (D.jetNormSq P))
    (l : Ultrafilter ι) (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) (hU : IsOpen U) (hΦ : ∀ n, (D n).spinor = 0)
    (hok : EventuallySmoothLocally (l : Filter ι) D U) (he : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) Frame.flat)
    (hjet : EventuallyJetBoundedLocally P (l : Filter ι) D U)
    (hfP : ∀ y ∈ U, Tendsto (fun n => ‖selfDualFieldStrength (D n).frame (D n).potential y‖) (l : Filter ι) (𝓝 0))
    (j' : ℕ → RealFourSpace → ℝ) (hj' : ∀ k, TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).jetNormSq P k) (j' k))
    (N : ℕ) : JetDensityInequalities C N Frame.flat U 1 j' := by
  refine ((Fact.out : JetInequalitiesRestrictLocalLimit) C N 1 Frame.flat j' U).2.1 zero_le_one fun x hx => ?_
  obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨g, A', Φ', hG, -⟩ := (Fact.out : StarConvexGaugeLimitExists) r s V P τ hP ι l D (ball x ρ) x Frame.flat
    (flat_isSmoothOn isOpen_ball) ((convex_ball x ρ).starConvex (mem_ball_self hρ))
    (eventuallySmoothLocally_mono hok hB) (tendstoSmoothLocally_frame_mono he isOpen_ball hB) (eventuallyJetBoundedLocally_mono P hjet hB)
  obtain ⟨hgauge, -, -, -, hjs, -, -, hpt⟩ := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG
  set D' : LocalConfiguration r s V := ⟨ball x ρ, Frame.flat, A', Φ'⟩ with hD'
  have hΦ' : ∀ y ∈ ball x ρ, ‖D'.spinor y‖ = 0 := by
    intro y hy
    have h1 := (hpt y hy).1
    simp only [hΦ, Pi.zero_apply, norm_zero] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hη : ∀ a, ∀ y ∈ ball x ρ, D'.curvatureResidual P τ a y = 0 := by
    intro a y hy
    have h1 := (hpt y hy).2.1 a
    have h2 : Tendsto (fun n => ‖(D n).curvatureResidual P τ a y‖) (l : Filter ι) (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_curvatureResidual_le_of_spinor_eq_zero P τ (D n) (hΦ n) a y) (hfP y (hB hy))
    exact norm_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have hζ : ∀ y ∈ ball x ρ, D'.chiralSecondOrderResidual P y = 0 := by
    intro y hy
    have h1 := (hpt y hy).2.2.2.1
    simp only [chiralSecondOrderResidual_eq_zero_of_spinor_eq_zero P _ (hΦ _), norm_zero] at h1
    exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hBg : D'.BackgroundJetBoundOn P τ (N + 3) (ball x ρ) 1 := fun y hy =>
    ⟨⟨zero_le_one, fun i j k => jetsBoundedByScale_of_eqOn_zero _ _ isOpen_univ (fun z _ => flat_structureCoeff i j k z)
      (mem_univ y) _ _, fun a => jetsBoundedByScale_of_eqOn_zero _ _ isOpen_ball (hη a) hy _ _,
      jetsBoundedByScale_of_eqOn_zero _ _ isOpen_ball hζ hy _ _⟩, by rw [hΦ' y hy]; exact zero_le_one⟩
  refine ⟨ball x ρ, D'.jetNormSq P, mem_ball_self hρ, hB, fun k y hy => ?_,
    hC D' N (ball x ρ) 1 hgauge isOpen_ball subset_rfl zero_le_one hBg⟩
  exact tendsto_nhds_unique (tendstoSmoothLocally_tendsto_apply (hjs k) hy) (tendstoSmoothLocally_tendsto_apply (hj' k) (hB hy))

end ZeroSpinorLimit

open ZeroSpinorLimit in
theorem antiSelfDualPunctureBound_holds [Fact JetNormSqLimitExists] [Fact StarConvexGaugeLimitExists] [Fact GaugeInvariantsConverge] [Fact LocalConfigurationJetInequalities]
    [Fact JetInequalitiesRestrictLocalLimit] [Fact PuncturedJetDensityBounded] : AntiSelfDualPunctureBound := by
  intro r s V _ _ _ P τ hP ι l D w R δ K hR hδ hΦ hok he hjet hlim
  have hU : IsOpen (ball w R \ {w}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨j', hj'⟩ := (Fact.out : JetNormSqLimitExists) r s V P τ hP ι l D (ball w R \ {w}) Frame.flat
    (flat_isSmoothOn hU) hok he hjet
  obtain ⟨C, hC⟩ := (Fact.out : LocalConfigurationJetInequalities) r s V P τ hP
  have hBS : ∀ N, JetDensityInequalities C N Frame.flat (ball w R \ {w}) 1 j' := fun N =>
    jetDensityInequalities_flat_limit hP C hC l D _ hU hΦ hok he hjet (fun y hy => (hlim y hy).1) j' hj' N
  have h0 : ∀ y ∈ ball w R \ {w}, j' 0 y ≤ K * ‖y - w‖ ^ (δ - 4) := by
    intro y hy
    refine le_of_tendsto (tendstoSmoothLocally_tendsto_apply (hj' 0) hy) ?_
    filter_upwards [(hlim y hy).2] with n hn
    rw [jetNormSq_zero_eq_of_spinor_eq_zero P (D n) (hΦ n)]; exact hn
  have hbd := (Fact.out : PuncturedJetDensityBounded) C Frame.flat j' w R δ K R hδ hR (flat_isSmoothOn isOpen_ball)
    (fun N => ⟨1, hBS N⟩) h0
  intro z hz
  rw [mem_singleton_iff] at hz
  subst hz
  refine ⟨R / 2, half_pos hR, fun d => ?_⟩
  choose M hM using hbd (R / 2) (half_lt_self hR)
  set M' := ∑ k ∈ Finset.range (d + 1), |M k| + 1 with hM'
  refine ⟨1 + 0 + √M', fun y hy => ?_⟩
  have hyU : y ∈ ball z R \ {z} := ⟨ball_subset_ball (half_le_self hR.le) hy.1, hy.2⟩
  have hev : ∀ k ∈ Finset.range (d + 1), ∀ᶠ n in (l : Filter ι), (D n).jetNormSq P k y < M' := by
    intro k hk
    have hlt : j' k y < M' := by
      have h1 := hM k y hy
      have h2 := le_abs_self (M k)
      have h3 := Finset.single_le_sum (f := fun k => |M k|) (fun i _ => abs_nonneg (M i)) hk
      linarith
    exact (tendstoSmoothLocally_tendsto_apply (hj' k) hyU).eventually_lt_const hlt
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with n hn
  exact LocalSolutionJetBounds.fieldJetBound_of_jetNormSq_le P (D n) y d 0 M' (by rw [hΦ n]; simp)
    fun k hk => (hn k (Finset.mem_range.2 (by omega))).le

instance instFactPuncturedAntiSelfDualExtension
    [Fact JetNormSqLimitExists] [Fact StarConvexGaugeLimitExists] [Fact GaugeInvariantsConverge] [Fact LocalConfigurationJetInequalities] [Fact JetInequalitiesRestrictLocalLimit]
    [Fact PuncturedJetDensityBounded] : Fact AntiSelfDualPunctureBound := ⟨antiSelfDualPunctureBound_holds⟩

end MonopoleEquations
