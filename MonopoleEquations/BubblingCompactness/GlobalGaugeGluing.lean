import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.GaugeLimitPatching
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GlobalGaugeGluing
open LocalSmoothConvergence
variable {r s : ℕ}

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  ⟨congrArg (fun a : SpinGaugeMonoid r s => a.2.2) hk.1, congrArg (fun a : SpinGaugeMonoid r s => a.2.2) hk.2⟩

theorem snd_snd_mul_comm_of_central {z : SpinGaugeMonoid r s} (hz : ∀ k, z * k = k * z) (a : GaugeAmbientAlgebra r s) :
    z.2.2 * a = a * z.2.2 :=
  congrArg (fun b : SpinGaugeMonoid r s => b.2.2) (hz (1, 1, a))

theorem intertwine_of_mul_eq_central_mul {R : Type} [Monoid R] [StarMul R] {z k1 k2 k3 T1 T2 T3 g : R}
    (hz : ∀ a, z * a = a * z) (h2 : k2 ∈ unitary R) (h3 : k3 ∈ unitary R)
    (hk : k1 * k2 = z * k3) (hT : T1 * T2 = z * T3) :
    T3 * g * star k3 * k1 = T1 * (T2 * g * star k2) := by
  have e1 : k1 = z * k3 * star k2 := by
    rw [← hk, mul_assoc, Unitary.mul_star_self_of_mem h2, mul_one]
  have e2 : star k3 * k1 = z * star k2 := by
    rw [e1, hz k3, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem h3, one_mul]
  calc T3 * g * star k3 * k1 = T3 * g * (star k3 * k1) := by rw [mul_assoc]
    _ = (T3 * g * z) * star k2 := by rw [e2, ← mul_assoc]
    _ = (z * T3) * g * star k2 := by rw [← hz, ← mul_assoc]
    _ = T1 * (T2 * g * star k2) := by rw [← hT]; simp only [mul_assoc]

theorem mul_star_mul_mul_eq_central_mul {R : Type} [Monoid R] [StarMul R] {z k1 k2 k3 a b c : R}
    (hz : ∀ a, z * a = a * z) (hb : b ∈ unitary R) (hk : k1 * k2 = z * k3) :
    a * k1 * star b * (b * k2 * c) = z * (a * k3 * c) := by
  calc a * k1 * star b * (b * k2 * c) = a * (k1 * (star b * b) * k2) * c := by
        simp only [mul_assoc]
    _ = a * z * k3 * c := by rw [Unitary.star_mul_self_of_mem hb, mul_one, hk, ← mul_assoc a]
    _ = z * (a * k3 * c) := by rw [← hz a]; simp only [mul_assoc]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_of_eqOn_limit {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : EqOn g' g U) : TendstoSmoothLocally (l : Filter ι) U f g' :=
  SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto h.isOpen (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h) fun x hx => by
    rw [hg hx]; exact SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h x hx

theorem convergesAfterGauge_factorwiseNormalize_mul [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary)
    {D : ι → LocalConfiguration r s V} {g u H : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {U : Set RealFourSpace} {e' : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hg : ConvergesAfterGauge P l D g ⟨U, e', A, Φ⟩)
    (hH : TendstoSmoothLocally (l : Filter ι) U H (fun _ => 1))
    (hu : ∀ n y, g n y ∈ unitary (GaugeAmbientAlgebra r s) → u n y = GaugeAmbientAlgebra.factorwiseNormalize (H n y) * g n y) :
    ConvergesAfterGauge P l D u ⟨U, e', A, Φ⟩ := by
  have hUo : IsOpen U := hg.frame_isSmoothOn.isOpen
  obtain ⟨-, hN1, hNo, hNs, hN_mem, -, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have hnb : (1 : GaugeAmbientAlgebra r s) ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := ⟨1, one_mem _, by simp⟩
  have hhs : TendstoSmoothLocally (l : Filter ι) U (fun n y => GaugeAmbientAlgebra.factorwiseNormalize (H n y)) (fun _ => 1) :=
    (hH.comp_contDiffOn (hNo 1) hNs (fun _ _ => hnb)).congr_of_forall_eq (fun _ _ => rfl)
      (fun _ => (hN1 1 (one_mem _)).2.1)
  have key : ∀ x ∈ U, ∃ B : Set RealFourSpace, IsOpen B ∧ x ∈ B ∧
      (∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (u n) B) ∧
      TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).potential) A ∧
      TendstoSmoothLocally (l : Filter ι) B (fun n => ((D n).applyGaugeTransform P (u n)).spinor) Φ := by
    intro x hx
    obtain ⟨ρ1, h1, hc1⟩ := hH.tendsto_iteratedFDeriv x hx 0
    have hev1 := hc1 (1 / 2) (by norm_num)
    obtain ⟨ρ2, h2, hun⟩ := hg.eventuallyUnitaryLocally x hx
    obtain ⟨ρ3, h3, hok⟩ := hg.eventuallySmoothLocally x hx
    set B : Set RealFourSpace := (ball x ρ1 ∩ ball x ρ2) ∩ (ball x ρ3 ∩ U) with hB
    have hBo : IsOpen B := (isOpen_ball.inter isOpen_ball).inter (isOpen_ball.inter hUo)
    have s1 : B ⊆ ball x ρ1 := fun y hy => hy.1.1
    have s2 : B ⊆ ball x ρ2 := fun y hy => hy.1.2
    have s3 : B ⊆ ball x ρ3 := fun y hy => hy.2.1
    have s4 : B ⊆ U := fun y hy => hy.2.2
    refine ⟨B, hBo, ⟨⟨mem_ball_self h1, mem_ball_self h2⟩, mem_ball_self h3, hx⟩,
      tendstoSmoothLocally_gaugeTransform_mul_of_tendsto_one (u := u) (h := fun n y => GaugeAmbientAlgebra.factorwiseNormalize (H n y)) hP hg hBo s4 ?_ (tendstoSmoothLocally_mono hhs hBo s4)⟩
    filter_upwards [hev1, hun, hok] with n hn1 hn2 hn3
    obtain ⟨hsm, hb⟩ := hn1
    have hmap : MapsTo (H n) B (GaugeAmbientAlgebra.unitaryThickening r s 1) := fun y hy => by
      refine ⟨1, one_mem _, ?_⟩
      have := hb 0 le_rfl y (s1 hy)
      rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq] at this
      exact lt_of_le_of_lt this (by norm_num)
    exact ⟨isSmooth_restrict_of_subset hn3 hBo s3, isSmoothUnitaryOn_mono hn2 s2,
      ⟨hNs.comp (hsm.mono s1) hmap, fun y hy => hN_mem _ (hmap hy)⟩,
      fun y hy => hu n y (hn2.mem_unitary y (s2 hy))⟩
  refine ⟨hg.frame_isSmoothOn, hg.eventuallySmoothLocally, fun x hx => ?_, hg.tendsto_frame, ?_, ?_⟩
  · obtain ⟨B, hB, hxB, hun, -, -⟩ := key x hx
    obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB x hxB
    exact ⟨ρ, hρ, hun.mono fun n hn => isSmoothUnitaryOn_mono hn hρB⟩
  · refine tendstoSmoothLocally_of_forall_mem_nhds hUo fun x hx => ?_
    obtain ⟨B, hB, hxB, -, hA, -⟩ := key x hx
    exact ⟨B, hB, hxB, _, hA, Eventually.of_forall fun _ _ _ => rfl⟩
  · refine tendstoSmoothLocally_of_forall_mem_nhds hUo fun x hx => ?_
    obtain ⟨B, hB, hxB, -, -, hΦ⟩ := key x hx
    exact ⟨B, hB, hxB, _, hΦ, Eventually.of_forall fun _ _ _ => rfl⟩

theorem tendstoSmoothLocally_cutoff_smul {U O Z : Set RealFourSpace} {φ : RealFourSpace → ℝ} {f : ι → RealFourSpace → GaugeAmbientAlgebra r s} (hU : IsOpen U)
    (hZ : IsOpen Z) (hφ : ContDiffOn ℝ ∞ φ U) (h0 : ∀ y ∈ Z, φ y = 0) (hcov : U ⊆ O ∪ Z)
    (hf : TendstoSmoothLocally (l : Filter ι) (O ∩ U) f (fun _ => 1)) :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => φ y • f n y) (fun y => φ y • (1 : GaugeAmbientAlgebra r s)) := by
  refine tendstoSmoothLocally_of_forall_mem_nhds hU fun x hx => ?_
  rcases hcov hx with h | h
  · exact ⟨O ∩ U, hf.isOpen, ⟨h, hx⟩, _,
      (tendstoSmoothLocally_const hf.isOpen (hφ.mono inter_subset_right)).smul hf,
      Eventually.of_forall fun _ _ _ => rfl⟩
  · exact ⟨Z, hZ, h, _, tendstoSmoothLocally_of_eqOn_limit (TendstoSmoothLocally.const hZ (0 : GaugeAmbientAlgebra r s)) (fun y hy => by simp [h0 y hy]),
      Eventually.of_forall fun _ y hy => by simp [h0 y hy]⟩
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 𝒜' : FiniteAtlas X}
  {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}

theorem transition_eq_of_refines (h : 𝒜'.Refines 𝒜 τ) (j m) : 𝒜.transition (τ j) (τ m) = 𝒜'.transition j m := by
  unfold FiniteAtlas.transition; rw [(h m).2.1, (h j).2.2]

theorem overlap_subset_of_refines (h : 𝒜'.Refines 𝒜 τ) (j m) : 𝒜'.overlap j m ⊆ 𝒜.overlap (τ j) (τ m) := by
  rintro x ⟨hx, hx'⟩
  refine ⟨?_, ?_⟩
  · have h1 := (𝒜.chart (τ j)).map_source ((h j).1 ((𝒜'.chart j).map_target hx))
    rwa [← (h j).2.1, (𝒜'.chart j).right_inv hx] at h1
  · rw [← (h j).2.2]; exact (h m).1 hx'

theorem chart_symm_transition (𝒜 : FiniteAtlas X) {j m} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap j m) :
    (𝒜.chart m).symm (𝒜.transition j m x) = (𝒜.chart j).symm x := (𝒜.chart m).left_inv hx.2

theorem transition_mem_chartTargetOver (𝒜 : FiniteAtlas X) {j m} {N : Set X} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap j m) (hN : x ∈ 𝒜.chartTargetOver N j) :
    𝒜.transition j m x ∈ 𝒜.chartTargetOver N m :=
  ⟨(𝒜.chart m).map_source hx.2, by rw [mem_preimage, chart_symm_transition 𝒜 hx]; exact hN.2⟩
end

end GlobalGaugeGluing
end MonopoleEquations
