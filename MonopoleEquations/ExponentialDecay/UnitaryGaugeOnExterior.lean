import MonopoleEquations.ExponentialDecay.FarHalfPlaneGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FarHalfPlaneGauge
open PlanarFieldEquations SliceGaugeCoveringLift

variable (D : LocalSliceData) {Φ : ℂ → MatterSpace} {R L : ℝ}

theorem exists_unitaryActionKernel_mul_eq {w : ℂ} (hw : ‖w‖ = 1) (hRL : R ≤ L) {k k0 : ℂ → GaugeAmbientAlgebra 2 2}
    (hk : ContinuousOn k (openHalfPlane R w)) (hkg : ∀ z ∈ openHalfPlane R w, (z, k z) ∈ sliceGaugePairs D Φ Set.univ)
    (hk0 : ContinuousOn k0 (openHalfPlane L w)) (hk0g : ∀ z ∈ openHalfPlane L w, (z, k0 z) ∈ sliceGaugePairs D Φ Set.univ) :
    ∃ γ ∈ unitaryActionKernel, ∀ z ∈ openHalfPlane L w, γ * k z = k0 z := by
  obtain ⟨y, hy⟩ := openHalfPlane_nonempty (R := L) hw
  have hc : ∀ z ∈ openHalfPlane L w, k z * star (k0 z) = k y * star (k0 y) := fun z hz =>
    eq_of_mem_unitaryActionKernel_of_isPreconnected (convex_openHalfPlane L w).isPreconnected ((hk.mono (openHalfPlane_subset_of_le hRL w)).mul hk0.star)
      (fun x hx => mul_star_mem_unitaryActionKernel (hk0g x hx) (hkg x (openHalfPlane_subset_of_le hRL w hx))) hz hy
  refine ⟨star (k y * star (k0 y)), star_mem_unitaryActionKernel (mul_star_mem_unitaryActionKernel (hk0g y hy) (hkg y (openHalfPlane_subset_of_le hRL w hy))),
    fun z hz => ?_⟩
  rw [← hc z hz, star_mul, star_star, mul_assoc,
    Unitary.star_mul_self_of_mem (hkg z (openHalfPlane_subset_of_le hRL w hz)).2.1, mul_one]

theorem eq_of_mem_openHalfPlane_of_eqOn_far (hR : 0 < R) (hRL : R ≤ L) {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    {k k' k0 : ℂ → GaugeAmbientAlgebra 2 2}
    (hk : ContinuousOn k (openHalfPlane R w)) (hkg : ∀ z ∈ openHalfPlane R w, (z, k z) ∈ sliceGaugePairs D Φ Set.univ)
    (hk' : ContinuousOn k' (openHalfPlane R w')) (hkg' : ∀ z ∈ openHalfPlane R w', (z, k' z) ∈ sliceGaugePairs D Φ Set.univ)
    (e : ∀ z ∈ openHalfPlane L w, k z = k0 z) (e' : ∀ z ∈ openHalfPlane L w', k' z = k0 z)
    {z : ℂ} (hz : z ∈ openHalfPlane R w) (hz' : z ∈ openHalfPlane R w') : k z = k' z := by
  obtain ⟨y, hy, hy'⟩ := exists_mem_openHalfPlane_inter_of_mem L hR hw hw' hz hz'
  have hyR : y ∈ openHalfPlane R w ∩ openHalfPlane R w' := ⟨openHalfPlane_subset_of_le hRL w hy, openHalfPlane_subset_of_le hRL w' hy'⟩
  have hc := eq_of_mem_unitaryActionKernel_of_isPreconnected ((convex_openHalfPlane R w).inter (convex_openHalfPlane R w')).isPreconnected
    ((hk.mono Set.inter_subset_left).mul (hk'.mono Set.inter_subset_right).star)
    (fun x hx => mul_star_mem_unitaryActionKernel (hkg' x hx.2) (hkg x hx.1)) ⟨hz, hz'⟩ hyR
  have h1 : k y * star (k' y) = 1 := by
    have : k' y = k y := (e' y hy').trans (e y hy).symm
    rw [this]; exact Unitary.mul_star_self_of_mem (hkg y hyR.1).2.1
  exact eq_of_mul_star_eq_one (hkg' z hz').2.1 (hc.trans h1)

theorem tendsto_norm_cocompact_atTop_complex : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := by
  rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_cobounded_atTop

theorem tendsto_smul_ray_cocompact {w : ℂ} (hw : ‖w‖ = 1) (s : ℝ) (hs : |s| = 1) :
    Tendsto (fun t : ℝ => s • t • w) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards with t
  rw [norm_smul, norm_smul, hw, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, hs, one_mul]
  exact le_abs_self t

end FarHalfPlaneGauge
open FarHalfPlaneGauge SliceGaugeCoveringLift PlanarFieldEquations

theorem existsUnitaryGaugeOnExterior_of_unitaryGaugeOnConvex [Fact ExistsPointwiseUnitaryGauge] [Fact UnitaryGaugeOnConvex] [Fact FrameChangeActionProperties] : ExistsUnitaryGaugeOnExterior := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, h1, h2, κ, hκs, hκ1, hκ⟩ := (Fact.out : ExistsPointwiseUnitaryGauge)
  let D : LocalSliceData := ⟨δ₁, C₁, κ, hδ₁, hC₁, h1, h2, hκs, hκ⟩
  obtain ⟨δc, hδc, Cc, hCc, hconv⟩ := (Fact.out : UnitaryGaugeOnConvex)
  obtain ⟨-, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hCc0 : 0 < Cc := by linarith
  refine ⟨min δc (C₁ * δ₁ / Cc), lt_min hδc (by positivity), Cc, hCc, ?_⟩
  intro δ hδ R hR Φ hΦ hEq hlim
  have hδc' : δ ≤ δc := hδ.trans (min_le_left _ _)
  have hCδ : Cc * δ ≤ C₁ * δ₁ := by
    have := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ hCc0] at this; linarith
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, ∀ z : ℂ, L₀ ≤ ‖z‖ → Φ z ∈ ball basePointSpinor δ₁ := by
    have := hlim (ball_mem_nhds basePointSpinor hδ₁)
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at this
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 this
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.1 ht
    exact ⟨a, fun z hz => hsub (ha _ hz)⟩
  set L := max L₀ R with hLdef
  have hRL : R ≤ L := le_max_right _ _
  have hL0 : 0 < L := lt_of_lt_of_le hR hRL
  let k0 : ℂ → GaugeAmbientAlgebra 2 2 := fun z => κ (Φ z)
  have hfar : ∀ z : ℂ, L < ‖z‖ → Φ z ∈ ball basePointSpinor δ₁ := fun z hz =>
    hL₀ z (le_trans (le_max_left _ _) hz.le)
  have hΦc : ContinuousOn Φ (openExterior R) := hΦ.continuousOn
  have hk0g : ∀ z : ℂ, L < ‖z‖ → (z, k0 z) ∈ sliceGaugePairs D Φ Set.univ := by
    intro z hz
    have hb := hfar z hz
    have hb2 : Φ z ∈ ball basePointSpinor (2 * δ₁) := ball_subset_ball (by linarith) hb
    refine ⟨trivial, (hκ _ hb2).1, inSlice_mono (hκ _ hb2).2 (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
    rw [mem_ball, dist_eq_norm] at hb; exact hb.le
  have hk0c : ∀ w : ℂ, ‖w‖ = 1 → ContinuousOn k0 (openHalfPlane L w) := by
    intro w hw
    refine hκs.continuousOn.comp (hΦc.mono ((openHalfPlane_subset_of_le hRL w).trans (openHalfPlane_subset_openExterior hw))) fun z hz => ?_
    exact ball_subset_ball (by linarith) (hfar z (lt_norm_of_mem_openHalfPlane hw hz))
  have hK : ∀ w : ℂ, ∃ k : ℂ → GaugeAmbientAlgebra 2 2, ‖w‖ = 1 → IsSmoothUnitaryGauge (openHalfPlane R w) k ∧
      (∀ z ∈ openHalfPlane R w, InSlice (Cc * δ) (bifundamentalDoubletFirstRep.groupAction (k z) (Φ z))) ∧ ∀ z ∈ openHalfPlane L w, k z = k0 z := by
    intro w
    by_cases hw : ‖w‖ = 1
    swap
    · exact ⟨fun _ => 1, fun h => (hw h).elim⟩
    obtain ⟨k, hkG, hkS⟩ := hconv (openHalfPlane R w) Φ δ (isOpen_openHalfPlane R w) (convex_openHalfPlane R w) (hΦ.mono (openHalfPlane_subset_openExterior hw))
      hδc' fun z hz => (hEq z (openHalfPlane_subset_openExterior hw hz)).1
    have hkg : ∀ z ∈ openHalfPlane R w, (z, k z) ∈ sliceGaugePairs D Φ Set.univ := fun z hz =>
      ⟨trivial, hkG.mem_unitary z hz, inSlice_mono (hkS z hz) hCδ⟩
    obtain ⟨γ, hγ, hγk⟩ := exists_unitaryActionKernel_mul_eq D hw hRL hkG.contDiffOn.continuousOn hkg (hk0c w hw)
      fun z hz => hk0g z (lt_norm_of_mem_openHalfPlane hw hz)
    refine ⟨fun z => γ * k z, fun _ => ⟨⟨contDiffOn_const.mul hkG.contDiffOn,
      fun z hz => Submonoid.mul_mem _ hγ.1 (hkG.mem_unitary z hz)⟩, fun z hz => ?_, hγk⟩⟩
    show InSlice _ (bifundamentalDoubletFirstRep.groupAction (γ * k z) (Φ z))
    rw [groupAction_mul, hγ.2, ContinuousLinearMap.one_apply]; exact hkS z hz
  choose K hK using hK
  let g : ℂ → GaugeAmbientAlgebra 2 2 := fun z => K (direction z) z
  have hdir : ∀ z ∈ openExterior R, ‖direction z‖ = 1 := fun z hz => norm_direction (norm_pos_iff.1 (lt_trans hR hz))
  have hmem : ∀ z ∈ openExterior R, z ∈ openHalfPlane R (direction z) := fun z hz => mem_openHalfPlane_direction hR.le hz
  have hKg : ∀ w : ℂ, ‖w‖ = 1 → ∀ z ∈ openHalfPlane R w, (z, K w z) ∈ sliceGaugePairs D Φ Set.univ := fun w hw z hz =>
    ⟨trivial, (hK w hw).1.mem_unitary z hz, inSlice_mono ((hK w hw).2.1 z hz) hCδ⟩
  have hagree : ∀ w w' : ℂ, ‖w‖ = 1 → ‖w'‖ = 1 → ∀ z ∈ openHalfPlane R w, z ∈ openHalfPlane R w' → K w z = K w' z :=
    fun w w' hw hw' z hz hz' => eq_of_mem_openHalfPlane_of_eqOn_far D hR hRL hw hw' (hK w hw).1.contDiffOn.continuousOn (hKg w hw)
      (hK w' hw').1.contDiffOn.continuousOn (hKg w' hw') (hK w hw).2.2 (hK w' hw').2.2 hz hz'
  have hloc : ∀ z ∈ openExterior R, g =ᶠ[𝓝 z] K (direction z) := by
    intro z hz
    filter_upwards [(isOpen_openHalfPlane R (direction z)).mem_nhds (hmem z hz)] with y hy
    have hyE : y ∈ openExterior R := openHalfPlane_subset_openExterior (hdir z hz) hy
    exact hagree _ _ (hdir y hyE) (hdir z hz) y (hmem y hyE) hy
  have hgs : ContDiffOn ℝ ∞ g (openExterior R) := fun z hz =>
    (((hK _ (hdir z hz)).1.contDiffOn.contDiffAt ((isOpen_openHalfPlane R _).mem_nhds (hmem z hz))).congr_of_eventuallyEq
      (hloc z hz)).contDiffWithinAt
  have hgu : ∀ z ∈ openExterior R, g z ∈ unitary (GaugeAmbientAlgebra 2 2) := fun z hz => (hK _ (hdir z hz)).1.mem_unitary z (hmem z hz)
  have hgS : ∀ z ∈ openExterior R, InSlice (Cc * δ) (bifundamentalDoubletFirstRep.groupAction (g z) (Φ z)) := fun z hz =>
    (hK _ (hdir z hz)).2.1 z (hmem z hz)
  have hgg : ∀ z ∈ openExterior R, (z, g z) ∈ sliceGaugePairs D Φ Set.univ := fun z hz =>
    ⟨trivial, hgu z hz, inSlice_mono (hgS z hz) hCδ⟩
  have hglim : Tendsto g (cocompact ℂ) (𝓝 1) := by
    have h1 : Tendsto k0 (cocompact ℂ) (𝓝 1) := by
      have := ((hκs.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_self (by positivity)))).tendsto).comp hlim
      rwa [hκ1] at this
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop_complex.eventually_gt_atTop L] with z hz
    have hzE : z ∈ openExterior R := lt_of_le_of_lt hRL hz
    exact ((hK _ (hdir z hzE)).2.2 z (mem_openHalfPlane_direction hL0.le hz)).symm
  have hnegE : ∀ y ∈ openExterior R, -y ∈ openExterior R := fun y hy => by
    show R < ‖-y‖; rw [norm_neg]; exact hy
  have hgood' : ∀ y ∈ openExterior R, (y, imaginaryUnitGauge * g (-y) * star imaginaryUnitGauge) ∈ sliceGaugePairs D Φ Set.univ := by
    intro y hy
    refine ⟨trivial, Submonoid.mul_mem _ (Submonoid.mul_mem _ hn (hgu _ (hnegE y hy)))
      (Unitary.star_mem hn), ?_⟩
    have e : bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * g (-y) * star imaginaryUnitGauge) (Φ y) =
        bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (g (-y)) (Φ (-y))) := by
      rw [(hEq y hy).2, positiveAction_negationLift, positiveAction_negationLift, groupAction_mul, groupAction_mul]
      simp only [groupAction_quaternionMul, SliceGaugeCoveringLift.groupAction_star_groupAction_of_mem_unitary hn]
    show InSlice _ (bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * g (-y) * star imaginaryUnitGauge) (Φ y))
    rw [e]; exact inSlice_positiveAction_negationLift (hgg _ (hnegE y hy)).2.2
  have heqv : IsNegationEquivariantOn (openExterior R) g := by
    intro z hz
    have hw := hdir z hz
    have hSE : openHalfPlane R (direction z) ⊆ openExterior R := openHalfPlane_subset_openExterior hw
    let f : ℂ → GaugeAmbientAlgebra 2 2 := fun y => imaginaryUnitGauge * g (-y) * star imaginaryUnitGauge * star (g y)
    have hfc : ContinuousOn f (openHalfPlane R (direction z)) := by
      have hgc := hgs.continuousOn
      exact ((continuousOn_const.mul (hgc.comp continuousOn_neg fun y hy => hnegE y (hSE hy))).mul
        continuousOn_const).mul (hgc.mono hSE).star
    have hfG : ∀ y ∈ openHalfPlane R (direction z), f y ∈ unitaryActionKernel := fun y hy => mul_star_mem_unitaryActionKernel (hgg y (hSE hy)) (hgood' y (hSE hy))
    have hconst : ∀ t : ℝ, R < t → f (t • direction z) = f z := fun t ht =>
      eq_of_mem_unitaryActionKernel_of_isPreconnected (convex_openHalfPlane R _).isPreconnected hfc hfG (smul_mem_openHalfPlane hw ht) (hmem z hz)
    have hflim : Tendsto (fun t : ℝ => f (t • direction z)) atTop (𝓝 1) := by
      have hg1 : Tendsto (fun t : ℝ => g (t • direction z)) atTop (𝓝 1) := by
        have := hglim.comp (tendsto_smul_ray_cocompact hw 1 (by simp))
        simpa [Function.comp_def] using this
      have hg2 : Tendsto (fun t : ℝ => g (-(t • direction z))) atTop (𝓝 1) := by
        have := hglim.comp (tendsto_smul_ray_cocompact hw (-1) (by simp))
        simpa [Function.comp_def] using this
      have := ((tendsto_const_nhds (x := imaginaryUnitGauge)).mul hg2).mul (tendsto_const_nhds (x := star imaginaryUnitGauge))
        |>.mul hg1.star
      rw [mul_one, star_one, mul_one, Unitary.mul_star_self_of_mem hn] at this
      exact this
    have hf1 : f z = 1 := by
      have h2 : Tendsto (fun t : ℝ => f (t • direction z)) atTop (𝓝 (f z)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop R] with t ht; exact (hconst t ht).symm)
      exact tendsto_nhds_unique h2 hflim
    have e := eq_of_mul_star_eq_one (hgu z hz) hf1
    show g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)
    rw [← e, mul_assoc, Unitary.star_mul_self_of_mem hn, mul_one]
  exact ⟨g, ⟨hgs, hgu⟩, heqv, hglim, hgS⟩

instance instFactExistsUnitaryGaugeOnExterior [Fact ExistsPointwiseUnitaryGauge] [Fact UnitaryGaugeOnConvex] [Fact FrameChangeActionProperties] :
    Fact ExistsUnitaryGaugeOnExterior := ⟨existsUnitaryGaugeOnExterior_of_unitaryGaugeOnConvex⟩

end MonopoleEquations
