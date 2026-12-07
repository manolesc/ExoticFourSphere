import MonopoleEquations.ThinTubeGluing.RadialGaugeOnTube
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem mem_ineffectiveKernel_of_groupAction_normalSlice {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    {a b : MatterSpace} (ha : a - firstRepBasePointAtOne ∈ normalSlice) (ha' : ‖a - firstRepBasePointAtOne‖ < δ₀) (hb : b - firstRepBasePointAtOne ∈ normalSlice) (hb' : ‖b - firstRepBasePointAtOne‖ < δ₀)
    (h : bifundamentalDoubletFirstRep.groupAction g b = a) : g ∈ ineffectiveKernel := by
  have := hT.eq_of_groupAction_seed_add_eq g hg (b - firstRepBasePointAtOne) hb (a - firstRepBasePointAtOne) ha hb' ha' (by simpa using h)
  exact ⟨hg, this.2.1⟩

theorem exists_unitary_gauge_into_normalSlice [Fact CoverCoordinateDeckProperties] [Fact LocallyConstantCocycleIsCoboundary] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {v : ℝ × ℝ → MatterSpace}
    (hv : ContDiff ℝ ∞ v) (hd : ∀ p, distSeedOrbit (v p) < δ₀) :
    ∃ G1 : ℝ × ℝ → GaugeAmbientAlgebra 2 2, ContDiff ℝ ∞ G1 ∧ (∀ p, G1 p ∈ unitary (GaugeAmbientAlgebra 2 2)) ∧
      ∀ p, bifundamentalDoubletFirstRep.groupAction (G1 p) (v p) - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction (G1 p) (v p) - firstRepBasePointAtOne‖ < δ₀ := by
  classical
  choose W γ hWo hmemW hγs hγ using fun p => hT.exists_smooth_local_slice_gauge (v p) (hd p)
  set O : ℝ × ℝ → Set (ℝ × ℝ) := fun p => v ⁻¹' W p with hOdef
  have hO : ∀ p, IsOpen (O p) := fun p => (hWo p).preimage hv.continuous
  set s : ℝ × ℝ → ℝ × ℝ → GaugeAmbientAlgebra 2 2 := fun i q => γ i (v q) with hsdef
  have hsU : ∀ i, ∀ q ∈ O i, s i q ∈ unitary (GaugeAmbientAlgebra 2 2) := fun i q hq => (hγ i _ hq).1
  have hsc : ∀ i, ∀ q ∈ O i, ContinuousAt (s i) q := fun i q hq =>
    ((hγs i).continuousOn.continuousAt ((hWo i).mem_nhds hq)).comp hv.continuous.continuousAt
  have hgam : ∀ i j, ∀ q ∈ O i ∩ O j, s i q * star (s j q) ∈ ineffectiveKernel := by
    intro i j q hq
    refine mem_ineffectiveKernel_of_groupAction_normalSlice hT (mul_mem (hsU i q hq.1) (Unitary.star_mem (hsU j q hq.2))) (hγ i _ hq.1).2.1
      (hγ i _ hq.1).2.2 (hγ j _ hq.2).2.1 (hγ j _ hq.2).2.2 ?_
    rw [bifundamentalDoubletFirstRep_groupAction_mul, groupAction_star_groupAction_of_mem_unitary (hsU j q hq.2)]
  let cc : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → gammaSubgroup := fun i j q =>
    if h : q ∈ O i ∩ O j then ⟨⟨s i q * star (s j q), mem_unitary_of_mem_ineffectiveKernel (hgam i j q h)⟩, hgam i j q h⟩ else 1
  have hcc : ∀ i j, ∀ q ∈ O i ∩ O j, ((cc i j q : unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra 2 2) = s i q * star (s j q) := by
    intro i j q h; simp only [cc]; rw [dif_pos h]
  have hlc : ∀ i j, ∀ p ∈ O i ∩ O j, ∀ᶠ q in 𝓝 p, cc i j q = cc i j p := by
    intro i j p hp
    have hcont : ContinuousAt (fun q => s i q * star (s j q)) p :=
      (hsc i p hp.1).mul (continuous_star.continuousAt.comp (hsc j p hp.2))
    have h1 : ∀ᶠ q in 𝓝 p, s i q * star (s j q) ∈ ball (s i p * star (s j p)) 2 :=
      hcont (ball_mem_nhds _ (by norm_num))
    filter_upwards [h1, ((hO i).inter (hO j)).mem_nhds hp] with q hq hq'
    rw [mem_ball, dist_eq_norm] at hq
    have := ((ineffectiveKernel_properties.2.2 _ (hgam i j q hq')).2.2.2.2.1 _ (hgam i j p hp)).2 hq
    apply Subtype.ext; apply Subtype.ext
    rw [hcc i j q hq', hcc i j p hp, this]
  have hcoc : ∀ i j k, ∀ p ∈ O i ∩ O j ∩ O k, cc i j p * cc j k p = cc i k p := by
    intro i j k p hp
    apply Subtype.ext; apply Subtype.ext
    simp only [Subgroup.coe_mul, Submonoid.coe_mul]
    rw [hcc i j p ⟨hp.1.1, hp.1.2⟩, hcc j k p ⟨hp.1.2, hp.2⟩, hcc i k p ⟨hp.1.1, hp.2⟩, mul_assoc,
      ← mul_assoc (star (s j p)), (Unitary.mem_iff.1 (hsU j p hp.1.2)).1, one_mul]
  obtain ⟨η, hηl, hηc⟩ := (Fact.out : LocallyConstantCocycleIsCoboundary) (ℝ × ℝ) gammaSubgroup (ℝ × ℝ) O cc hO (fun p => ⟨p, hmemW p⟩) hlc hcoc
  set E : ℝ × ℝ → ℝ × ℝ → GaugeAmbientAlgebra 2 2 := fun i q => ((η i q : unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra 2 2) with hEdef
  have hEu : ∀ i q, E i q ∈ unitary (GaugeAmbientAlgebra 2 2) := fun i q => (η i q : unitary (GaugeAmbientAlgebra 2 2)).2
  have hEg : ∀ i q, E i q ∈ ineffectiveKernel := fun i q => (η i q).2
  have hind : ∀ i j, ∀ q ∈ O i ∩ O j, star (E i q) * s i q = star (E j q) * s j q := by
    intro i j q hq
    have h1 : s i q * star (s j q) * E j q = E i q := by
      have := congrArg (fun z : gammaSubgroup => ((z : unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra 2 2)) (hηc i j q hq)
      simpa [hcc i j q hq, E] using this
    rw [← h1]
    simp only [star_mul, star_star, mul_assoc, (Unitary.mem_iff.1 (hsU i q hq.1)).1, mul_one]
  refine ⟨fun q => star (E q q) * s q q, ?_, fun q => mul_mem (Unitary.star_mem (hEu q q)) (hsU q q (hmemW q)), ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro q0
    have hev : ∀ᶠ q in 𝓝 q0, star (E q q) * s q q = star (E q0 q0) * s q0 q := by
      filter_upwards [(hO q0).mem_nhds (hmemW q0), hηl q0 q0 (hmemW q0)] with q hq hη
      rw [hind q q0 q ⟨hmemW q, hq⟩]; simp only [hEdef, hη]
    have hat : ContDiffAt ℝ ∞ (fun q => star (E q0 q0) * s q0 q) q0 :=
      contDiffAt_const.mul (((hγs q0).contDiffAt ((hWo q0).mem_nhds (hmemW q0))).comp q0 hv.contDiffAt)
    exact hat.congr_of_eventuallyEq hev
  · intro p
    rw [bifundamentalDoubletFirstRep_groupAction_mul, groupAction_eq_one_of_mem_ineffectiveKernel ((ineffectiveKernel_properties.2.2 _ (hEg p p)).1)]
    exact (hγ p (v p) (hmemW p)).2

end TubeNormalForm
end MonopoleEquations
