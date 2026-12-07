import MonopoleEquations.GaugeRepresentations.SeedOrbitPolynomialExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.DefectPotentialExpansion
open MonopoleEquations

theorem isClosed_normalSlice : IsClosed normalSlice := by
  have : normalSlice = ⋂ ξ : InfinitesimalGaugeAlgebra 2 2, {φ : RepresentationSpace | ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne, φ⟫ = 0} := by ext; simp [normalSlice]
  rw [this]; exact isClosed_iInter fun ξ => isClosed_eq (by fun_prop) continuous_const

theorem smul_mem_normalSlice {φ : RepresentationSpace} (h : φ ∈ normalSlice) (c : ℝ) : c • φ ∈ normalSlice := fun ξ => by
  rw [real_inner_smul_right, h ξ, mul_zero]

theorem exists_local_sq_norm_le_seedOrbitPolynomial [Fact ExistsSeedCoordinates] :
    ∃ c > 0, ∃ d > 0, ∀ φ ∈ normalSlice, ‖φ‖ ≤ d → c * ‖φ‖ ^ 2 ≤ seedOrbitPolynomial (firstRepBasePointAtOne + φ) := by
  set K := sphere (0 : RepresentationSpace) 1 ∩ normalSlice with hKdef
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right isClosed_normalSlice
  obtain ⟨hQc, h3c, h4c⟩ := continuous_expansionTerms
  have hc0 : ∃ c0 > 0, ∀ ψ ∈ K, c0 ≤ expansionQuadraticTerm ψ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun ψ hψ => by rw [he] at hψ; exact absurd hψ (Set.notMem_empty _)⟩
    · obtain ⟨ψ0, hψ0, hmin⟩ := hK.exists_isMinOn hne hQc.continuousOn
      refine ⟨expansionQuadraticTerm ψ0, expansionQuadraticTerm_pos_of_mem_normalSlice hψ0.2 ?_, fun ψ hψ => hmin hψ⟩
      intro h0; have := hψ0.1; rw [h0, mem_sphere, dist_self] at this; norm_num at this
  obtain ⟨c0, hc0, hQ⟩ := hc0
  obtain ⟨B3, hB3⟩ := hK.exists_bound_of_continuousOn h3c.continuousOn
  obtain ⟨B4, hB4⟩ := hK.exists_bound_of_continuousOn h4c.continuousOn
  set B := |B3| + |B4| + 1 with hB
  have hBpos : 0 < B := by positivity
  have hR3 : ∀ ψ ∈ K, |expansionCubicTerm ψ| ≤ B := fun ψ hψ => by
    have := hB3 ψ hψ; rw [Real.norm_eq_abs] at this
    have := le_abs_self B3; have := abs_nonneg B4; linarith
  have hR4 : ∀ ψ ∈ K, |expansionQuarticTerm ψ| ≤ B := fun ψ hψ => by
    have := hB4 ψ hψ; rw [Real.norm_eq_abs] at this
    have := le_abs_self B4; have := abs_nonneg B3; linarith
  refine ⟨c0 / 2, by positivity, min 1 (c0 / (4 * B)), by positivity, fun φ hφ hd => ?_⟩
  rcases eq_or_ne φ 0 with h0 | h0
  · rw [h0, norm_zero]; simp only [add_zero]
    have := seedOrbitPolynomial_nonneg firstRepBasePointAtOne; nlinarith
  set r := ‖φ‖ with hr
  have hrpos : 0 < r := norm_pos_iff.mpr h0
  have hr1 : r ≤ 1 := hd.trans (min_le_left _ _)
  have hr2 : r ≤ c0 / (4 * B) := hd.trans (min_le_right _ _)
  set ψ := r⁻¹ • φ with hψ
  have hψK : ψ ∈ K := by
    refine ⟨?_, smul_mem_normalSlice hφ _⟩
    rw [mem_sphere, dist_zero_right, hψ, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hrpos.ne']
  have hφψ : φ = r • ψ := by rw [hψ, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  rw [hφψ, seedOrbitPolynomial_add_smul_eq]
  have q := hQ ψ hψK
  have a3 := abs_le.mp (hR3 ψ hψK)
  have a4 := abs_le.mp (hR4 ψ hψK)
  have hrB : r * B ≤ c0 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hr2; nlinarith
  have r2 : 0 < r ^ 2 := by positivity
  have r3 : 0 < r ^ 3 := by positivity
  have r4 : 0 < r ^ 4 := by positivity
  have t3 : -(r ^ 3 * B) ≤ r ^ 3 * expansionCubicTerm ψ := by nlinarith
  have hquartic : -(r ^ 4 * B) ≤ r ^ 4 * expansionQuarticTerm ψ := by nlinarith
  have e3 : r ^ 3 * B = r ^ 2 * (r * B) := by ring
  have e4 : r ^ 4 * B ≤ r ^ 2 * (r * B) := by
    have : r ^ 4 * B = r ^ 2 * (r * (r * B)) := by ring
    rw [this]; gcongr; nlinarith
  have : r ^ 2 * (r * B) ≤ r ^ 2 * (c0 / 4) := by gcongr
  nlinarith

theorem firstRepBasePointAtOne_mem_seedOrbit : firstRepBasePointAtOne ∈ seedOrbit := ⟨1, one_mem _, by rw [isQuaternionicUnitary_bifundamentalDoubletFirstRep.groupAction_one]; rfl⟩

theorem norm_firstRepBasePointAtOne_le_two : ‖firstRepBasePointAtOne‖ ≤ 2 := by
  have := norm_firstRepBasePointAtOne_sq; nlinarith [norm_nonneg firstRepBasePointAtOne]

theorem distSeedOrbit_le_norm_add_two (v : RepresentationSpace) : distSeedOrbit v ≤ ‖v‖ + 2 := by
  calc distSeedOrbit v ≤ dist v firstRepBasePointAtOne := infDist_le_dist_of_mem firstRepBasePointAtOne_mem_seedOrbit
    _ = ‖v - firstRepBasePointAtOne‖ := dist_eq_norm _ _
    _ ≤ ‖v‖ + ‖firstRepBasePointAtOne‖ := norm_sub_le _ _
    _ ≤ ‖v‖ + 2 := by linarith [norm_firstRepBasePointAtOne_le_two]

theorem continuous_distSeedOrbit : Continuous distSeedOrbit := continuous_infDist_pt _

theorem exists_sq_distSeedOrbit_le_seedOrbitPolynomial [Fact ExistsOrbitTubularNeighborhood] [Fact ExistsSeedCoordinates] [Fact NearSeedOrbitOfAlmostParallel] :
    ∃ K > 0, ∀ v, distSeedOrbit v ^ 2 ≤ K * seedOrbitPolynomial v := by
  obtain ⟨c, hc, d, hd, hloc⟩ := exists_local_sq_norm_le_seedOrbitPolynomial
  obtain ⟨δ₀, n, hδd, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) d hd
  have hδ : 0 < δ₀ := hT.radius_pos_and_le.1
  set F := closedBall (0 : RepresentationSpace) 4 ∩ {v | δ₀ ≤ distSeedOrbit v} with hF
  have hFc : IsCompact F :=
    (isCompact_closedBall 0 4).inter_right (isClosed_le continuous_const continuous_distSeedOrbit)
  have hp0 : ∃ p0 > 0, ∀ v ∈ F, p0 ≤ seedOrbitPolynomial v := by
    rcases F.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun v hv => by rw [he] at hv; exact absurd hv (Set.notMem_empty _)⟩
    · obtain ⟨vmin, hv0, hmin⟩ := hFc.exists_isMinOn hne continuous_seedOrbitPolynomial.continuousOn
      refine ⟨seedOrbitPolynomial vmin, lt_of_le_of_ne (seedOrbitPolynomial_nonneg vmin) fun h => ?_, fun v hv => hmin hv⟩
      have := distSeedOrbit_eq_zero_of_seedOrbitPolynomial_eq_zero h.symm
      have := hv0.2; simp only [mem_setOf_eq] at this; linarith
  obtain ⟨p0, hp0, hF0⟩ := hp0
  refine ⟨1 / c + 36 / p0 + 1, by positivity, fun v => ?_⟩
  have hP := seedOrbitPolynomial_nonneg v
  have k1 : 0 < 1 / c := by positivity
  have k2 : 0 < 36 / p0 := by positivity
  have hKP : ∀ a, a ≤ 1 / c + 36 / p0 + 1 → a * seedOrbitPolynomial v ≤ (1 / c + 36 / p0 + 1) * seedOrbitPolynomial v :=
    fun a ha => mul_le_mul_of_nonneg_right ha hP
  by_cases h1 : distSeedOrbit v < δ₀
  · obtain ⟨W, γ, -, hvW, -, hγ⟩ := hT.exists_smooth_local_slice_gauge v h1
    obtain ⟨hg, hφs, hφn⟩ := hγ v hvW
    set φ := bifundamentalDoubletFirstRep.groupAction (γ v) v - firstRepBasePointAtOne with hφ
    have he : bifundamentalDoubletFirstRep.groupAction (γ v) v = firstRepBasePointAtOne + φ := by rw [hφ]; abel
    have hdU : distSeedOrbit v = ‖φ‖ := by
      rw [← (hT.distSeedOrbit_invariant v).1 _ hg, he, (hT.apply_seed_add_of_mem_normalSlice φ hφs hφn).2]
    have hpol : seedOrbitPolynomial v = seedOrbitPolynomial (firstRepBasePointAtOne + φ) := by rw [← he, seedOrbitPolynomial_groupAction hg]
    have := hloc φ hφs (hφn.le.trans hδd)
    rw [← hpol, ← hdU] at this
    have h2 : distSeedOrbit v ^ 2 ≤ 1 / c * seedOrbitPolynomial v := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]; linarith
    linarith [hKP (1 / c) (by linarith)]
  push Not at h1
  by_cases h2 : ‖v‖ ≤ 4
  · have hvF : v ∈ F := ⟨by rw [mem_closedBall, dist_zero_right]; exact h2, h1⟩
    have hp := hF0 v hvF
    have hd6 : distSeedOrbit v ≤ 6 := by linarith [distSeedOrbit_le_norm_add_two v]
    have hd0 : 0 ≤ distSeedOrbit v := distSeedOrbit_nonneg v
    have h36 : distSeedOrbit v ^ 2 ≤ 36 / p0 * seedOrbitPolynomial v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
      have h36 : distSeedOrbit v ^ 2 ≤ 36 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h36 hp0.le]
    linarith [hKP (36 / p0) (by linarith)]
  · push Not at h2
    have hq := doubletFirstDefect_nonneg v
    have hpl : (‖v‖ ^ 2 - 3) ^ 2 ≤ seedOrbitPolynomial v := by
      rw [seedOrbitPolynomial]; nlinarith [sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 2‖]
    have hd0 : 0 ≤ distSeedOrbit v := distSeedOrbit_nonneg v
    have hdl : distSeedOrbit v ≤ ‖v‖ ^ 2 - 3 := by nlinarith [distSeedOrbit_le_norm_add_two v]
    have : distSeedOrbit v ^ 2 ≤ seedOrbitPolynomial v := by nlinarith
    linarith [hKP 1 (by linarith)]

end MonopoleEquations.DefectPotentialExpansion

namespace MonopoleEquations
open MonopoleEquations.DefectPotentialExpansion

theorem seedOrbitPolynomialBound [Fact ExistsOrbitTubularNeighborhood] [Fact ExistsSeedCoordinates] [Fact NearSeedOrbitOfAlmostParallel] : SeedOrbitPolynomialBound :=
  ⟨exists_sq_distSeedOrbit_le_seedOrbitPolynomial, continuous_seedOrbitPolynomial, seedOrbitPolynomial_nonneg, fun _ hg v => seedOrbitPolynomial_groupAction hg v, fun _ hp hN v => seedOrbitPolynomial_quaternionMul_of_normalizesImagI hp hN v⟩

instance instFactSeedOrbitPolynomialBound [Fact ExistsOrbitTubularNeighborhood] [Fact ExistsSeedCoordinates] [Fact NearSeedOrbitOfAlmostParallel] :
    Fact SeedOrbitPolynomialBound := ⟨seedOrbitPolynomialBound⟩

end MonopoleEquations
