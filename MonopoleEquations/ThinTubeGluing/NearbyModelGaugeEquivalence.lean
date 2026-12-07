import MonopoleEquations.ThinTubeGluing.GaugeExtensionOnOpenBox
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace OpenBoxGaugeCover

theorem contDiff_complexEmbedding [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ complexEmbedding := by
  obtain ⟨-, -, -, -, -, -, -, hpt0, -, hpt, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have e : complexEmbedding = (fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2) ∘ (fun u => (u, (0 : ℝ), (0 : ℝ))) :=
    funext fun u => (hpt0 u).symm
  rw [e]
  exact hpt.comp (contDiff_id.prodMk contDiff_const)

theorem false_of_not_gaugeEquivalent_of_norm_le [Fact GaugeTransformLimitRegularity] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] [Fact CoverCoordinateDeckProperties] {δ : ℝ} (hS : StabilizerConstantOfSmallDefect δ)
    {zi zj : ℂ → FieldSpace} (hzi : ContDiff ℝ ∞ zi) (hzj : ContDiff ℝ ∞ zj) (hne : ¬ GaugeEquivalent zi zj)
    {u₀ : ℂ} (hu₀ : framedDistSeedOrbit (complexEmbedding u₀) (zj u₀).snd ≤ δ)
    (G : ℕ → RealFourSpace → GaugeAmbientAlgebra 2 2) (hG : ∀ n : ℕ, IsSmoothUnitaryOn (G n) (tube n))
    (hGb : ∀ n : ℕ, ∀ x ∈ box 1 ((n : ℝ) - 1), ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G n) (pullback zi) x - pullback zj x‖ ≤ 2 / ((n : ℝ) + 1)) :
    False := by
  have hUp := (Fact.out : PlaneLiftCompatibility)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGam⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨hci, -⟩ := hUp zi hzi
  obtain ⟨hcj, -⟩ := hUp zj hzj
  obtain ⟨-, -, -, hga, -⟩ := hUp zi hzi
  choose h hhU hhe using exists_gauge_eqOn_openBox_of_approx hci hcj G hG hGb
  have hd : framedDistSeedOrbit (complexEmbedding u₀) (pullback zj (complexEmbedding u₀)).snd ≤ δ := by simp only [pullback, complexCoord_complexEmbedding]; exact hu₀
  obtain ⟨M, hM⟩ := exists_nat_gt (threeHalvesRadius (complexEmbedding u₀))
  have hx₀ : ∀ m : ℕ, M ≤ m → complexEmbedding u₀ ∈ openBox (m : ℝ) := fun m hm =>
    ⟨by rw [complexEmbedding_apply_one]; simp, by rw [complexEmbedding_apply_three]; simp, hM.trans_le (by exact_mod_cast hm)⟩
  have hti : ∀ z : ℂ → FieldSpace, ∀ x t : RealFourSpace, t 0 = 0 → t 2 = 0 → pullback z (x + t) = pullback z x :=
    fun z _ _ h0 h2 => pullback_add_eq_of_apply_zero_two z h0 h2
  have hinv : ∀ m : ℕ, M ≤ m → ∀ x ∈ openBox (m : ℝ), h m x = h m (complexEmbedding (planeComplexCoord x)) := fun m hm =>
    gauge_eq_comp_complexEmbedding_of_translation_invariant hS hci hcj (hti zi) (hti zj) (hx₀ m hm) (complexEmbedding_apply_one u₀) (complexEmbedding_apply_three u₀) hd (hhU m) (hhe m)
  have hrel : ∀ m m' : ℕ, M ≤ m → m ≤ m' → ∃ γ ∈ ineffectiveKernel, ∀ x ∈ openBox (m : ℝ), h m x = γ * h m' x := by
    intro m m' hm hmm'
    have hsub : openBox (m : ℝ) ⊆ openBox (m' : ℝ) := openBox_mono (by exact_mod_cast hmm')
    exact exists_mem_ineffectiveKernel_eq_mul_of_eqOn hS (isOpen_openBox _) (convex_openBox _).isPreconnected hci.contDiffOn hcj.contDiffOn (hx₀ m hm) hd
      (hhU m) (isSmoothUnitaryOn_mono (hhU m') hsub) (hhe m) (fun x hx => hhe m' (hsub hx))
  have hun : ∀ γ ∈ ineffectiveKernel, γ ∈ unitary (GaugeAmbientAlgebra 2 2) := fun γ hγ => hγ.1
  have hcen : ∀ γ ∈ ineffectiveKernel, ∀ g : GaugeAmbientAlgebra 2 2, γ * g = g * γ := fun γ hγ => (hGam γ hγ).2.1
  let k : ℕ → ℂ → GaugeAmbientAlgebra 2 2 := fun m u => h m (complexEmbedding u) * star (h m (complexEmbedding u₀)) * h M (complexEmbedding u₀)
  have claim1 : ∀ m m' : ℕ, M ≤ m → m ≤ m' → ∀ u, complexEmbedding u ∈ openBox (m : ℝ) → k m u = k m' u := by
    intro m m' hm hmm' u hu
    obtain ⟨γ, hγ, hγh⟩ := hrel m m' hm hmm'
    show h m (complexEmbedding u) * star (h m (complexEmbedding u₀)) * h M (complexEmbedding u₀) =
      h m' (complexEmbedding u) * star (h m' (complexEmbedding u₀)) * h M (complexEmbedding u₀)
    rw [hγh _ hu, hγh _ (hx₀ m hm), star_mul]
    have e : γ * h m' (complexEmbedding u) * (star (h m' (complexEmbedding u₀)) * star γ) =
        h m' (complexEmbedding u) * star (h m' (complexEmbedding u₀)) := by
      rw [hcen γ hγ, mul_assoc, ← mul_assoc γ, hcen γ hγ (star _), mul_assoc,
        Unitary.mul_star_self_of_mem (hun γ hγ), mul_one]
    rw [e]
  have claim2 : ∀ m : ℕ, M ≤ m → ∃ γ ∈ ineffectiveKernel, ∀ x ∈ openBox (m : ℝ), k m (planeComplexCoord x) = γ * h m x := by
    intro m hm
    obtain ⟨γ, hγ, hγh⟩ := hrel M m le_rfl hm
    refine ⟨γ, hγ, fun x hx => ?_⟩
    show h m (complexEmbedding (planeComplexCoord x)) * star (h m (complexEmbedding u₀)) * h M (complexEmbedding u₀) = γ * h m x
    rw [hγh _ (hx₀ M le_rfl), ← hinv m hm x hx, mul_assoc, ← mul_assoc (star _), ← hcen γ hγ (star _),
      mul_assoc, Unitary.star_mul_self_of_mem ((hhU m).mem_unitary _ (hx₀ m hm)), mul_one, ← hcen γ hγ]
  let mf : ℂ → ℕ := fun u => max M (⌈threeHalvesRadius (complexEmbedding u)⌉₊ + 1)
  have hmem : ∀ u, complexEmbedding u ∈ openBox (mf u : ℝ) := by
    intro u
    refine ⟨by rw [complexEmbedding_apply_one]; simp, by rw [complexEmbedding_apply_three]; simp, ?_⟩
    have h1 : threeHalvesRadius (complexEmbedding u) ≤ ⌈threeHalvesRadius (complexEmbedding u)⌉₊ := Nat.le_ceil _
    have h2 : ((⌈threeHalvesRadius (complexEmbedding u)⌉₊ + 1 : ℕ) : ℝ) ≤ (mf u : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith
  let K : ℂ → GaugeAmbientAlgebra 2 2 := fun u => k (mf u) u
  have claimK : ∀ m : ℕ, M ≤ m → ∀ u, complexEmbedding u ∈ openBox (m : ℝ) → K u = k m u := by
    intro m hm u hu
    rcases le_total (mf u) m with hle | hle
    · exact claim1 (mf u) m (le_max_left _ _) hle u (hmem u)
    · exact (claim1 m (mf u) hm hle u hu).symm
  have hlift := contDiff_complexEmbedding
  have hK : ContDiff ℝ ∞ K := by
    rw [contDiff_iff_contDiffAt]
    intro u
    have hD : IsOpen (complexEmbedding ⁻¹' openBox (mf u : ℝ)) := (isOpen_openBox _).preimage hlift.continuous
    have hk : ContDiffOn ℝ ∞ (k (mf u)) (complexEmbedding ⁻¹' openBox (mf u : ℝ)) :=
      (((hhU (mf u)).contDiffOn.comp hlift.contDiffOn (fun v hv => hv)).mul contDiffOn_const).mul
        contDiffOn_const
    have hev : K =ᶠ[𝓝 u] k (mf u) :=
      Filter.eventually_of_mem (hD.mem_nhds (hmem u)) fun v hv => claimK (mf u) (le_max_left _ _) v hv
    exact (hk.contDiffAt (hD.mem_nhds (hmem u))).congr_of_eventuallyEq hev
  have hIsG : IsSmoothUnitaryGauge univ K := by
    refine ⟨hK.contDiffOn, fun u _ => ?_⟩
    show h (mf u) (complexEmbedding u) * star (h (mf u) (complexEmbedding u₀)) * h M (complexEmbedding u₀) ∈ unitary (GaugeAmbientAlgebra 2 2)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ ((hhU _).mem_unitary _ (hmem u))
      (Unitary.star_mem ((hhU _).mem_unitary _ (hx₀ _ (le_max_left _ _))))) ((hhU M).mem_unitary _ (hx₀ M le_rfl))
  apply hne
  refine ⟨K, hIsG, funext fun u => ?_⟩
  obtain ⟨γ, hγ, hγk⟩ := claim2 (mf u) (le_max_left _ _)
  have hev : (fun x => K (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding u)] (fun x => γ * h (mf u) x) :=
    Filter.eventually_of_mem ((isOpen_openBox _).mem_nhds (hmem u)) fun x hx => by
      show K (planeComplexCoord x) = γ * h (mf u) x
      rw [claimK (mf u) (le_max_left _ _) (planeComplexCoord x) (complexEmbedding_complexCoord_mem_openBox hx), hγk x hx]
  obtain ⟨-, -, -, hgam⟩ := fieldGaugeTransform_smooth_affine_comp_kernel (isOpen_openBox (mf u : ℝ)) hci.contDiffOn (hhU (mf u))
  calc zj u = pullback zj (complexEmbedding u) := by simp only [pullback, complexCoord_complexEmbedding]
    _ = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (h (mf u)) (pullback zi) (complexEmbedding u) := (hhe (mf u) (hmem u)).symm
    _ = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => γ * h (mf u) x) (pullback zi) (complexEmbedding u) := (hgam γ hγ (hmem u)).symm
    _ = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => K (planeComplexCoord x)) (pullback zi) (complexEmbedding u) := (fieldGaugeTransform_congr_of_eventuallyEq branchedCoverMetric.orthonormalFrame _ hev).symm
    _ = pullback (planarGaugeAction branchedCoverMetric K zi) (complexEmbedding u) := by rw [hga K hIsG]
    _ = planarGaugeAction branchedCoverMetric K zi u := by simp only [pullback, complexCoord_complexEmbedding]

end OpenBoxGaugeCover
end MonopoleEquations
