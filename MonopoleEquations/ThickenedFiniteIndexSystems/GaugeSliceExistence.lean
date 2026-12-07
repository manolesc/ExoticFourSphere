import MonopoleEquations.ThickenedFiniteIndexSystems.GaugeActionDerivativeEstimates
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSliceExistence

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem exists_action_mem_closedBall_gaugeFixing_eq_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hW : 𝒢.IsWeaklyAdmissible) (z₀ : ℝ × X) (hz₀ : z₀ ∈ 𝒢.domain)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ N ∈ 𝓝 z₀, ∀ z ∈ N, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ Metric.closedBall z₀ ρ ∧
      𝒢.gaugeFixing z₀.1 z₀.2 (𝒢.action z.1 g z.2 - z₀.2) = 0 ∧ ‖(𝒢.equationAction g : Y →L[ℝ] Y)‖ ≤ 2 := by
  obtain ⟨t₀, x₀⟩ := z₀
  obtain ⟨hfin, hcompl⟩ := hW.finiteDimensional_ker_and_isCompl t₀ x₀ hz₀
  set d₀ := 𝒢.infinitesimalAction t₀ x₀ with hd₀
  set δ₀ := 𝒢.gaugeFixing t₀ x₀ with hδ₀
  have := hfin
  have hcc := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) d₀.ker
  set L0 := hcc.complement
  have hL0 : IsClosed (L0 : Set L) := hcc.isClosed_complement
  have hLc : IsCompl d₀.ker L0 := hcc.isCompl_complement
  set K := δ₀.ker
  have hK : IsClosed (K : Set X) := δ₀.isClosed_ker
  have : CompleteSpace L0 := hL0.completeSpace_coe
  have : CompleteSpace K := hK.completeSpace_coe
  let Φ : L × ℝ × X → X := fun z => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2
  let ι : (L0 × ℝ × K) →L[ℝ] L × ℝ × X :=
    L0.subtypeL.prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap K.subtypeL)
  let c₀ : L × ℝ × X := (0, 0, x₀)
  let pr : (L0 × ℝ × K) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ K).comp (ContinuousLinearMap.snd ℝ L0 (ℝ × K))
  let Ψ : L0 × ℝ × K → ℝ × X := fun p => (p.2.1, 𝒢.action p.2.1 (𝒢.expMap p.1) (x₀ + p.2.2))
  let D := fderiv ℝ Φ (0, t₀, x₀)
  let Ψ' : (L0 × ℝ × K) →L[ℝ] ℝ × X := pr.prod (D.comp ι)
  have hΦs : HasStrictFDerivAt Φ D (0, t₀, x₀) :=
    (hW.contDiff_action_expMap.contDiffAt).hasStrictFDerivAt (by simp)
  let p₀ : L0 × ℝ × K := (0, t₀, 0)
  have hιp : ι p₀ + c₀ = (0, t₀, x₀) := by simp [ι, p₀, c₀]
  have hΨeq : Ψ = fun p => (pr p, Φ (ι p + c₀)) := by
    funext p; simp [Ψ, pr, Φ, ι, c₀, add_comm]
  have hΨs : HasStrictFDerivAt Ψ Ψ' p₀ := by
    rw [hΨeq]
    refine pr.hasStrictFDerivAt.prodMk ?_
    have h1 : HasStrictFDerivAt (fun p => ι p + c₀) ι p₀ := ι.hasStrictFDerivAt.add_const c₀
    rw [← hιp] at hΦs
    exact hΦs.comp p₀ h1
  have hΨ' : ∀ p : L0 × ℝ × K, Ψ' p = (p.2.1, d₀ p.1 + p.2.2) := by
    intro p
    refine Prod.ext rfl ?_
    show D (ι p) = _
    exact fderiv_action_expMap_eq 𝒢 hW t₀ x₀ _ _ _
  have hinj : Ψ'.ker = ⊥ := by
    refine eq_bot_iff.2 fun p hp => ?_
    rw [LinearMap.mem_ker] at hp
    have hp' : Ψ' p = 0 := hp
    rw [hΨ'] at hp'
    obtain ⟨ξ, s, k⟩ := p
    simp only [Prod.mk_eq_zero] at hp'
    obtain ⟨rfl, hsum⟩ := hp'
    have hdeq : d₀ ξ = -(k : X) := eq_neg_of_add_eq_zero_left hsum
    have hdk : d₀ ξ ∈ K := by rw [hdeq]; exact K.neg_mem k.2
    have hdr : d₀ ξ ∈ d₀.range := ⟨ξ, rfl⟩
    have h0 : d₀ ξ = 0 := (Submodule.disjoint_def.1 hcompl.disjoint) _ hdr hdk
    have hξ : (ξ : L) = 0 := (Submodule.disjoint_def.1 hLc.disjoint) _ h0 ξ.2
    have hk : (k : X) = 0 := by rw [h0, zero_add] at hsum; exact hsum
    rw [Submodule.mem_bot]
    have e1 : ξ = 0 := Subtype.ext hξ
    have e2 : k = 0 := Subtype.ext hk
    rw [e1, e2]; rfl
  have hsurj : Ψ'.range = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨s, v⟩ := q
    have hv : v ∈ d₀.range ⊔ δ₀.ker := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
    obtain ⟨η, rfl⟩ := ha
    have hη : η ∈ d₀.ker ⊔ L0 := by rw [hLc.sup_eq_top]; trivial
    obtain ⟨η1, hη1, η2, hη2, rfl⟩ := Submodule.mem_sup.1 hη
    refine ⟨(⟨η2, hη2⟩, s, ⟨b, hb⟩), ?_⟩
    show Ψ' _ = _
    rw [hΨ']
    refine Prod.ext rfl ?_
    show d₀ η2 + b = v
    rw [← hab]
    have : d₀ η1 = 0 := hη1
    simp [map_add, this]
  let Eq := ContinuousLinearEquiv.ofBijective Ψ' hinj hsurj
  have hΨe : HasStrictFDerivAt Ψ (Eq : (L0 × ℝ × K) →L[ℝ] ℝ × X) p₀ := hΨs
  have hmap := hΨe.map_nhds_eq_of_equiv
  have hΨp₀ : Ψ p₀ = (t₀, x₀) := by simp [Ψ, p₀, hW.expMap_zero, hW.action_one]
  have hcont : ContinuousAt (fun ξ : L => (𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y)) 0 :=
    hW.contDiff_equationAction_expMap.continuous.continuousAt
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  have he1 : (𝒢.equationAction (𝒢.expMap 0) : Y →L[ℝ] Y) = 1 := by rw [hW.expMap_zero, map_one]; rfl
  have hN : Ψ '' Metric.ball p₀ (min ρ r₀) ∈ 𝓝 ((t₀, x₀) : ℝ × X) := by
    rw [← hΨp₀, ← hmap]; exact image_mem_map (Metric.ball_mem_nhds _ (lt_min hρ hr₀))
  refine ⟨_, hN, ?_⟩
  rintro _ ⟨⟨ξ, t, k⟩, hp, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq] at hp
  have hξ : dist ξ (0 : L0) < min ρ r₀ := lt_of_le_of_lt (le_max_left _ _) hp
  have ht : dist t t₀ < min ρ r₀ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hk : dist k (0 : K) < min ρ r₀ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hkn : ‖(k : X)‖ < min ρ r₀ := by
    rw [Subtype.dist_eq] at hk; simpa [dist_zero_right] using hk
  have hξn : dist (ξ : L) 0 < r₀ := by
    rw [Subtype.dist_eq] at hξ; exact lt_of_lt_of_le (by simpa using hξ) (min_le_right _ _)
  have hact : 𝒢.action t (𝒢.expMap ξ)⁻¹ (𝒢.action t (𝒢.expMap ξ) (x₀ + k)) = x₀ + k := by
    rw [← hW.action_mul, inv_mul_cancel, hW.action_one]
  refine ⟨(𝒢.expMap ξ)⁻¹, ?_, ?_, ?_⟩
  · show (t, 𝒢.action t (𝒢.expMap ξ)⁻¹ (𝒢.action t (𝒢.expMap ξ) (x₀ + k))) ∈ Metric.closedBall (t₀, x₀) ρ
    rw [hact, Metric.mem_closedBall, Prod.dist_eq]
    refine max_le (le_trans ht.le (min_le_left _ _)) ?_
    simp only
    rw [dist_self_add_left]
    exact le_trans hkn.le (min_le_left _ _)
  · show δ₀ (𝒢.action t (𝒢.expMap ξ)⁻¹ (𝒢.action t (𝒢.expMap ξ) (x₀ + k)) - x₀) = 0
    rw [hact, add_sub_cancel_left]
    exact k.2
  · rw [map_inv]
    refine norm_inv_le_two_of_norm_sub_one_le_half _ ?_
    have := hr₀' hξn
    rw [he1, dist_eq_norm] at this
    exact this.le

end GaugeSliceExistence
end MonopoleEquations
