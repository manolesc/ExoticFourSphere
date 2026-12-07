import MonopoleEquations.GaugeRepresentations.FreeOrbitNearestPoint
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.FreeOrbitSlice
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_stabilizer_near_of_norm_groupAction_sub_lt {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ : V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m > 0, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ‖P.groupAction g v₀ - v₀‖ < m →
      ∃ k ∈ unitary (GaugeAmbientAlgebra r s), P.groupAction k v₀ = v₀ ∧ ‖star k * g - 1‖ < ρ := by
  let C : Set (GaugeAmbientAlgebra r s) := (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) ∩
    ⋂ k ∈ unitary (GaugeAmbientAlgebra r s), ⋂ (_ : P.groupAction k v₀ = v₀), {g | ρ ≤ ‖star k * g - 1‖}
  have hCc : IsCompact C := isCompact_coe_unitary.inter_right
    (isClosed_biInter fun k _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  have hc : Continuous P.groupAction := h.contDiff_groupAction.continuous
  have hf : Continuous fun g : GaugeAmbientAlgebra r s => ‖P.groupAction g v₀ - v₀‖ :=
    ((hc.clm_apply continuous_const).sub continuous_const).norm
  have memC : ∀ g ∈ unitary (GaugeAmbientAlgebra r s),
      (∀ k ∈ unitary (GaugeAmbientAlgebra r s), P.groupAction k v₀ = v₀ → ρ ≤ ‖star k * g - 1‖) → g ∈ C :=
    fun g hg hk => ⟨hg, Set.mem_iInter₂.2 fun k hk' => Set.mem_iInter.2 fun hk'' => hk k hk' hk''⟩
  rcases C.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun g hg _ => ?_⟩
    by_contra hcon
    push Not at hcon
    have := memC g hg hcon
    rw [hE] at this
    exact this
  · obtain ⟨g₁, hg₁, hmin⟩ := hCc.exists_isMinOn hne hf.continuousOn
    refine ⟨‖P.groupAction g₁ v₀ - v₀‖, ?_, fun g hg hlt => ?_⟩
    · refine norm_pos_iff.2 fun h0 => ?_
      have h1 : ρ ≤ ‖star g₁ * g₁ - 1‖ :=
        Set.mem_iInter.1 (Set.mem_iInter₂.1 hg₁.2 g₁ hg₁.1) (sub_eq_zero.1 h0)
      rw [Unitary.star_mul_self_of_mem hg₁.1, sub_self, norm_zero] at h1
      linarith
    · by_contra hcon
      push Not at hcon
      exact absurd (isMinOn_iff.1 hmin g (memC g hg hcon)) (not_le.2 hlt)

theorem exists_pos_eq_and_groupAction_eq_one_of_mem_slice (hC : UnitaryChartSmoothLocalInverse) {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (v₀ : V)
    (hstab : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), P.groupAction g v₀ = v₀ → P.groupAction g = 1) {ε : ℝ} (hε : 0 < ε)
    (hinj : ∀ η η' ψ ψ', ‖η‖ < ε → ‖η'‖ < ε → ψ ∈ P.slice v₀ → ψ' ∈ P.slice v₀ → ‖ψ‖ < ε → ‖ψ'‖ < ε →
      P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η) (v₀ + ψ) = P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η') (v₀ + ψ') → η = η' ∧ ψ = ψ') :
    ∃ δu > 0, δu ≤ ε ∧ ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ φ ∈ P.slice v₀, ∀ φ' ∈ P.slice v₀, ‖φ‖ < δu →
      ‖φ'‖ < δu → P.groupAction g (v₀ + φ) = v₀ + φ' → φ' = φ ∧ P.groupAction g = 1 := by
  obtain ⟨-, hc0, -, -, lg, hlgC, hlg1, hlg⟩ := hC r s
  have hcont : ContinuousAt lg 1 := hlgC.continuousOn.continuousAt (Metric.ball_mem_nhds 1 one_pos)
  obtain ⟨ρ0, hρ0, hρ0'⟩ := Metric.continuousAt_iff.1 hcont ε hε
  obtain ⟨m, hm, hmk⟩ := exists_stabilizer_near_of_norm_groupAction_sub_lt h v₀ (lt_min hρ0 one_pos)
  refine ⟨min ε (m / 2), lt_min hε (half_pos hm), min_le_left _ _,
    fun g hg φ hφ φ' hφ' h1 h2 he => ?_⟩
  have hδ1 := min_le_left ε (m / 2)
  have hδ2 := min_le_right ε (m / 2)
  have e0 : P.groupAction g v₀ + P.groupAction g φ = v₀ + φ' := by rw [← map_add]; exact he
  have e1 : P.groupAction g v₀ - v₀ = φ' - P.groupAction g φ := by
    calc P.groupAction g v₀ - v₀ = (P.groupAction g v₀ + P.groupAction g φ) - v₀ - P.groupAction g φ := by abel
      _ = (v₀ + φ') - v₀ - P.groupAction g φ := by rw [e0]
      _ = φ' - P.groupAction g φ := by abel
  have hsmall : ‖P.groupAction g v₀ - v₀‖ < m := by
    rw [e1]
    calc ‖φ' - P.groupAction g φ‖ ≤ ‖φ'‖ + ‖P.groupAction g φ‖ := norm_sub_le _ _
      _ = ‖φ'‖ + ‖φ‖ := by rw [h.norm_groupAction hg]
      _ < m := by linarith
  obtain ⟨k, hk, hkv, hkg⟩ := hmk g hg hsmall
  have hsk : P.groupAction (star k) = 1 := by
    refine hstab _ (Unitary.star_mem hk) ?_
    conv_lhs => rw [← hkv]
    show (P.groupAction (star k) * P.groupAction k) v₀ = v₀
    rw [h.groupAction_star_mul_self hk, ContinuousLinearMap.one_apply]
  obtain ⟨hh, hhdef⟩ : ∃ hh, hh = star k * g := ⟨_, rfl⟩
  have hhU : hh ∈ unitary (GaugeAmbientAlgebra r s) := hhdef ▸ mul_mem (Unitary.star_mem hk) hg
  have hact : P.groupAction hh = P.groupAction g := by rw [hhdef, h.groupAction_mul, hsk, one_mul]
  have hball : hh ∈ Metric.ball (1 : GaugeAmbientAlgebra r s) 1 := by
    rw [Metric.mem_ball, dist_eq_norm, hhdef]; exact lt_of_lt_of_le hkg (min_le_right _ _)
  have hη : ‖lg hh‖ < ε := by
    have := hρ0' (x := hh) (by rw [dist_eq_norm, hhdef]; exact lt_of_lt_of_le hkg (min_le_left _ _))
    rwa [hlg1, dist_zero_right] at this
  have heq : P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (lg hh)) (v₀ + φ) = P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart 0) (v₀ + φ') := by
    rw [hlg hh hhU hball, hact, he, hc0, h.groupAction_one, ContinuousLinearMap.one_apply]
  obtain ⟨h0, hφφ⟩ := hinj _ _ _ _ hη (by rw [norm_zero]; exact hε) hφ hφ' (by linarith)
    (by linarith) heq
  refine ⟨hφφ.symm, ?_⟩
  rw [← hact, ← hlg hh hhU hball, h0, hc0, h.groupAction_one]

end MonopoleEquations.FreeOrbitSlice
