import MonopoleEquations.NeckSplicingLimits.NeckSphereJetEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.NeckSphereBounds
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_pos_le_norm_sub_of_finite {F : Set RealFourSpace} (hF : F.Finite) (b : RealFourSpace) : ∃ ε > 0, ∀ w ∈ F, w ≠ b → ε ≤ ‖w - b‖ := by
  have hc : IsClosed (F \ {b}) := (hF.diff).isClosed
  have hb : (F \ {b})ᶜ ∈ 𝓝 b := hc.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hb
  refine ⟨ε, hε, fun w hw hwb => ?_⟩
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have : w ∈ ball b ε := by rw [mem_ball, dist_eq_norm]; exact hlt
  exact hball this ⟨hw, hwb⟩

theorem isCompact_closedAnnulus (b : RealFourSpace) (a c : ℝ) : IsCompact {y : RealFourSpace | a ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ c} := by
  have : {y : RealFourSpace | a ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ c} = closedBall b c ∩ {y | a ≤ ‖y - b‖} := by
    ext y; simp [mem_closedBall, dist_eq_norm, and_comm]
  rw [this]
  exact (isCompact_closedBall b c).inter_right
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))

theorem exists_norm_le_on_large_rescaled_sphere (hC : TendstoSmoothLocallyProperties) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) [FiniteDimensional ℝ V]
    {ι : Type} {l : Filter ι} {χ : ι → RealFourSpace → V} {z : ι → RealFourSpace} {lam : ι → ℝ}
    {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hL : Tendsto L l (𝓝 L₀)) (h0 : L₀.IsInvertible)
    (hlam : ∀ᶠ n in l, 0 < lam n) {Kd : Set RealFourSpace} (hKd : Kd.Finite) {gv : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hU : EventuallyUnitaryLocally l gv Kdᶜ) {q : ℍ} (hq : ‖q‖ = 1) {ψ' : RealFourSpace → V}
    (hconv : TendstoSmoothLocally l Kdᶜ (fun n y => lam n ^ 2 • P.groupAction (gv n y) (P.quaternionMul q (χ n (z n + lam n • L n y))))
      ψ') :
    ∃ R₁, ∀ R ≥ R₁, ∃ M, ∀ᶠ n in l, ∀ x, ‖x - z n‖ = R * lam n → ‖χ n x‖ ≤ M / lam n ^ 2 := by
  obtain ⟨C, hC1, hLC⟩ := exists_bounded_preimage_of_tendsto_isInvertible hL h0
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.1 hKd.isBounded)
  refine ⟨C * (|B| + 1), fun R hR => ?_⟩
  have hCp : 0 < C := by linarith
  have hRC : |B| + 1 ≤ R / C := by rw [le_div_iff₀ hCp]; linarith
  set Sh := {y : RealFourSpace | R / C ≤ ‖y - 0‖ ∧ ‖y - 0‖ ≤ C * R}
  have hSh : Sh ⊆ Kdᶜ := fun y hy hyK => by
    have h1 := hB y hyK
    have h2 := hy.1
    rw [sub_zero] at h2
    linarith [le_abs_self B]
  obtain ⟨M, hM⟩ := exists_norm_le_of_tendstoSmoothLocally hC hconv hSh (isCompact_closedAnnulus 0 _ _)
  refine ⟨M, ?_⟩
  filter_upwards [hM, eventually_mem_unitary_of_isCompact hU hSh (isCompact_closedAnnulus 0 _ _), hLC, hlam] with n hMn hun hLn hln x hx
  obtain ⟨y, hy, hy1, hy2⟩ := hLn ((lam n)⁻¹ • (x - z n))
  have hw : ‖(lam n)⁻¹ • (x - z n)‖ = R := by
    rw [norm_smul, hx, norm_inv, Real.norm_eq_abs, abs_of_pos hln]; field_simp
  rw [hw] at hy1 hy2
  have hyS : y ∈ Sh := by
    refine ⟨?_, ?_⟩ <;> rw [sub_zero]
    · rw [div_le_iff₀ hCp]; linarith
    · exact hy1
  have hxy : z n + lam n • L n y = x := by
    rw [hy, smul_smul, mul_inv_cancel₀ hln.ne', one_smul]; abel
  have h1 := hMn y hyS
  rw [hxy, norm_smul, norm_groupAction_quaternionMul hP (hun y hyS) hq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem exists_norm_le_on_small_sphere_at_parent_scale (hC : TendstoSmoothLocallyProperties) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) [FiniteDimensional ℝ V]
    {ι : Type} {l : Filter ι} {χ : ι → RealFourSpace → V} {zu zv : ι → RealFourSpace} {lamu : ι → ℝ}
    {Lu : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hL : Tendsto Lu l (𝓝 L₀)) (h0 : L₀.IsInvertible)
    (hlam : ∀ᶠ n in l, 0 < lamu n) {Kd : Set RealFourSpace} (hKd : Kd.Finite) {gv : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hU : EventuallyUnitaryLocally l gv Kdᶜ) {q : ℍ} (hq : ‖q‖ = 1) {ψ' : RealFourSpace → V}
    (hconv : TendstoSmoothLocally l Kdᶜ
      (fun n y => lamu n ^ 2 • P.groupAction (gv n y) (P.quaternionMul q (χ n (zu n + lamu n • Lu n y)))) ψ')
    {att : RealFourSpace} {y : ι → RealFourSpace} (hy : Tendsto y l (𝓝 att)) (hz : ∀ᶠ n in l, zv n = zu n + lamu n • Lu n (y n)) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∃ M, ∀ᶠ n in l, ∀ x, ‖x - zv n‖ = δ * lamu n →
      ‖χ n x‖ ≤ M / lamu n ^ 2 := by
  obtain ⟨C, hC1, hLC⟩ := exists_bounded_preimage_of_tendsto_isInvertible hL h0
  have hCp : 0 < C := by linarith
  obtain ⟨ε, hε, hsep⟩ := exists_pos_le_norm_sub_of_finite hKd att
  refine ⟨ε / (4 * C), by positivity, fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  have hδ1 : δ * (4 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 hδ.2
  set Sh := {w : RealFourSpace | δ / (2 * C) ≤ ‖w - att‖ ∧ ‖w - att‖ ≤ 2 * C * δ}
  have hSh : Sh ⊆ Kdᶜ := fun w hw hwK => by
    have hpos : 0 < ‖w - att‖ := lt_of_lt_of_le (by positivity) hw.1
    have hne : w ≠ att := fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
    have := hsep w hwK hne
    nlinarith [hw.2]
  obtain ⟨M, hM⟩ := exists_norm_le_of_tendstoSmoothLocally hC hconv hSh (isCompact_closedAnnulus att _ _)
  refine ⟨M, ?_⟩
  have hyev : ∀ᶠ n in l, ‖y n - att‖ < δ / (2 * C) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hy).eventually (gt_mem_nhds (show (0 : ℝ) < δ / (2 * C) by positivity))
    exact this
  filter_upwards [hM, eventually_mem_unitary_of_isCompact hU hSh (isCompact_closedAnnulus att _ _), hLC, hlam, hz, hyev]
    with n hMn hun hLn hln hzn hyn x hx
  obtain ⟨y0, hy0, hy1, hy2⟩ := hLn ((lamu n)⁻¹ • (x - zv n))
  have hw : ‖(lamu n)⁻¹ • (x - zv n)‖ = δ := by
    rw [norm_smul, hx, norm_inv, Real.norm_eq_abs, abs_of_pos hln]; field_simp
  rw [hw] at hy1 hy2
  have hy0' : δ / C ≤ ‖y0‖ := by rw [div_le_iff₀ hCp]; linarith
  have hsplit : y n + y0 - att = y0 + (y n - att) := by abel
  have hyS : y n + y0 ∈ Sh := by
    refine ⟨?_, ?_⟩ <;> rw [hsplit]
    · have h1 := norm_sub_norm_le y0 (-(y n - att))
      rw [sub_neg_eq_add, norm_neg] at h1
      have h3 : δ / (2 * C) = δ / C - δ / (2 * C) := by field_simp; ring
      linarith
    · have h1 := norm_add_le y0 (y n - att)
      have h3 : δ / (2 * C) ≤ C * δ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
  have hxy : zu n + lamu n • Lu n (y n + y0) = x := by
    rw [map_add, smul_add, ← add_assoc, ← hzn, hy0, smul_smul, mul_inv_cancel₀ hln.ne', one_smul]; abel
  have h1 := hMn _ hyS
  rw [hxy, norm_smul, norm_groupAction_quaternionMul hP (hun _ hyS) hq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem exists_norm_le_on_small_sphere_of_tendsto (hC : TendstoSmoothLocallyProperties) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) [FiniteDimensional ℝ V]
    {ι : Type} {l : Filter ι} {χ : ι → RealFourSpace → V} {zv : ι → RealFourSpace} {Q : Set RealFourSpace} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (hU : EventuallyUnitaryLocally l g Q) {f' : RealFourSpace → V} (hconv : TendstoSmoothLocally l Q (fun n x => P.groupAction (g n x) (χ n x)) f')
    {b : RealFourSpace} (hzv : Tendsto zv l (𝓝 b)) {ε : ℝ} (hε : 0 < ε)
    (hQ : ∀ y, 0 < ‖y - b‖ → ‖y - b‖ < ε → y ∈ Q) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∃ M, ∀ᶠ n in l, ∀ x, ‖x - zv n‖ = δ * 1 → ‖χ n x‖ ≤ M / 1 ^ 2 := by
  refine ⟨ε / 4, by positivity, fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  have hδ1 := hδ.2
  set Sh := {w : RealFourSpace | δ / 2 ≤ ‖w - b‖ ∧ ‖w - b‖ ≤ 2 * δ}
  have hSh : Sh ⊆ Q := fun w hw => hQ w (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨M, hM⟩ := exists_norm_le_of_tendstoSmoothLocally hC hconv hSh (isCompact_closedAnnulus b _ _)
  refine ⟨M, ?_⟩
  have hzev : ∀ᶠ n in l, ‖zv n - b‖ < δ / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hzv).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hM, eventually_mem_unitary_of_isCompact hU hSh (isCompact_closedAnnulus b _ _), hzev] with n hMn hun hzn x hx
  rw [mul_one] at hx
  have hsplit : x - b = (x - zv n) + (zv n - b) := by abel
  have hxS : x ∈ Sh := by
    refine ⟨?_, ?_⟩ <;> rw [hsplit]
    · have h1 := norm_sub_norm_le (x - zv n) (-(zv n - b))
      rw [sub_neg_eq_add, norm_neg] at h1
      linarith
    · have h1 := norm_add_le (x - zv n) (zv n - b)
      linarith
  have h1 := hMn x hxS
  have h2 := norm_groupAction_quaternionMul hP (hun x hxS) (show ‖(1 : ℍ)‖ = 1 by simp) (χ n x)
  rw [hP.quaternionMul_one] at h2
  simp only [ContinuousLinearMap.one_apply] at h2
  rw [h2] at h1
  simpa using h1

end MonopoleEquations.NeckSphereBounds
