import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantCutoffSection
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem contDiff_action (hv : 𝒢.IsAdmissible) (g : G) : ContDiff ℝ ∞ fun z : ℝ × X => 𝒢.action z.1 g z.2 := by
  have : (fun z : ℝ × X => 𝒢.action z.1 g z.2) = fun z => 𝒢.action z.1 g 0 + 𝒢.configurationAction g z.2 := by
    funext z
    have := hv.act_sub_act z.1 g z.2 0
    rw [sub_zero] at this
    rw [← this]; abel
  rw [this]
  exact ((hv.contDiff_act_zero g).comp contDiff_fst).add ((𝒢.configurationAction g).contDiff.comp contDiff_snd)

theorem contDiff_prodMk_action (hv : 𝒢.IsAdmissible) (g : G) :
    ContDiff ℝ ∞ fun z : ℝ × X => ((z.1, 𝒢.action z.1 g z.2) : ℝ × X) :=
  contDiff_fst.prodMk (contDiff_action hv g)

theorem action_inv_action (hv : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) : 𝒢.action t g⁻¹ (𝒢.action t g x) = x := by
  rw [← hv.act_mul, inv_mul_cancel, hv.act_one]

def saturation (𝒢 : ParametrizedGaugeSystem X Y L L' G) (S : Set (ℝ × X)) : Set (ℝ × X) :=
  {z | ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ S}

theorem action_mem_saturation (hv : 𝒢.IsAdmissible) {S : Set (ℝ × X)} {t : ℝ} {x : X} (g : G) (h : (t, x) ∈ saturation 𝒢 S) :
    (t, 𝒢.action t g x) ∈ saturation 𝒢 S := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * g⁻¹, ?_⟩
  simp only [hv.act_mul, action_inv_action hv]
  exact hk

theorem isOpen_saturation (hv : 𝒢.IsAdmissible) {S : Set (ℝ × X)} (hS : IsOpen S) : IsOpen (saturation 𝒢 S) := by
  have : saturation 𝒢 S = ⋃ g, (fun z : ℝ × X => ((z.1, 𝒢.action z.1 g z.2) : ℝ × X)) ⁻¹' S := by
    ext z; simp [saturation]
  rw [this]
  exact isOpen_iUnion fun g => hS.preimage (contDiff_prodMk_action hv g).continuous

theorem action_mem_closure_saturation (hv : 𝒢.IsAdmissible) {S : Set (ℝ × X)} {t : ℝ} {x : X} (g : G)
    (h : (t, x) ∈ closure (saturation 𝒢 S)) : (t, 𝒢.action t g x) ∈ closure (saturation 𝒢 S) :=
  map_mem_closure (f := fun z : ℝ × X => ((z.1, 𝒢.action z.1 g z.2) : ℝ × X))
    (contDiff_prodMk_action hv g).continuous h fun z hz => action_mem_saturation hv g hz

theorem exists_contDiff_bump_eq_one_support_closedBall (hb : HasSmoothBumpFunction X) (z₀ : ℝ × X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : ℝ × X → ℝ, ContDiff ℝ ∞ b ∧ b z₀ = 1 ∧ ∀ z, b z ≠ 0 → z ∈ Metric.closedBall z₀ ρ := by
  obtain ⟨β, h1, h2, h3⟩ := hb
  let f : ContDiffBump z₀.1 := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨fun z => f z.1 * β (ρ⁻¹ • (z.2 - z₀.2)), ?_, ?_, ?_⟩
  · exact (f.contDiff.comp contDiff_fst).mul
      (h1.comp ((contDiff_snd.sub contDiff_const).const_smul _))
  · simp only [sub_self, smul_zero, h2, mul_one]
    exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  · intro z hz
    have ha := left_ne_zero_of_mul hz
    have hb := right_ne_zero_of_mul hz
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · by_contra hc
      exact ha (f.zero_of_le_dist (le_of_lt (not_le.1 hc)))
    · by_contra hc
      apply hb
      apply h3
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, ← dist_eq_norm, ← div_eq_inv_mul,
        one_le_div hρ]
      exact le_of_lt (not_le.1 hc)

theorem mem_saturation_of_mem_closure_saturation (hv : 𝒢.IsAdmissible) (ha : 𝒢.AdmitsCutoffPerturbation) {D C : Set (ℝ × X)} {z₀ : ℝ × X} {ρ : ℝ}
    (hDC : D ⊆ C) (hD : D ⊆ Metric.closedBall z₀ ρ) (hC : IsClosed C) (hΩ : C ⊆ 𝒢.domain)
    (hp : ∀ (z : ℕ → ℝ × X) (y : Y), (∀ n, z n ∈ C) →
      Tendsto (fun n => 𝒢.fieldEquation (z n).1 (z n).2) atTop (𝓝 y) →
      ∃ (φ : ℕ → ℕ) (z' : ℝ × X), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z'))
    {z : ℝ × X} (hz : z ∈ 𝒢.zeroSet) (hc : z ∈ closure (saturation 𝒢 D)) : z ∈ saturation 𝒢 C := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hc
  choose g hg using hu
  have huΩ : ∀ n, ((u n).1, (u n).2) ∈ 𝒢.domain := fun n => by
    have := hv.act_mem_domain _ _ (g n)⁻¹ (hΩ (hDC (hg n)))
    rwa [action_inv_action hv] at this
  obtain ⟨C', hC'⟩ := ha.exists_norm_equationAction_le u g z (‖z₀.2‖ + ρ) hz.1 hl fun n => by
    have h1 := hD (hg n)
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at h1
    have h2 := h1.2
    rw [dist_eq_norm] at h2
    have := norm_le_insert' (𝒢.action (u n).1 (g n) (u n).2) z₀.2
    simp only at h2
    linarith
  have hF : Tendsto (fun n => 𝒢.fieldEquation (u n).1 (u n).2) atTop (𝓝 0) := by
    have := (hv.contDiffOn_equation.continuousOn.continuousAt (hv.isOpen_domain.mem_nhds hz.1)).tendsto.comp hl
    rw [hz.2] at this
    exact this
  have hF' : Tendsto (fun n => 𝒢.fieldEquation (u n).1 (𝒢.action (u n).1 (g n) (u n).2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C' * ‖𝒢.fieldEquation (u n).1 (u n).2‖) (fun n => ?_) ?_
    · rw [hv.equation_act _ _ _ (huΩ n)]
      exact ((𝒢.equationAction (g n) : Y →L[ℝ] Y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC' n).2 (norm_nonneg _))
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hF).const_mul C'
  obtain ⟨φ, s, hφ, hs⟩ := hp (fun n => ((u n).1, 𝒢.action (u n).1 (g n) (u n).2)) 0
    (fun n => hDC (hg n)) hF'
  have hsC : s ∈ C := hC.mem_of_tendsto hs (Eventually.of_forall fun n => hDC (hg (φ n)))
  have hl' : Tendsto (u ∘ φ) atTop (𝓝 z) := hl.comp hφ.tendsto_atTop
  obtain ⟨ψ, g₀, ξ, hψ, hξ, he⟩ := hv.exists_subseq_eq_mul_exp_of_tendsto_act (u ∘ φ) (g ∘ φ) z s.2 hz.1 hl'
    ((continuous_snd.tendsto s).comp hs)
  have hl'' : Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 z) := hl'.comp hψ.tendsto_atTop
  have h1 : Tendsto (fun n => (((u (φ (ψ n))).1,
      𝒢.action (u (φ (ψ n))).1 (𝒢.expMap (ξ n)) (u (φ (ψ n))).2) : ℝ × X)) atTop (𝓝 z) := by
    have := ((continuous_fst.tendsto z).comp hl'').prodMk_nhds
      ((hv.contDiff_act_exp.continuous.tendsto (0, z)).comp (hξ.prodMk_nhds hl''))
    simp only [hv.exp_zero, hv.act_one] at this
    exact this
  have h2 := ((contDiff_prodMk_action hv g₀).continuous.tendsto z).comp h1
  have h3 := hs.comp hψ.tendsto_atTop
  refine ⟨g₀, ?_⟩
  have : (z.1, 𝒢.action z.1 g₀ z.2) = s := by
    refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
    have := he n
    simp only [Function.comp] at this ⊢
    rw [this, hv.act_mul]
  rw [this]; exact hsC

end EquivariantCutoffSection
end MonopoleEquations
