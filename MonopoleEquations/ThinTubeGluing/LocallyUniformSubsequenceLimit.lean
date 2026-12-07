import MonopoleEquations.ThinTubeGluing.IntertwiningDefect
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeSequenceLimit
variable {r s : ℕ}

theorem exists_strictMono_tendsto_of_countable (T : Set RealFourSpace) (hT : T.Countable) (K : Set (GaugeAmbientAlgebra r s)) (hK : IsCompact K)
    (f : ℕ → RealFourSpace → GaugeAmbientAlgebra r s) (hf : ∀ n, ∀ d ∈ T, f n d ∈ K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ d ∈ T, ∃ a, Tendsto (fun n => f (ψ n) d) atTop (𝓝 a) := by
  have : Countable T := hT.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let x : ℕ → (T → K) := fun n d => ⟨f n d, hf n d d.2⟩
  obtain ⟨a, ψ, hψ, hlim⟩ := SeqCompactSpace.tendsto_subseq x
  refine ⟨ψ, hψ, fun d hd => ⟨(a ⟨d, hd⟩ : GaugeAmbientAlgebra r s), ?_⟩⟩
  have h1 := ((continuous_apply (⟨d, hd⟩ : T)).tendsto a).comp hlim
  exact (continuous_subtype_val.tendsto _).comp h1

theorem exists_ball_forall_dist_lt_of_dense (U : Set RealFourSpace) (f : ℕ → RealFourSpace → GaugeAmbientAlgebra r s) (S : Set RealFourSpace) (hS : Dense S)
    (hlip : ∀ x ∈ U, ∃ ρ > 0, ∃ L, 0 ≤ L ∧ ball x ρ ⊆ U ∧ ∀ᶠ n in atTop,
      ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, dist (f n y) (f n z) ≤ L * dist y z)
    (hS' : ∀ d ∈ S ∩ U, CauchySeq fun n => f n d) :
    ∀ x ∈ U, ∀ ε > 0, ∃ δ > 0, ball x δ ⊆ U ∧ ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ y ∈ ball x δ,
      dist (f n y) (f m y) < ε := by
  intro x hx ε hε
  obtain ⟨ρ, hρ, L, hL, hsub, hev⟩ := hlip x hx
  set δ := min ρ (ε / (8 * (L + 1))) with hδdef
  have hδ : 0 < δ := lt_min hρ (by positivity)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδε : δ * (8 * (L + 1)) ≤ ε := by
    have := min_le_right ρ (ε / (8 * (L + 1)))
    rw [← hδdef] at this
    calc δ * (8 * (L + 1)) ≤ ε / (8 * (L + 1)) * (8 * (L + 1)) := by gcongr
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hball : ball x δ ⊆ ball x ρ := ball_subset_ball hδρ
  obtain ⟨d, hdS, hxd⟩ := hS.exists_dist_lt x hδ
  have hdb : d ∈ ball x δ := by rw [mem_ball, dist_comm]; exact hxd
  have hdU : d ∈ U := hsub (hball hdb)
  obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp (hS' d ⟨hdS, hdU⟩) (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨δ, hδ, hball.trans hsub, max N0 N1, fun n hn m hm y hy => ?_⟩
  have hyd : dist y d < 2 * δ := by
    have := dist_triangle y x d
    rw [mem_ball] at hy
    linarith
  have hLd : L * dist y d ≤ ε / 4 := by
    have h1 : L * dist y d ≤ L * (2 * δ) := mul_le_mul_of_nonneg_left hyd.le hL
    nlinarith
  have a1 := hN0 n (le_of_max_le_left hn) y (hball hy) d (hball hdb)
  have a2 := hN0 m (le_of_max_le_left hm) d (hball hdb) y (hball hy)
  have a3 := hN1 n (le_of_max_le_right hn) m (le_of_max_le_right hm)
  rw [dist_comm d y] at a2
  calc dist (f n y) (f m y) ≤ dist (f n y) (f n d) + dist (f n d) (f m d) + dist (f m d) (f m y) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

theorem exists_tendstoLocallyUniformlyOn_of_dense (U : Set RealFourSpace) (f : ℕ → RealFourSpace → GaugeAmbientAlgebra r s) (S : Set RealFourSpace) (hS : Dense S)
    (hlip : ∀ x ∈ U, ∃ ρ > 0, ∃ L, 0 ≤ L ∧ ball x ρ ⊆ U ∧ ∀ᶠ n in atTop,
      ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, dist (f n y) (f n z) ≤ L * dist y z)
    (hS' : ∀ d ∈ S ∩ U, CauchySeq fun n => f n d) :
    ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, (∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (h y))) ∧
      TendstoLocallyUniformlyOn f h atTop U := by
  have hC := exists_ball_forall_dist_lt_of_dense U f S hS hlip hS'
  have hcs : ∀ y ∈ U, CauchySeq fun n => f n y := by
    intro y hy
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, -, N, hN⟩ := hC y hy ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn y (mem_ball_self hδ)⟩
  have hlim : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (limUnder atTop fun n => f n y)) := by
    intro y hy
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcs y hy)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  refine ⟨fun y => limUnder atTop fun n => f n y, hlim, ?_⟩
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨δ, hδ, hsub, N, hN⟩ := hC x hx (ε / 2) (by positivity)
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  refine eventually_atTop.mpr ⟨N, fun n hn y hy => ?_⟩
  have ht : Tendsto (fun m => dist (f m y) (f n y)) atTop
      (𝓝 (dist (limUnder atTop fun m => f m y) (f n y))) :=
    (hlim y (hsub hy)).dist tendsto_const_nhds
  have hle : dist (limUnder atTop fun m => f m y) (f n y) ≤ ε / 2 :=
    le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun m hm => (hN m hm n hn y hy).le⟩)
  show dist (limUnder atTop fun m => f m y) (f n y) < ε
  linarith

end GaugeSequenceLimit
end MonopoleEquations
