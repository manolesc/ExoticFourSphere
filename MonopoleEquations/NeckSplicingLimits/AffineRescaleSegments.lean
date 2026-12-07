import MonopoleEquations.NeckSplicingLimits.RescaledChartPreimage
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates
variable {r s : ℕ} {ι : Type}

theorem tendsto_inverse_and_eventually_isInvertible {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h₀ : L₀.IsInvertible)
    (h : Tendsto L l (𝓝 L₀)) : Tendsto (fun n => (L n).inverse) l (𝓝 L₀.inverse) ∧
      ∀ᶠ n in l, (L n).IsInvertible := by
  refine ⟨((h₀.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto).comp h, ?_⟩
  obtain ⟨E, rfl⟩ := h₀
  filter_upwards [h E.nhds] with n hn
  obtain ⟨E', hE'⟩ := hn
  exact ⟨E', hE'⟩

theorem tendsto_apply_of_tendsto {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {x : ι → RealFourSpace} {x₀ : RealFourSpace}
    (h : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun n => L n (x n)) l (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).continuous.tendsto (L₀, x₀)).comp
    (h.prodMk_nhds hx)

theorem affineRescale_add_smul_sub (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (X Y : RealFourSpace) (t : ℝ) :
    affineRescale z lam L (X + t • (Y - X)) = affineRescale z lam L X + t • (affineRescale z lam L Y - affineRescale z lam L X) := by
  simp only [affineRescale, map_add, map_smul, map_sub, smul_sub, smul_add, smul_comm lam t]
  abel

theorem segment_subset_preimage_affineRescale {z : RealFourSpace} {lam : ℝ} {L : RealFourSpace →L[ℝ] RealFourSpace} {X Y : RealFourSpace} {C : Set RealFourSpace} (hC : Convex ℝ C)
    (hX : affineRescale z lam L X ∈ C) (hY : affineRescale z lam L Y ∈ C) : segment ℝ X Y ⊆ affineRescale z lam L ⁻¹' C :=
  segment_subset_of_forall_add_smul_sub_mem fun t ht => by
    show affineRescale z lam L (X + t • (Y - X)) ∈ C
    rw [affineRescale_add_smul_sub]
    exact hC.segment_subset hX hY (add_smul_sub_mem_segment ht)

theorem affineRescale_add_inverse_smul {z z' yat v : RealFourSpace} {ρ : ℝ} {L' : RealFourSpace →L[ℝ] RealFourSpace} (hL : L'.IsInvertible) (hρ : ρ ≠ 0)
    (hz : z = affineRescale z' ρ L' yat) : affineRescale z' ρ L' (yat + L'.inverse (ρ⁻¹ • v)) = z + v := by
  rw [hz]
  simp only [affineRescale, map_add, hL.self_apply_inverse, smul_add, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  abel

theorem tendsto_add_inverse_smul {l : Filter ι} {yat v : ι → RealFourSpace} {ρ : ι → ℝ} {L' : ι → RealFourSpace →L[ℝ] RealFourSpace}
    {L₀' : RealFourSpace →L[ℝ] RealFourSpace} {att : RealFourSpace} (hinv : L₀'.IsInvertible) (hL : Tendsto L' l (𝓝 L₀'))
    (hyat : Tendsto yat l (𝓝 att)) (hv : Tendsto (fun n => (ρ n)⁻¹ • v n) l (𝓝 0)) :
    Tendsto (fun n => yat n + (L' n).inverse ((ρ n)⁻¹ • v n)) l (𝓝 att) := by
  have := hyat.add (tendsto_apply_of_tendsto (tendsto_inverse_and_eventually_isInvertible hinv hL).1 hv)
  simpa using this

theorem mem_segment_of_smul_add_smul_eq {x y p : RealFourSpace} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : a • x + (1 - a) • y = p) :
    p ∈ segment ℝ x y := ⟨a, 1 - a, ha0, by linarith, by ring, h⟩

theorem tendsto_inv_smul_smul_of_div_tendsto_zero {l : Filter ι} {a b : ι → ℝ} {u : ι → RealFourSpace} {u₀ : RealFourSpace}
    (hab : Tendsto (fun n => a n / b n) l (𝓝 0)) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun n => (b n)⁻¹ • (a n • u n)) l (𝓝 0) := by
  have := hab.smul hu
  simp only [zero_smul] at this
  refine this.congr fun n => ?_
  rw [smul_smul, div_eq_inv_mul]

end NeckTransportEstimates
end MonopoleEquations
