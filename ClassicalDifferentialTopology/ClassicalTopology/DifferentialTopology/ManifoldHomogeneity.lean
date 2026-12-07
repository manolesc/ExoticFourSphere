import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.VectorFieldFlowIsotopy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Manifold Metric VectorField
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]

section

def chartBumpField (x₀ : M) (χ : EuclideanSpace ℝ (Fin k) → ℝ) (w : EuclideanSpace ℝ (Fin k)) (v : M) : TangentSpace (𝓡 k) v := by
  classical
  exact if v ∈ (extChartAt (𝓡 k) x₀).source then
    mpullback (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (extChartAt (𝓡 k) x₀) (fun y : EuclideanSpace ℝ (Fin k) => (χ y • w : EuclideanSpace ℝ (Fin k))) v else 0

lemma chartBumpField_of_mem {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} {w : EuclideanSpace ℝ (Fin k)} {v : M} (hv : v ∈ (extChartAt (𝓡 k) x₀).source) :
    chartBumpField x₀ χ w v = mpullback (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (extChartAt (𝓡 k) x₀) (fun y : EuclideanSpace ℝ (Fin k) => (χ y • w : EuclideanSpace ℝ (Fin k))) v := by
  classical
  simp only [chartBumpField, if_pos hv]

lemma chartBumpField_of_notMem {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} {w : EuclideanSpace ℝ (Fin k)} {v : M} (hv : v ∉ (extChartAt (𝓡 k) x₀).source) : chartBumpField x₀ χ w v = 0 := by
  classical
  simp only [chartBumpField, if_neg hv]

def chartBumpFieldSupport (x₀ : M) (χ : EuclideanSpace ℝ (Fin k) → ℝ) : Set M :=
  (extChartAt (𝓡 k) x₀).source ∩ extChartAt (𝓡 k) x₀ ⁻¹' tsupport χ

lemma chartBumpField_eq_zero_of_notMem_chartBumpFieldSupport {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} {w : EuclideanSpace ℝ (Fin k)} {v : M} (hv : v ∉ chartBumpFieldSupport x₀ χ) : chartBumpField x₀ χ w v = 0 := by
  by_cases hs : v ∈ (extChartAt (𝓡 k) x₀).source
  · have hχ : χ (extChartAt (𝓡 k) x₀ v) = 0 := by
      have : extChartAt (𝓡 k) x₀ v ∉ tsupport χ := fun h => hv ⟨hs, h⟩
      exact image_eq_zero_of_notMem_tsupport this
    rw [chartBumpField_of_mem hs, mpullback_apply, hχ, zero_smul, map_zero]
  · exact chartBumpField_of_notMem hs

lemma isCompact_chartBumpFieldSupport {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} (hχK : IsCompact (tsupport χ)) (hχt : tsupport χ ⊆ (extChartAt (𝓡 k) x₀).target) :
    IsCompact (chartBumpFieldSupport x₀ χ) := by
  have : chartBumpFieldSupport x₀ χ = (extChartAt (𝓡 k) x₀).symm '' tsupport χ := by
    ext v; constructor
    · rintro ⟨hv, hvt⟩; exact ⟨_, hvt, (extChartAt (𝓡 k) x₀).left_inv hv⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(extChartAt (𝓡 k) x₀).map_target (hχt hy), by
        rw [mem_preimage, (extChartAt (𝓡 k) x₀).right_inv (hχt hy)]; exact hy⟩
  rw [this]
  exact hχK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hχt)

theorem contMDiff_chartBumpField [T2Space M] [IsManifold (𝓡 k) ∞ M] {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} {w : EuclideanSpace ℝ (Fin k)} (hχ : ContDiff ℝ ∞ χ) (hχK : IsCompact (tsupport χ))
    (hχt : tsupport χ ⊆ (extChartAt (𝓡 k) x₀).target) :
    ContMDiff (𝓡 k) (𝓡 k).tangent ∞ (fun v => (⟨v, chartBumpField x₀ χ w v⟩ : TangentBundle (𝓡 k) M)) := by
  intro v
  by_cases hv : v ∈ (extChartAt (𝓡 k) x₀).source
  · have hV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)).tangent ∞
        (fun y : EuclideanSpace ℝ (Fin k) => (⟨y, (χ y • w : EuclideanSpace ℝ (Fin k))⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)))) :=
      contMDiff_vectorSpace_iff_contDiff.2 (hχ.smul contDiff_const)
    have hsrc : v ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x₀).source := by rwa [← extChartAt_source (𝓡 k)]
    have h := ContMDiffAt.mpullback_vectorField_preimage (hV (extChartAt (𝓡 k) x₀ v))
      (contMDiffAt_extChartAt' (n := ∞) hsrc) (isInvertible_mfderiv_extChartAt hv) (by simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hv] with y hy
    simp only [chartBumpField_of_mem hy]
  · have hvK : v ∉ chartBumpFieldSupport x₀ χ := fun h => hv h.1
    have hopen : IsOpen (chartBumpFieldSupport x₀ χ)ᶜ := (isCompact_chartBumpFieldSupport hχK hχt).isClosed.isOpen_compl
    have h0 : ContMDiffAt (𝓡 k) (𝓡 k).tangent ∞ (fun v => (⟨v, (0 : TangentSpace (𝓡 k) v)⟩ : TangentBundle (𝓡 k) M)) v :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 k) : M → Type _)).contMDiffAt
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hvK] with y hy
    simp only [chartBumpField_eq_zero_of_notMem_chartBumpFieldSupport hy]

end

section

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 k) ∞ M]

omit [T2Space M] [CompactSpace M] in
lemma extChartAt_tangent_snd_mpullback {x₀ y : M} (Z : TangentSpace (𝓡 k) x₀)
    (hy : y ∈ (extChartAt (𝓡 k) x₀).source) (V : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :
    (extChartAt (𝓡 k).tangent (⟨x₀, Z⟩ : TangentBundle (𝓡 k) M)
      ⟨y, mpullback (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (extChartAt (𝓡 k) x₀) (fun z => V z) y⟩).2 =
      V (extChartAt (𝓡 k) x₀ y) := by
  set e := extChartAt (𝓡 k) x₀
  change fderivWithin ℝ (e ∘ (extChartAt (𝓡 k) y).symm) (range (𝓡 k)) (extChartAt (𝓡 k) y y)
      (mpullback (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) e (fun z => V z) y) = V (e y)
  have hsrc : y ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x₀).source := by rwa [← extChartAt_source (𝓡 k)]
  have hmd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) e y :=
    (contMDiffAt_extChartAt' (n := ∞) hsrc).mdifferentiableAt (by simp)
  have hD : mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) e y =
      fderivWithin ℝ (e ∘ (extChartAt (𝓡 k) y).symm) (range (𝓡 k)) (extChartAt (𝓡 k) y y) := by
    rw [hmd.mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id]
    rfl
  rw [← hD, mpullback_apply]
  exact (isInvertible_mfderiv_extChartAt hy).self_apply_inverse _

theorem ofVectorField_chartBumpField_one_extChartAt_symm {x₀ : M} {χ : EuclideanSpace ℝ (Fin k) → ℝ} {w c : EuclideanSpace ℝ (Fin k)} {ρ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχK : IsCompact (tsupport χ)) (hχt : tsupport χ ⊆ (extChartAt (𝓡 k) x₀).target)
    (hball : ball (extChartAt (𝓡 k) x₀ x₀) ρ ⊆ (extChartAt (𝓡 k) x₀).target)
    (hχ1 : ∀ y ∈ ball (extChartAt (𝓡 k) x₀ x₀) ρ, χ y = 1)
    (hc : c ∈ ball (extChartAt (𝓡 k) x₀ x₀) ρ) (hcw : c + w ∈ ball (extChartAt (𝓡 k) x₀ x₀) ρ) :
    (SmoothIdentityIsotopy.ofVectorField (chartBumpField x₀ χ w) (contMDiff_chartBumpField hχ hχK hχt)).1 1 ((extChartAt (𝓡 k) x₀).symm c) =
      (extChartAt (𝓡 k) x₀).symm (c + w) := by
  set e := extChartAt (𝓡 k) x₀ with he
  set X := chartBumpField x₀ χ w with hXdef
  have hX := contMDiff_chartBumpField (w := w) hχ hχK hχt
  obtain ⟨ε, hε, hseg⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, t ∈ Ioo (-ε) (1 + ε) → c + t • w ∈ ball (e x₀) ρ := by
    have hc' := hc; have hcw' := hcw
    rw [mem_ball] at hc' hcw'
    set m := max (dist c (e x₀)) (dist (c + w) (e x₀)) with hm
    have hmρ : m < ρ := max_lt hc' hcw'
    refine ⟨(ρ - m) / (‖w‖ + 1), div_pos (by linarith) (by positivity), fun t ht => ?_⟩
    rw [mem_ball]
    set s := max 0 (min t 1) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hts : |t - s| < (ρ - m) / (‖w‖ + 1) := by
      rcases le_or_gt t 0 with h0 | h0
      · have : s = 0 := by simp [hs, h0, le_trans h0 zero_le_one]
        rw [this, sub_zero, abs_of_nonpos h0]; linarith [ht.1]
      rcases le_or_gt t 1 with h1 | h1
      · have : s = t := by simp [hs, h0.le, h1]
        rw [this, sub_self, abs_zero]; positivity
      · have : s = 1 := by simp [hs, min_eq_right h1.le]
        rw [this, abs_of_pos (by linarith)]; linarith [ht.2]
    have hconv : dist (c + s • w) (e x₀) ≤ m := by
      have : c + s • w = (1 - s) • c + s • (c + w) := by
        simp only [smul_add, sub_smul, one_smul]; abel
      rw [this, dist_eq_norm]
      have hsplit : (1 - s) • c + s • (c + w) - e x₀ = (1 - s) • (c - e x₀) + s • (c + w - e x₀) := by
        simp only [smul_sub, sub_smul, one_smul, smul_add]; abel
      rw [hsplit]
      calc ‖(1 - s) • (c - e x₀) + s • (c + w - e x₀)‖
          ≤ ‖(1 - s) • (c - e x₀)‖ + ‖s • (c + w - e x₀)‖ := norm_add_le _ _
        _ = (1 - s) * dist c (e x₀) + s * dist (c + w) (e x₀) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0, dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - s) * m + s * m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
        _ = m := by ring
    have hrest : dist (c + t • w) (c + s • w) ≤ |t - s| * ‖w‖ := by
      rw [dist_eq_norm]
      have : c + t • w - (c + s • w) = (t - s) • w := by rw [sub_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs]
    calc dist (c + t • w) (e x₀) ≤ dist (c + t • w) (c + s • w) + dist (c + s • w) (e x₀) := dist_triangle _ _ _
      _ ≤ |t - s| * ‖w‖ + m := add_le_add hrest hconv
      _ < (ρ - m) / (‖w‖ + 1) * (‖w‖ + 1) + m := by
          have : |t - s| * ‖w‖ ≤ |t - s| * (‖w‖ + 1) := by gcongr; linarith
          have h2 : |t - s| * (‖w‖ + 1) < (ρ - m) / (‖w‖ + 1) * (‖w‖ + 1) := by gcongr
          linarith
      _ = ρ := by field_simp; ring
  set γ : ℝ → M := fun t => e.symm (c + t • w) with hγ
  have hγint : IsMIntegralCurveOn γ X (Ioo (-ε) (1 + ε)) := by
    intro t ht
    have hmem : c + t • w ∈ e.target := hball (hseg t ht)
    have hsrc : γ t ∈ e.source := e.map_target hmem
    have hf : HasDerivAt (fun t : ℝ => c + t • w)
        ((extChartAt (𝓡 k).tangent (⟨x₀, X x₀⟩ : TangentBundle (𝓡 k) M)) ⟨e.symm (c + t • w), X (e.symm (c + t • w))⟩).2 t := by
      have hd : HasDerivAt (fun t : ℝ => c + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add c
      have hcoord : ((extChartAt (𝓡 k).tangent (⟨x₀, X x₀⟩ : TangentBundle (𝓡 k) M)) ⟨e.symm (c + t • w), X (e.symm (c + t • w))⟩).2 = w := by
        rw [show X (e.symm (c + t • w)) = mpullback (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) e
            (fun z => (χ z • w : EuclideanSpace ℝ (Fin k))) (e.symm (c + t • w)) from chartBumpField_of_mem hsrc,
          extChartAt_tangent_snd_mpullback (X x₀) hsrc, e.right_inv hmem, hχ1 _ (hseg t ht), one_smul]
      rwa [hcoord]
    have hmem' : c + t • w ∈ interior e.target := by
      rw [(isOpen_extChartAt_target x₀).interior_eq]; exact hmem
    have h := VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp hf hmem'
    exact h.hasMFDerivWithinAt
  have hflow : IsMIntegralCurveOn (fun t => (SmoothIdentityIsotopy.ofVectorField X hX).1 t (e.symm c)) X (Ioo (-ε) (1 + ε)) :=
    (SmoothIdentityIsotopy.isMIntegralCurve_ofVectorField X hX (e.symm c)).isMIntegralCurveOn _
  have h0 : γ 0 = (SmoothIdentityIsotopy.ofVectorField X hX).1 0 (e.symm c) := by
    simp [hγ]
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨by linarith, by linarith⟩
    (hX.of_le (by simp)) hγint hflow h0
  have h1 : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
  have := heq h1
  simpa [hγ] using this.symm

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
