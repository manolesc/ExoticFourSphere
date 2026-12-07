import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
import MonopoleEquations.BubblingCompactness.SlitBallJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialLimitExtension
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pow_le_pow_of_abs_le {t T : ℝ} (h : |t| ≤ T) (m : ℕ) : t ^ m ≤ T ^ m :=
  (le_abs_self _).trans ((abs_pow t m).symm ▸ pow_le_pow_left₀ (abs_nonneg t) h m)

theorem fieldJetBound_of_abs_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) {d : ℕ} {y : RealFourSpace} {t T : ℝ}
    (h : D.FieldJetBound P d y t) (hT : |t| ≤ T) : D.FieldJetBound P d y T :=
  ⟨fun i j I hI => (h.fieldStrength_jetLe i j I hI).trans (pow_le_pow_of_abs_le hT _),
    fun I hI => (h.spinor_jetLe I hI).trans (pow_le_pow_of_abs_le hT _)⟩

theorem exists_fieldJetBound_of_isCompact (P : QuaternionicRepresentation r s V) {l : Filter ι} {D : ι → LocalConfiguration r s V} {U S K : Set RealFourSpace}
    (hjl : EventuallyJetBoundedLocally P l D (U \ S)) (hpj : EventuallyJetBoundedPunctured P l D S) (hK : IsCompact K)
    (hKU : K ⊆ U ∪ S) :
    ∀ d, ∃ t, ∀ y ∈ K \ S, ∀ᶠ n in l, (D n).FieldJetBound P d y t := by
  have hloc : ∀ x ∈ K, ∃ ρ > 0, ∀ d, ∃ t, ∀ y ∈ ball x ρ \ S, ∀ᶠ n in l, (D n).FieldJetBound P d y t := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨R, hR, h⟩ := hpj x hxS
      refine ⟨R, hR, fun d => ?_⟩
      obtain ⟨t, ht⟩ := h d
      exact ⟨t, fun y hy => ht y ⟨hy.1, fun h' => hy.2 (by rw [mem_singleton_iff.1 h']; exact hxS)⟩⟩
    · have hxU : x ∈ U \ S := ⟨(hKU hx).resolve_right hxS, hxS⟩
      obtain ⟨ρ, hρ, h⟩ := hjl x hxU
      refine ⟨ρ, hρ, fun d => ?_⟩
      obtain ⟨t, ht⟩ := h d
      exact ⟨t, fun y hy => ht.mono fun n hn => hn y hy.1⟩
  choose ρ hρ hρJ using hloc
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (ρ x hx))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  intro d
  choose t ht using fun (x : K) => hρJ x.1 x.2 d
  refine ⟨∑ x ∈ F, |t x|, fun y hy => ?_⟩
  obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.1 (hF hy.1)
  exact (ht x y ⟨hyx, hy.2⟩).mono fun n hn => fieldJetBound_of_abs_le P (D n) hn
    (Finset.single_le_sum (f := fun x => |t x|) (fun _ _ => abs_nonneg _) hxF)

theorem isSmoothOn_of_subset_of_isOpen {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU : U' ⊆ U) (ho : IsOpen U') :
    e.IsSmoothOn U' := ⟨ho, h.contDiffOn.mono hU, fun x hx => h.isInvertible x (hU hx)⟩

theorem uniformlyBoundedFrames_of_subset_isCompact {e : Frame} {U K W : Set RealFourSpace} (he : e.IsSmoothOn U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hWK : W ⊆ K) (hWo : IsOpen W) :
    UniformlyBoundedFrames (⊤ : Filter Unit) (fun _ => W) (fun _ => e) := by
  intro k
  have hc : ∀ j : ℕ, ContinuousOn (iteratedFDeriv ℝ j e) U := fun j =>
    (he.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) he.isOpen.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen j he.isOpen hy).symm)
  have hco : ContinuousOn e.coframe U := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    exact ((he.isInvertible x hx).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have hs : ContinuousOn (fun y => ‖e.coframe y‖ + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e y‖) K :=
    ((hco.mono hKU).norm).add (continuousOn_finsetSum _ fun j _ => ((hc j).mono hKU).norm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hs
  refine ⟨M, eventually_top.2 fun _ => ⟨isSmoothOn_of_subset_of_isOpen he (hWK.trans hKU) hWo, fun x hx => ?_⟩⟩
  have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM x (hWK hx))
  have hsn : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨by linarith, fun j hj => ?_⟩
  have h2 : ‖iteratedFDeriv ℝ j e x‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i e x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i e x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have := norm_nonneg (e.coframe x)
  linarith

theorem exists_convex_tube_subset_compact_subset {U : Set RealFourSpace} (hU : IsOpen U) {q x : RealFourSpace} (hq : q ∈ U) (hx : x ∈ U)
    (hconv : Convex ℝ U) :
    ∃ δ > 0, ∃ T K : Set RealFourSpace, IsOpen T ∧ Convex ℝ T ∧ q ∈ T ∧ ball x δ ⊆ T ∧ T ⊆ K ∧
      IsCompact K ∧ K ⊆ U ∧ ∃ R, T ⊆ ball q R := by
  have hseg : IsCompact (segment ℝ q x) := by
    rw [← convexHull_pair (𝕜 := ℝ)]; exact (Set.toFinite ({q, x} : Set RealFourSpace)).isCompact_convexHull ℝ
  obtain ⟨δ, hδ, hsub⟩ := hseg.exists_cthickening_subset_open hU (hconv.segment_subset hq hx)
  have hKc : IsCompact (cthickening δ (segment ℝ q x)) := hseg.cthickening
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball q
  refine ⟨δ, hδ, thickening δ (segment ℝ q x), cthickening δ (segment ℝ q x), isOpen_thickening,
    (convex_segment q x).thickening δ, self_subset_thickening hδ _ (left_mem_segment ℝ q x),
    ball_subset_thickening (right_mem_segment ℝ q x) δ, thickening_subset_cthickening δ _, hKc, hsub,
    R, (thickening_subset_cthickening δ _).trans hR⟩

theorem diff_shadowRays_union_diff_shadowRays {U S : Set RealFourSpace} {q q' : RealFourSpace} (h : shadowRays q S ∩ shadowRays q' S = S) :
    (U \ shadowRays q S) ∪ (U \ shadowRays q' S) = U \ S := by
  rw [← sdiff_inter, h]

theorem subset_closure_diff_of_dense_compl {O Z : Set RealFourSpace} (hO : IsOpen O) (hZ : Dense Zᶜ) : O ⊆ closure (O \ Z) := by
  rw [sdiff_eq]; exact hZ.open_subset_closure_inter hO

end RadialLimitExtension
end MonopoleEquations
