import MonopoleEquations.SectionSpacesAndFibreAlgebras.BilinearJetNormBound
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem exists_levelNorm_bilinear_le (hJ : LocalJetEstimates) (hC : ChartJetNormBound) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ')
    (hσ'' : IsEquivalentToCoordinateNorm σ'') (K : CompactShrinking 𝒜) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ C0, 0 ≤ C0 ∧ ∀ (R : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (D : 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) (c : ℝ),
      (∀ a, ContDiffOn ℝ ∞ (D a) (𝒜.chartTarget a)) → IsPointwiseBilinearRepresentedBy R D → 0 ≤ c →
      (∀ a, ∀ x ∈ K.compactPiece a, ∀ i ≤ j, ‖iteratedFDeriv ℝ i (D a) x‖ ≤ c) →
      ∀ u v, σ''.levelNorm j (R u v) ≤ C0 * c * σ.levelNorm m u * σ'.levelNorm j v := by
  choose E hE0 hE using fun a => exists_integralJetNormSq_bilinear_le (κ'' := κ'') hJ hC hκ hκ' hσ hσ' K a hm hj
  obtain ⟨C'', hC''0, h''⟩ := hσ'' K j
  have hF0 : 0 ≤ C'' * ∑ a, E a := mul_nonneg hC''0.le (Finset.sum_nonneg fun a _ => hE0 a)
  refine ⟨Real.sqrt (C'' * ∑ a, E a), Real.sqrt_nonneg _, fun R D c hD hR hc hDc u v => ?_⟩
  have hip : σ''.innerForm j (R u v) (R u v) ≤ (C'' * ∑ a, E a) * c ^ 2 * (σ.innerForm m u u * σ'.innerForm j v v) := by
    calc σ''.innerForm j (R u v) (R u v) ≤ C'' * K.jetNormSq j (R u v).1 := (h'' _).1
      _ ≤ C'' * ∑ a, E a * c ^ 2 * (σ.innerForm m u u * σ'.innerForm j v v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
            hE a R D c hD hR hc (hDc a) u v) hC''0.le
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  unfold InnerProductScale.levelNorm
  calc Real.sqrt (σ''.innerForm j (R u v) (R u v))
      ≤ Real.sqrt ((C'' * ∑ a, E a) * c ^ 2 * (σ.innerForm m u u * σ'.innerForm j v v)) := Real.sqrt_le_sqrt hip
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hF0 (sq_nonneg c)), Real.sqrt_mul hF0, Real.sqrt_sq hc,
        Real.sqrt_mul (innerProductScale_inner_self_nonneg σ m u)]
      ring

theorem exists_levelNorm_le_of_iteratedFDeriv_le {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (K : CompactShrinking 𝒜) (k : ℕ) :
    ∃ C0, 0 ≤ C0 ∧ ∀ (w : κ.smoothSections) (c : ℝ), 0 ≤ c →
      (∀ a, ∀ x ∈ K.compactPiece a, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (w.1 a) x‖ ≤ c) → σ.levelNorm k w ≤ C0 * c := by
  obtain ⟨C, hC0, hC⟩ := hσ K k
  set V := ∑ a, volume.real (K.compactPiece a)
  have hVnonneg : 0 ≤ V := Finset.sum_nonneg fun a _ => measureReal_nonneg
  refine ⟨Real.sqrt (C * (((k : ℝ) + 1) * V)), Real.sqrt_nonneg _, fun w c hc hw => ?_⟩
  have hfn : ∀ a, integralJetNormSq (K.compactPiece a) k (w.1 a) ≤ ((k : ℝ) + 1) * c ^ 2 * volume.real (K.compactPiece a) := fun a => by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K.compactPiece a)
      (f := fun x => jetNormSq k (w.1 a) x) (C := ((k : ℝ) + 1) * c ^ 2) (K.isCompact a).measure_lt_top
      fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (jetNormSq_nonneg _ _ _)]
        exact jetNormSq_le_of_norm_iteratedFDeriv_le _ x k hc (hw a x hx)
    exact (le_abs_self _).trans (by simpa [integralJetNormSq, Real.norm_eq_abs] using h1)
  have hip : σ.innerForm k w w ≤ (C * (((k : ℝ) + 1) * V)) * c ^ 2 := by
    calc σ.innerForm k w w ≤ C * K.jetNormSq k w.1 := (hC w).1
      _ ≤ C * ∑ a, ((k : ℝ) + 1) * c ^ 2 * volume.real (K.compactPiece a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hfn a) hC0.le
      _ = _ := by rw [← Finset.mul_sum]; ring
  unfold InnerProductScale.levelNorm
  calc Real.sqrt (σ.innerForm k w w) ≤ Real.sqrt ((C * (((k : ℝ) + 1) * V)) * c ^ 2) := Real.sqrt_le_sqrt hip
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem exists_norm_iteratedFDeriv_sub_timeDeriv_le_sq {F : ℝ → 𝒜.LocalFamily L} (hF : IsJointlySmooth F) (K : CompactShrinking 𝒜) (t : ℝ) (j : ℕ) :
    ∃ c0, 0 ≤ c0 ∧ ∀ h : ℝ, |h| ≤ 1 → ∀ a, ∀ x ∈ K.compactPiece a, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (fun y => F (t + h) a y - F t a y - h • timeDeriv F t a y) x‖ ≤ c0 * h ^ 2 := by
  choose C hC0 hC using fun a i => exists_norm_iteratedFDerivSnd_sub_sub_smul_le_mul_sq (hF a) (isOpen_chartTarget a) (K.isCompact a) (K.subset_chartTarget a) t i
  refine ⟨∑ a, ∑ i ∈ Finset.range (j + 1), C a i,
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => hC0 a i, fun h hh a x hx i hi => ?_⟩
  have hle : C a i ≤ ∑ a, ∑ i ∈ Finset.range (j + 1), C a i :=
    (Finset.single_le_sum (f := fun i => C a i) (fun i _ => hC0 a i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (Finset.single_le_sum (f := fun a => ∑ i ∈ Finset.range (j + 1), C a i)
        (fun a _ => Finset.sum_nonneg fun i _ => hC0 a i) (Finset.mem_univ a))
  exact (congrArg norm (iteratedFDeriv_sub_sub_smul_derivFst_eq (hF a) (isOpen_chartTarget a) (K.subset_chartTarget a hx) t h i)).trans_le
    ((hC a i h hh x hx).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg h)))
end

end SectionAndBilinearPaths
end MonopoleEquations
