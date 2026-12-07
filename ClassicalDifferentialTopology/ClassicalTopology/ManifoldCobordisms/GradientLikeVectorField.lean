import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HeightFunctionNearBoundary
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NormalizedInwardField
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.TransverseVectorField
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff Bundle
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

lemma directionalDeriv_add {f : W → ℝ} {z : W} (v w : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    directionalDeriv f z (v + w) = directionalDeriv f z v + directionalDeriv f z w := by
  unfold directionalDeriv; rw [map_add]

lemma directionalDeriv_neg {f : W → ℝ} {z : W} (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    directionalDeriv f z (-v) = -directionalDeriv f z v := by
  unfold directionalDeriv; rw [map_neg]

lemma normalCoord_neg {z : W} (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    normalCoord (-v) = -normalCoord v := rfl

lemma normalCoord_sub {z : W} (v w : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    normalCoord (v - w) = normalCoord v - normalCoord w := rfl

lemma normalCoord_unitVectorZero {z : W} : normalCoord (x := z) (unitVectorZero n) = 1 := by rw [normalCoord_eq, unitVectorZero_apply_zero]

theorem directionalDeriv_nonneg_of_forall_le {f : W → ℝ} {z : W}
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z)
    (hmin : ∀ w, f z ≤ f w) {v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z}
    (hv : 0 ≤ normalCoord v) : 0 ≤ directionalDeriv f z v := by
  set a := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z with ha
  have hD : HasFDerivWithinAt (f ∘ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm)
      (mfderiv (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z)
      (range (modelWithCornersEuclideanHalfSpace (n + 1))) a := by
    have h := hf.hasMFDerivAt.2
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      id_comp] using h
  have hmin' : IsLocalMinOn (f ∘ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm)
      (range (modelWithCornersEuclideanHalfSpace (n + 1))) a :=
    Filter.Eventually.of_forall fun w => by
      show (f ∘ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm) a ≤
        (f ∘ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm) w
      simp only [comp_apply, ha, extChartAt_to_inv]
      exact hmin _
  have hcone : (v : EuclideanSpace ℝ (Fin (n + 1))) ∈
      posTangentConeAt (range (modelWithCornersEuclideanHalfSpace (n + 1))) a :=
    mem_posTangentConeAt_of_segment_subset
      ((𝓡∂ (n + 1)).convex_range.segment_subset (mem_range_self _)
        (add_mem_range_of_nonneg (mem_range_self _) hv))
  exact hmin'.hasFDerivWithinAt_nonneg hD hcone

theorem directionalDeriv_eq_zero_of_isMinOn {f : W → ℝ} {z : W}
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z)
    (hmin : ∀ w, f z ≤ f w) {v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z}
    (hv : normalCoord v = 0) : directionalDeriv f z v = 0 := by
  have h1 := directionalDeriv_nonneg_of_forall_le hf hmin (v := v) hv.symm.le
  have h2 := directionalDeriv_nonneg_of_forall_le hf hmin (v := -v) (by rw [normalCoord_neg, hv, neg_zero])
  rw [directionalDeriv_neg] at h2
  linarith

theorem directionalDeriv_eq_normalCoord_mul_of_isMinOn {f : W → ℝ} {z : W}
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z)
    (hmin : ∀ w, f z ≤ f w) (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    directionalDeriv f z v = normalCoord v * directionalDeriv f z (unitVectorZero n) := by
  set u : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z := unitVectorZero n with hu
  have hsplit : v = normalCoord v • u + (v - normalCoord v • u) := by abel
  have hu1 : normalCoord u = 1 := normalCoord_unitVectorZero
  have h0 : normalCoord (v - normalCoord v • u) = 0 := by
    rw [normalCoord_sub, normalCoord_smul, hu1, mul_one, sub_self]
  conv_lhs => rw [hsplit]
  rw [directionalDeriv_add, directionalDeriv_eq_zero_of_isMinOn hf hmin h0, add_zero, directionalDeriv_smul]

theorem normalCoord_pos_of_directionalDeriv_pos {f : W → ℝ} {z : W}
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z)
    (hmin : ∀ w, f z ≤ f w) {v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z}
    (hv : 0 < directionalDeriv f z v) : 0 < normalCoord v := by
  have hlam : 0 ≤ directionalDeriv f z (unitVectorZero n) :=
    directionalDeriv_nonneg_of_forall_le hf hmin (by rw [normalCoord_unitVectorZero]; exact zero_le_one)
  rw [directionalDeriv_eq_normalCoord_mul_of_isMinOn hf hmin v] at hv
  rcases hlam.eq_or_lt with h | h
  · rw [← h, mul_zero] at hv; exact absurd hv (lt_irrefl 0)
  · exact (pos_iff_pos_of_mul_pos hv).2 h

lemma directionalDeriv_const_sub {f : W → ℝ} {z : W}
    (hf : MDifferentiableAt (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f z) (c : ℝ)
    (v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) z) :
    directionalDeriv (fun w => c - f w) z v = -directionalDeriv f z v := by
  have h := ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.directionalDeriv_comp (g := fun t => c - t) (β := f)
    ((hasDerivAt_id (f z)).const_sub c) hf v
  rw [neg_one_mul] at h
  exact h

variable [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [SigmaCompactSpace W]

theorem exists_vectorField_directionalDeriv_eq_one_on [NormalSpace W] {f : W → ℝ}
    (hf : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {a' a'' : ℝ}
    (ha : a'' < a')
    (hcrit : ∀ x, f x ≤ a' → mfderiv (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ X : (x : W) → TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) x,
      ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
        (modelWithCornersEuclideanHalfSpace (n + 1)).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace (n + 1)) W)) ∧
        ∀ x, f x ≤ a'' → directionalDeriv f x (X x) = 1 := by
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersEuclideanHalfSpace (n + 1)) (n := (⊤ : ℕ∞))
    (isClosed_le continuous_const hf.continuous : IsClosed {x | a' ≤ f x})
    (isClosed_le hf.continuous continuous_const : IsClosed {x | f x ≤ a''})
    (Set.disjoint_left.2 fun x (hx : a' ≤ f x) (hx' : f x ≤ a'') => by linarith)
  have hsupp : ∀ x ∈ tsupport ρ, f x ≤ a' := by
    obtain ⟨N, hN, hNsub, hρN⟩ := mem_nhdsSet_iff_exists.1 hρ0
    have h1 : tsupport ρ ⊆ Nᶜ :=
      closure_minimal (fun y hy hyN => hy (hρN hyN)) hN.isClosed_compl
    intro x hx
    by_contra hxa
    exact h1 hx (hNsub (le_of_lt (not_le.1 hxa)))
  obtain ⟨X, hX, hXρ, -⟩ := ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.exists_vectorField_mfderiv_eq
    (I := modelWithCornersEuclideanHalfSpace (n + 1)) hf ρ.contMDiff
    (fun x hx => hcrit x (hsupp x hx))
  refine ⟨X, hX, fun x hx => ?_⟩
  show mfderiv (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) f x (X x) = (1 : ℝ)
  rw [hXρ x, hρ1.self_of_nhdsSet x hx]

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

universe u

variable {n : ℕ} (C : ManifoldTriad.{u} n)

structure GradientLikeVectorField (f : C.total → ℝ) where
  vectorField : (x : C.total) → TangentSpace (𝓡∂ (n + 1)) x
  contMDiff : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
    (fun x => (⟨x, vectorField x⟩ : TangentBundle (𝓡∂ (n + 1)) C.total))
  directionalDeriv_eq_one : ∀ x, directionalDeriv f x (vectorField x) = 1
  normalCoord_pos_of_mem_incoming : ∀ z ∈ range C.incomingInclusion, 0 < normalCoord (vectorField z)
  normalCoord_neg_of_mem_outgoing : ∀ z ∈ range C.outgoingInclusion, normalCoord (vectorField z) < 0

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
