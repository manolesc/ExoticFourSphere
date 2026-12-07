import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationSignPaths
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvertibleCompactPerturbationPaths

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_isFiniteRank_joinedIn_one_add (hC : ApproximableIsClosedIdeal) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) :
    ∃ K : E →L[ℝ] E, IsFiniteRank K ∧ JoinedIn (invertibleCompactPerturbations E) T (1 + K) := by
  obtain ⟨r, hr, hball⟩ := exists_ball_subset_isInvertible hT.1
  obtain ⟨K, hK, hd⟩ := Metric.mem_closure_iff.1 hT.2 r hr
  refine ⟨K, hK, joinedIn_of_dist_lt hC hball hT ?_ ?_⟩
  · simpa using (hC E E E).1 K hK
  · rw [dist_comm] at hd
    rw [dist_eq_norm] at hd ⊢
    convert hd using 2; abel

theorem comp_mem_invertibleCompactPerturbations (hC : ApproximableIsClosedIdeal) {S T : E →L[ℝ] E} (hS : S ∈ invertibleCompactPerturbations E) (hT : T ∈ invertibleCompactPerturbations E) :
    S ∘L T ∈ invertibleCompactPerturbations E := by
  refine ⟨hS.1.comp hT.1, ?_⟩
  have : S ∘L T - 1 = S ∘L (T - 1) + (S - 1) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, map_sub]
    abel
  rw [this]; exact isFiniteRankLimit_add hC (isFiniteRankLimit_comp hC S hT.2) hS.2

theorem joinedIn_comp (hC : ApproximableIsClosedIdeal) {S S' T T' : E →L[ℝ] E} (h1 : JoinedIn (invertibleCompactPerturbations E) S S')
    (h2 : JoinedIn (invertibleCompactPerturbations E) T T') : JoinedIn (invertibleCompactPerturbations E) (S ∘L T) (S' ∘L T') := by
  obtain ⟨γ, hγ⟩ := h1
  obtain ⟨δ, hδ⟩ := h2
  refine ⟨{ toFun := fun t => γ t ∘L δ t,
            continuous_toFun := γ.continuous.clm_comp δ.continuous,
            source' := by simp, target' := by simp }, fun t => ?_⟩
  exact comp_mem_invertibleCompactPerturbations hC (hγ t) (hδ t)

theorem joinedIn_map {f : (E →L[ℝ] E) → (F →L[ℝ] F)} (hf : Continuous f)
    (hmap : ∀ X ∈ invertibleCompactPerturbations E, f X ∈ invertibleCompactPerturbations F) {X Y : E →L[ℝ] E} (h : JoinedIn (invertibleCompactPerturbations E) X Y) :
    JoinedIn (invertibleCompactPerturbations F) (f X) (f Y) :=
  (h.map hf).mono (Set.image_subset_iff.2 hmap)

theorem mapsTo_of_sub_mem {A : E →L[ℝ] E} {W : Submodule ℝ E} (hA : ∀ x, A x - x ∈ W) :
    ∀ x ∈ W, (A : E →ₗ[ℝ] E) x ∈ W := by
  intro x hx
  have := W.add_mem (hA x) hx
  simpa using this

theorem compactPerturbationSign_eq_one_iff_det_pos (hF : SignFiniteRankEqDetSign) {A : E →L[ℝ] E} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hA : ∀ x, A x - x ∈ W) (hi : A.IsInvertible) :
    compactPerturbationSign A = 1 ↔ 0 < LinearMap.det ((A : E →ₗ[ℝ] E).restrict (mapsTo_of_sub_mem hA)) :=
  hF E A W (mapsTo_of_sub_mem hA) hi hA

theorem det_restrict_ne_zero {A : E →L[ℝ] E} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hA : ∀ x, A x - x ∈ W) (hi : A.IsInvertible) :
    LinearMap.det ((A : E →ₗ[ℝ] E).restrict (mapsTo_of_sub_mem hA)) ≠ 0 := by
  have hu : IsUnit ((A : E →ₗ[ℝ] E).restrict (mapsTo_of_sub_mem hA)) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    have : A (x : E) = 0 := by
      have := congrArg Subtype.val hx; simpa using this
    simpa using hi.injective (this.trans (map_zero A).symm)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

theorem int_eq_mul_of_eq_one_iff_pos {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : a = 1 ↔ 0 < x) (h2 : b = 1 ↔ 0 < y)
    (h3 : c = 1 ↔ 0 < x * y) : c = a * b := by
  rcases hx.lt_or_gt with hx' | hx' <;> rcases hy.lt_or_gt with hy' | hy'
  · have : 0 < x * y := mul_pos_of_neg_of_neg hx' hy'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all <;> (try linarith)
  · have : x * y < 0 := mul_neg_of_neg_of_pos hx' hy'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all <;> (try linarith)
  · have : x * y < 0 := mul_neg_of_pos_of_neg hx' hy'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all <;> (try linarith)
  · have : 0 < x * y := mul_pos hx' hy'
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all <;> (try linarith)

theorem compactPerturbationSign_comp (hC : ApproximableIsClosedIdeal) (hF : SignFiniteRankEqDetSign) {S T : E →L[ℝ] E} (hS : S ∈ invertibleCompactPerturbations E)
    (hT : T ∈ invertibleCompactPerturbations E) : compactPerturbationSign (S ∘L T) = compactPerturbationSign S * compactPerturbationSign T := by
  obtain ⟨K, hK, hSK⟩ := exists_isFiniteRank_joinedIn_one_add hC hS
  obtain ⟨L, hL, hTL⟩ := exists_isFiniteRank_joinedIn_one_add hC hT
  have : FiniteDimensional ℝ K.range := hK
  have : FiniteDimensional ℝ L.range := hL
  set W : Submodule ℝ E := K.range ⊔ L.range
  have hA : ∀ x, (1 + K) x - x ∈ W := fun x => by
    simpa using Submodule.mem_sup_left (LinearMap.mem_range_self (K : E →ₗ[ℝ] E) x)
  have hB : ∀ x, (1 + L) x - x ∈ W := fun x => by
    simpa using Submodule.mem_sup_right (LinearMap.mem_range_self (L : E →ₗ[ℝ] E) x)
  have hAB : ∀ x, ((1 + K) ∘L (1 + L)) x - x ∈ W := fun x => by
    rw [show ((1 + K) ∘L (1 + L)) x - x = ((1 + K) ((1 + L) x) - (1 + L) x) + ((1 + L) x - x) by
      rw [ContinuousLinearMap.comp_apply]; abel]
    exact W.add_mem (hA ((1 + L) x)) (hB x)
  have hSA := compactPerturbationSign_eq_of_joinedIn hSK
  have hTB := compactPerturbationSign_eq_of_joinedIn hTL
  have hSTAB := compactPerturbationSign_eq_of_joinedIn (joinedIn_comp hC hSK hTL)
  have hiA := (hSK.target_mem).1
  have hiB := (hTL.target_mem).1
  have hiAB := hiA.comp hiB
  have hdet : LinearMap.det (LinearMap.restrict (((1 + K) ∘L (1 + L) : E →L[ℝ] E) : E →ₗ[ℝ] E)
      (mapsTo_of_sub_mem hAB)) = LinearMap.det (LinearMap.restrict ((1 + K : E →L[ℝ] E) : E →ₗ[ℝ] E)
      (mapsTo_of_sub_mem hA)) * LinearMap.det (LinearMap.restrict ((1 + L : E →L[ℝ] E) : E →ₗ[ℝ] E)
      (mapsTo_of_sub_mem hB)) := by
    rw [← LinearMap.det_comp]; rfl
  rw [hSTAB, hSA, hTB]
  refine int_eq_mul_of_eq_one_iff_pos (compactPerturbationSign_eq_one_or_eq_neg_one _) (compactPerturbationSign_eq_one_or_eq_neg_one _) (compactPerturbationSign_eq_one_or_eq_neg_one _) (det_restrict_ne_zero W hA hiA)
    (det_restrict_ne_zero W hB hiB) (compactPerturbationSign_eq_one_iff_det_pos hF W hA hiA) (compactPerturbationSign_eq_one_iff_det_pos hF W hB hiB) ?_
  rw [← hdet]; exact compactPerturbationSign_eq_one_iff_det_pos hF W hAB hiAB

end InvertibleCompactPerturbationPaths
end MonopoleEquations
