import FourManifoldQuotient.CellHolonomy.AlternatingRankSumContractibleProduct

open scoped ContinuousMap
open Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace FourManifoldQuotient.LineArrangementComplement

variable {E : Type} [MetricSpace E]

def radiusObstructionSet (Y : Set (E × ℂ)) : Set (E × ℂ) := Yᶜ ∪ {p | 1 ≤ ‖p.2‖}

noncomputable def tubeRadius (Y : Set (E × ℂ)) (e : E) : ℝ := Metric.infDist (e, (0 : ℂ)) (radiusObstructionSet Y)

def zeroSection (Y : Set (E × ℂ)) : Set E := {e | (e, (0 : ℂ)) ∈ Y}

def nonzeroLocus (Y : Set (E × ℂ)) : Set ↥Y := {q | q.1.2 ≠ 0}

def tubeNbhd (Y : Set (E × ℂ)) : Set ↥Y := {q | ‖q.1.2‖ < tubeRadius Y q.1.1}

@[fun_prop]
theorem continuous_tubeRadius (Y : Set (E × ℂ)) : Continuous (tubeRadius Y) :=
  (Metric.continuous_infDist_pt _).comp (by fun_prop)

theorem tubeRadius_pos {Y : Set (E × ℂ)} (hY : IsOpen Y) {e : E} (he : (e, (0 : ℂ)) ∈ Y) :
    0 < tubeRadius Y e := by
  have hK : IsClosed (radiusObstructionSet Y) :=
    hY.isClosed_compl.union (isClosed_le continuous_const (by fun_prop))
  refine (hK.notMem_iff_infDist_pos ⟨(e, 1), Or.inr (by simp)⟩).1 ?_
  rintro (h | h)
  · exact h he
  · simp only [mem_ofPred_eq, norm_zero] at h
    linarith

theorem mem_of_norm_lt_tubeRadius {Y : Set (E × ℂ)} {e : E} {z : ℂ} (h : ‖z‖ < tubeRadius Y e) : (e, z) ∈ Y := by
  have : (e, z) ∉ radiusObstructionSet Y := by
    apply Metric.notMem_of_dist_lt_infDist (x := (e, (0 : ℂ)))
    unfold tubeRadius at h
    simpa [Prod.dist_eq, dist_zero_left] using h
  by_contra h'
  exact this (Or.inl h')

theorem mem_zero_of_norm_lt_tubeRadius {Y : Set (E × ℂ)} {e : E} {z : ℂ} (h : ‖z‖ < tubeRadius Y e) : (e, (0 : ℂ)) ∈ Y :=
  mem_of_norm_lt_tubeRadius (lt_of_le_of_lt (by simp) h)

theorem isOpen_nonzeroLocus (Y : Set (E × ℂ)) : IsOpen (nonzeroLocus Y) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem isOpen_tubeNbhd (Y : Set (E × ℂ)) : IsOpen (tubeNbhd Y) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem nonzeroLocus_union_tubeNbhd {Y : Set (E × ℂ)} (hY : IsOpen Y) : nonzeroLocus Y ∪ tubeNbhd Y = univ := by
  ext q
  simp only [mem_union, mem_univ, iff_true]
  by_cases h : q.1.2 = 0
  · right
    have hq : (q.1.1, (0 : ℂ)) ∈ Y := by
      have := q.2
      rwa [← h]
    show ‖q.1.2‖ < tubeRadius Y q.1.1
    rw [h, norm_zero]
    exact tubeRadius_pos hY hq
  · exact Or.inl h

noncomputable def unionHomeomorph {Y : Set (E × ℂ)} (hY : IsOpen Y) : ↥(nonzeroLocus Y ∪ tubeNbhd Y) ≃ₜ ↥Y :=
  (Homeomorph.setCongr (nonzeroLocus_union_tubeNbhd hY)).trans (Homeomorph.Set.univ _)

noncomputable def nonzeroLocusHomeomorph (Y : Set (E × ℂ)) : ↥(nonzeroLocus Y) ≃ₜ ↥{p | p ∈ Y ∧ p.2 ≠ 0} where
  toFun q := ⟨q.1.1, q.1.2, q.2⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv q := rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end FourManifoldQuotient.LineArrangementComplement
