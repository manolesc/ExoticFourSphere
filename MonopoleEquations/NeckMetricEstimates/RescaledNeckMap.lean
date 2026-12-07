import MonopoleEquations.NeckMetricEstimates.NeckRescaleSmoothness
import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsOperations
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace NeckRescaleDerivBounds

variable {G Gi : ℝ → ℝ}

theorem abs_sub_one_lt_of_mem_ball {t : ℝ × ℝ × ℝ} {r : ℝ} (ht : t ∈ ball ((1, 1, 1) : ℝ × ℝ × ℝ) r) :
    |t.1 - 1| < r ∧ |t.2.1 - 1| < r ∧ |t.2.2 - 1| < r := by
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at ht
  simp only [Real.dist_eq, max_lt_iff] at ht
  exact ht

theorem abs_sub_one_le_of_mem_closedBall {t : ℝ × ℝ × ℝ} {r : ℝ} (ht : t ∈ closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) r) :
    |t.1 - 1| ≤ r ∧ |t.2.1 - 1| ≤ r ∧ |t.2.2 - 1| ≤ r := by
  rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq] at ht
  simp only [Real.dist_eq, max_le_iff] at ht
  exact ht

theorem coords_mem_Icc_of_mem_closedBall {t : ℝ × ℝ × ℝ} (ht : t ∈ closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) :
    (9 / 10 ≤ t.1 ∧ t.1 ≤ 11 / 10) ∧ (9 / 10 ≤ t.2.1 ∧ t.2.1 ≤ 11 / 10) ∧
      (9 / 10 ≤ t.2.2 ∧ t.2.2 ≤ 11 / 10) := by
  obtain ⟨a, b, c⟩ := abs_sub_one_le_of_mem_closedBall ht
  rw [abs_le] at a b c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem coords_mem_Ioo_of_mem_ball {t : ℝ × ℝ × ℝ} (ht : t ∈ ball ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 5)) :
    (4 / 5 < t.1 ∧ t.1 < 6 / 5) ∧ (4 / 5 < t.2.1 ∧ t.2.1 < 6 / 5) ∧
      (4 / 5 < t.2.2 ∧ t.2.2 < 6 / 5) := by
  obtain ⟨a, b, c⟩ := abs_sub_one_lt_of_mem_ball ht
  rw [abs_lt] at a b c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem norm_le_two_of_mem_closedBall {t : ℝ × ℝ × ℝ} (ht : t ∈ closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) :
    ‖t‖ ≤ 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := coords_mem_Icc_of_mem_closedBall ht
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

def rescaledMapDomain : Set (ℝ × ℝ × (ℝ × ℝ × ℝ)) :=
  {q | 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2.2 ∧ q.2.1 * q.2.2.2.2 < q.2.2.1}

theorem isOpen_rescaledMapDomain : IsOpen rescaledMapDomain := by
  have e1 : IsOpen {q : ℝ × ℝ × (ℝ × ℝ × ℝ) | 0 < q.2.1} := isOpen_lt continuous_const (by fun_prop)
  have e2 : IsOpen {q : ℝ × ℝ × (ℝ × ℝ × ℝ) | 0 < q.2.2.1} := isOpen_lt continuous_const (by fun_prop)
  have e3 : IsOpen {q : ℝ × ℝ × (ℝ × ℝ × ℝ) | 0 < q.2.2.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have e4 : IsOpen {q : ℝ × ℝ × (ℝ × ℝ × ℝ) | q.2.1 * q.2.2.2.2 < q.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact e1.inter (e2.inter (e3.inter e4))

def rescaledMap (G Gi : ℝ → ℝ) (q : ℝ × ℝ × (ℝ × ℝ × ℝ)) : ℝ :=
  q.1 * q.2.2.2.1 / q.2.1 * Gi (q.1 * q.2.2.2.1 / q.2.2.1 * G (q.2.1 * q.2.2.2.2 / q.2.2.1))

theorem contDiffAt_rescaledMap (h : IsNeckCoordinate G Gi) {z : ℝ × ℝ × (ℝ × ℝ × ℝ)} (hz : z ∈ rescaledMapDomain) : ContDiffAt ℝ ∞ (rescaledMap G Gi) z := by
  obtain ⟨hb, h1, h3, hlt⟩ := hz
  have cα : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.1) := by fun_prop
  have cβ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.1) := by fun_prop
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.1) := by fun_prop
  have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.2.1) := by fun_prop
  have c3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.2.2) := by fun_prop
  have aIn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.1 * q.2.2.2.2 / q.2.2.1) z :=
    (cβ.mul c3).contDiffAt.div c1.contDiffAt h1.ne'
  have hm : z.2.1 * z.2.2.2.2 / z.2.2.1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hb h3) h1, (div_lt_one h1).2 hlt⟩
  have aG := contDiffAt_neckCoordinate_comp h aIn hm
  have aArg := ((cα.mul c2).contDiffAt.div c1.contDiffAt h1.ne').mul aG
  have aGi := contDiffAt_neckCoordinateInv_comp h aArg
  exact ((cα.mul c2).contDiffAt.div cβ.contDiffAt hb.ne').mul aGi

theorem isSmoothNear_rescaledMap (h : IsNeckCoordinate G Gi) {z : ℝ × ℝ × (ℝ × ℝ × ℝ)} (hz : z ∈ rescaledMapDomain) : IsSmoothNear (rescaledMap G Gi) z := by
  filter_upwards [isOpen_rescaledMapDomain.mem_nhds hz] with y hy using contDiffAt_rescaledMap h hy

end NeckRescaleDerivBounds
end MonopoleEquations
