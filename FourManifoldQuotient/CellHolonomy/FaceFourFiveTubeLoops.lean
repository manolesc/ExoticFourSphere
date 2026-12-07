import FourManifoldQuotient.CellHolonomy.FaceFourFiveTubePaths

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceFourFiveTube

theorem memTube_zA (θ : ℝ) : MemTube (⟨0, 3/10⟩ : ℂ) θ :=
  memTube_mk 0 (3/10) θ (by intros; linarith) (by intros; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
theorem memTube_zB (θ : ℝ) : MemTube (⟨-2, 0⟩ : ℂ) θ :=
  memTube_mk (-2) 0 θ (by intros; linarith) (by intros; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
theorem memTube_zE (θ : ℝ) : MemTube (⟨0, -3/10⟩ : ℂ) θ :=
  memTube_mk 0 (-3/10) θ (by intros; linarith) (by intros; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
theorem memTube_zO (θ : ℝ) : MemTube (⟨0, 0⟩ : ℂ) θ :=
  memTube_mk 0 0 θ (by intros; linarith) (by intros; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
theorem memTube_zR (θ : ℝ) : MemTube (⟨2, 0⟩ : ℂ) θ :=
  memTube_mk 2 0 θ (by intros; linarith) (by intros; linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem memTube_segment_zA_zB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, 3/10⟩ : ℂ) + t * ((⟨-2, 0⟩ : ℂ) - (⟨0, 3/10⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 (3/10) (-2) 0 _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zB_zE : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨-2, 0⟩ : ℂ) + t * ((⟨0, -3/10⟩ : ℂ) - (⟨-2, 0⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub (-2) 0 0 (-3/10) _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zE_zO : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, -3/10⟩ : ℂ) + t * ((⟨0, 0⟩ : ℂ) - (⟨0, -3/10⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 (-3/10) 0 0 _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zO_zA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, 0⟩ : ℂ) + t * ((⟨0, 3/10⟩ : ℂ) - (⟨0, 0⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 0 0 (3/10) _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zA_zO : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, 3/10⟩ : ℂ) + t * ((⟨0, 0⟩ : ℂ) - (⟨0, 3/10⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 (3/10) 0 0 _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zO_zE : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, 0⟩ : ℂ) + t * ((⟨0, -3/10⟩ : ℂ) - (⟨0, 0⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 0 0 (-3/10) _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zE_zR : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨0, -3/10⟩ : ℂ) + t * ((⟨2, 0⟩ : ℂ) - (⟨0, -3/10⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 0 (-3/10) 2 0 _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
theorem memTube_segment_zR_zA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    MemTube ((⟨2, 0⟩ : ℂ) + t * ((⟨0, 3/10⟩ : ℂ) - (⟨2, 0⟩ : ℂ))) (Real.pi / 2) := fun t h0 h1 =>
  memTube_add_mul_sub 2 0 0 (3/10) _ t (by intros; linarith) (by intros; linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

noncomputable abbrev basePoint : ↥(pantsTube verticalTubeRadius) := mk (⟨0, 3/10⟩ : ℂ) (Real.pi / 2) (memTube_zA _)

noncomputable def loopAroundNegOne : Path basePoint basePoint :=
  ((segmentPath (⟨0, 3/10⟩ : ℂ) (⟨-2, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zB _) memTube_segment_zA_zB).trans
      (segmentPath (⟨-2, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zB _) (memTube_zE _) memTube_segment_zB_zE)).trans
    ((segmentPath (⟨0, -3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zO _) memTube_segment_zE_zO).trans
      (segmentPath (⟨0, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zA _) memTube_segment_zO_zA))

noncomputable def loopAroundOne : Path basePoint basePoint :=
  ((segmentPath (⟨0, 3/10⟩ : ℂ) (⟨0, 0⟩ : ℂ) _ (memTube_zA _) (memTube_zO _) memTube_segment_zA_zO).trans
      (segmentPath (⟨0, 0⟩ : ℂ) (⟨0, -3/10⟩ : ℂ) _ (memTube_zO _) (memTube_zE _) memTube_segment_zO_zE)).trans
    ((segmentPath (⟨0, -3/10⟩ : ℂ) (⟨2, 0⟩ : ℂ) _ (memTube_zE _) (memTube_zR _) memTube_segment_zE_zR).trans
      (segmentPath (⟨2, 0⟩ : ℂ) (⟨0, 3/10⟩ : ℂ) _ (memTube_zR _) (memTube_zA _) memTube_segment_zR_zA))

theorem circle_exp_three_pi_div_two : Circle.exp (3 * Real.pi / 2) = Circle.exp (-(Real.pi / 2)) := by
  rw [show 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, Circle.exp_add,
    Circle.exp_two_pi, mul_one]

theorem mk_zA_three_pi_div_two : mk (⟨0, 3/10⟩ : ℂ) (3 * Real.pi / 2) (memTube_zA _) =
    mk (⟨0, 3/10⟩ : ℂ) (-(Real.pi / 2)) (memTube_zA _) := by
  apply Subtype.ext
  show (((⟨0, 3/10⟩ : ℂ), Circle.exp (3 * Real.pi / 2), (1/10 : ℝ)) : ℂ × Circle × ℝ) =
    ((⟨0, 3/10⟩ : ℂ), Circle.exp (-(Real.pi / 2)), 1/10)
  rw [circle_exp_three_pi_div_two]

noncomputable def angleLoop : Path basePoint basePoint :=
  (anglePath (⟨0, 3/10⟩ : ℂ) (Real.pi / 2) (3 * Real.pi / 2) memTube_zA).trans
    ((anglePath (⟨0, 3/10⟩ : ℂ) (-(Real.pi / 2)) (Real.pi / 2) memTube_zA).cast mk_zA_three_pi_div_two rfl)

end FaceFourFiveTube

end FourManifoldQuotient
