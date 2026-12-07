import MonopoleEquations.CuspNeckDensities.NeckRescaleIdentities
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

lemma exp_neg_five_le : Real.exp (-5) ≤ 1 / 20 := by
  have h1 : (2:ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2:ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  rw [Real.exp_neg, h2, inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num at h3 ⊢; linarith

lemma exp_neg_le_of_five_le {a : ℝ} (ha : 5 ≤ a) : Real.exp (-a) ≤ 1 / 20 :=
  le_trans (Real.exp_le_exp.2 (by linarith)) exp_neg_five_le

lemma isOpen_largeModulusPairs : IsOpen largeModulusPairs :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

lemma latticePoint_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma neg_conj_latticePoint (l : ℝ) (j k : ℤ) : -conj (rectangularLatticePoint l j k) = rectangularLatticePoint l (-j) k := by
  apply Complex.ext <;> simp [latticePoint_re, latticePoint_im]

lemma neg_latticePoint (l : ℝ) (j k : ℤ) : -rectangularLatticePoint l j k = rectangularLatticePoint l (-j) (-k) := by
  apply Complex.ext <;> simp [latticePoint_re, latticePoint_im]

lemma isSmoothDiffeomorphFamily_congr_inverse {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {W : Set E} {f g g' : E → A → A} (h : IsSmoothDiffeomorphFamily W f g) (hg : ∀ p ∈ W, g p = g' p) :
    IsSmoothDiffeomorphFamily W f g' where
  contDiffOn_map := h.contDiffOn_map
  contDiffOn_inv := h.contDiffOn_inv.congr fun q hq => by rw [hg q.1 hq.1]
  left_inv p hp x := by rw [← hg p hp]; exact h.left_inv p hp x
  right_inv p hp x := by rw [← hg p hp]; exact h.right_inv p hp x

lemma mapsTo_largeModulusPairs_positiveQuadrant : MapsTo id largeModulusPairs positiveQuadrant := fun p hp => by
  have h1 : 10 < p.1 := hp.1
  have h2 : 10 < p.2 := hp.2
  exact ⟨show 0 < p.1 by linarith, show 0 < p.2 by linarith⟩

lemma isSmoothDiffeomorphFamily_radialNeckRescale (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hD : SmoothDiffeoFamilyClosure) :
    IsSmoothDiffeomorphFamily largeModulusPairs (fun p : ℝ × ℝ => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1) :=
  (hD (E' := ℝ × ℝ) positiveQuadrant (fun p : ℝ × ℝ => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1)
    (fun p : ℝ × ℝ => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1)).2.2.1 largeModulusPairs id contDiffOn_id mapsTo_largeModulusPairs_positiveQuadrant
    (hN G Gi hG).2.2.1

lemma isSmoothDiffeomorphFamily_stripNeckRescale (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hD : SmoothDiffeoFamilyClosure) :
    IsSmoothDiffeomorphFamily largeModulusPairs (fun p : ℝ × ℝ => stripNeckRescale G Gi p.1 p.2) (fun p => stripNeckRescale G Gi p.2 p.1) :=
  (hD (E' := ℝ × ℝ) positiveQuadrant (fun p : ℝ × ℝ => stripNeckRescale G Gi p.1 p.2) (fun p => stripNeckRescale G Gi p.2 p.1)
    (fun p : ℝ × ℝ => stripNeckRescale G Gi p.1 p.2) (fun p => stripNeckRescale G Gi p.2 p.1)).2.2.1 largeModulusPairs id contDiffOn_id mapsTo_largeModulusPairs_positiveQuadrant
    (hN G Gi hG).2.2.2.1

lemma radialNeckRescale_eq_self_of_mem_largeModulusPairs (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) : ∀ p ∈ largeModulusPairs, ∀ ζ : ℂ, 1 / 20 ≤ ‖ζ‖ →
    radialNeckMap G Gi p.1 p.2 ζ = ζ := by
  intro p hp ζ hζ
  have hm : 10 < min p.1 p.2 := lt_min hp.1 hp.2
  exact radialNeckRescale_eq_self_of_exp_le_norm hN hG (by linarith [hp.1]) (by linarith [hp.2])
    (le_trans (exp_neg_le_of_five_le (by linarith)) hζ)

lemma latticeTransplant_radialNeckRescale_spec (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hD : SmoothDiffeoFamilyClosure) (hL : LatticeTransplantSmoothFamily) {L a b : ℝ} (hL4 : 4 ≤ L)
    (ha : 10 < a) (hb : 10 < b) (z : ℂ) :
    (∀ j k, latticeTransplant L (radialNeckMap G Gi a b) (z + rectangularLatticePoint L j k) = latticeTransplant L (radialNeckMap G Gi a b) z + rectangularLatticePoint L j k) ∧
    (∀ j k, ‖z - rectangularLatticePoint L j k‖ < 1 → latticeTransplant L (radialNeckMap G Gi a b) z =
      rectangularLatticePoint L j k + twoArtanhHalf (radialNeckMap G Gi a b (localCoordAtOne (exp (z - rectangularLatticePoint L j k)))) ∧
      ‖latticeTransplant L (radialNeckMap G Gi a b) z - rectangularLatticePoint L j k‖ < 1) ∧
    (1 / 10 ≤ ‖latticeReduce L z‖ → latticeTransplant L (radialNeckMap G Gi a b) z = z) ∧
    (‖latticeReduce L z‖ < 1 / 10 → ‖latticeReduce L (latticeTransplant L (radialNeckMap G Gi a b) z)‖ < 1 / 10) :=
  (hL (E := ℝ × ℝ) largeModulusPairs (fun _ => L) (fun p => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1) isOpen_largeModulusPairs
    contDiffOn_const (fun _ _ => hL4) (isSmoothDiffeomorphFamily_radialNeckRescale hN hG hD) (radialNeckRescale_eq_self_of_mem_largeModulusPairs hN hG)).2 (a, b) ⟨ha, hb⟩ z

lemma latticeTransplant_eq_of_norm_latticeReduce_lt {l : ℝ} {f : ℂ → ℂ} {z : ℂ} (h : ‖latticeReduce l z‖ < 1 / 2) :
    latticeTransplant l f z = rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) + twoArtanhHalf (f (localCoordAtOne (exp (latticeReduce l z)))) := by
  rw [latticeTransplant, if_pos h]

lemma latticeTransplant_eq_self_of_half_le_norm_latticeReduce {l : ℝ} {f : ℂ → ℂ} {z : ℂ} (h : ¬ ‖latticeReduce l z‖ < 1 / 2) : latticeTransplant l f z = z := by
  rw [latticeTransplant, if_neg h]

lemma latticeTransplant_eq_self_of_forall_half_le_norm_sub {l : ℝ} {f : ℂ → ℂ} {z : ℂ} (h : ∀ j k, 1 / 2 ≤ ‖z - rectangularLatticePoint l j k‖) : latticeTransplant l f z = z :=
  latticeTransplant_eq_self_of_half_le_norm_latticeReduce (not_lt.2 (h _ _))

lemma latticeReduce_eq_self_of_latticeIndex_eq_zero {l : ℝ} {y : ℂ} (hj : realLatticeIndex l y = 0) (hk : imagLatticeIndex y = 0) : latticeReduce l y = y := by
  simp [latticeReduce, hj, hk, latticePoint_zero]

lemma latticeIndex_eq_zero_of_norm_lt_two (hA : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) {y : ℂ} (hy : ‖y‖ < 2) : realLatticeIndex l y = 0 ∧ imagLatticeIndex y = 0 := by
  have := ((hA.abs_re_le_abs_im_le_reduce l hl y).2.2 0 0).2.2.2 (by rwa [latticePoint_zero, sub_zero])
  exact this

lemma latticeReduce_idem (hA : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : latticeReduce l (latticeReduce l z) = latticeReduce l z :=
  latticeReduce_eq_self_of_latticeIndex_eq_zero (latticeIndex_latticeReduce_eq_zero hA hl z).1 (latticeIndex_latticeReduce_eq_zero hA hl z).2

end MonopoleEquations.RadialNeckRescaleTransplant
