import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.RadialAndCylinderGauges.RegularSolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BasePointOrbitDistance
open PlanarFieldEquations

def basePointBifundamentalCoeff (i : BifundamentalIndex) : ℝ := ![![1, 0, 0], ![0, 1 / √2, 1 / √2]] i.1 i.2

theorem basePointSpinor_inl (i : BifundamentalIndex) : basePointSpinor (.inl i) = basePointBifundamentalCoeff i • imaginaryUnits i.2 := rfl
theorem basePointSpinor_inr_zero : basePointSpinor (.inr 0) = 1 := rfl
theorem basePointSpinor_inr_one : basePointSpinor (.inr 1) = 0 := rfl

theorem groupAction_apply (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.groupAction g v i =
    ∑ j, v j * blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1)) i j := rfl

def bifundamentalActBasePoint (g : GaugeAmbientAlgebra 2 2) (i : BifundamentalIndex) : ℍ :=
  ∑ j : BifundamentalIndex, (complexMulMatrix (g.2 0) i.1 j.1 * conjImMatrix (g.1 1) i.2 j.2) • basePointSpinor (.inl j)

theorem groupAction_basePointSpinor_inl (g : GaugeAmbientAlgebra 2 2) (i : BifundamentalIndex) : bifundamentalDoubletFirstRep.groupAction g basePointSpinor (.inl i) = bifundamentalActBasePoint g i * star (g.1 0) := by
  rw [groupAction_apply, Fintype.sum_sum_type]
  simp [blockDiagonal, bifundamentalMatrix, bifundamentalActBasePoint, Finset.sum_mul]

theorem groupAction_basePointSpinor_inr (g : GaugeAmbientAlgebra 2 2) (a : Fin 2) : bifundamentalDoubletFirstRep.groupAction g basePointSpinor (.inr a) = complexMulMatrix (g.2 1) a 0 • star (g.1 0) := by
  rw [groupAction_apply, Fintype.sum_sum_type]
  simp [blockDiagonal, doubletMatrix, Fin.sum_univ_two, basePointSpinor_inr_zero, basePointSpinor_inr_one]

theorem sq_norm_eq_sum_inl_add_sum_inr (v : MatterSpace) :
    ‖v‖ ^ 2 = (∑ i : BifundamentalIndex, ‖v (.inl i)‖ ^ 2) + ∑ b : Fin 2, ‖v (.inr b)‖ ^ 2 := by
  rw [QuaternionInnerProductSpace.norm_sq_eq_normSqSum, normSqSum, Fintype.sum_sum_type]

theorem complex_sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem sum_sq_norm_groupAction_sub_basePointSpinor_inr {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∑ b : Fin 2, ‖(bifundamentalDoubletFirstRep.groupAction g basePointSpinor - basePointSpinor) (.inr b)‖ ^ 2 = 2 - 2 * (g.2 1).re * (g.1 0).re := by
  have h1 := (mem_unitary_iff g).1 hg
  have hq := quaternion_norm_sq_eq_coords (g.1 0); rw [h1.1 0] at hq
  have hc := complex_sq_norm_eq_re_sq_add_im_sq (g.2 1); rw [h1.2 1] at hc
  simp only [Fin.sum_univ_two, PiLp.sub_apply, groupAction_basePointSpinor_inr, basePointSpinor_inr_zero, basePointSpinor_inr_one, sub_zero]
  rw [quaternion_norm_sq_eq_coords, quaternion_norm_sq_eq_coords]
  simp [complexMulMatrix]
  linear_combination (-(g.2 1).re ^ 2 - (g.2 1).im ^ 2) * hq - hc

theorem sum_sq_norm_bifundamentalActBasePoint {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ∑ i, ‖bifundamentalActBasePoint g i‖ ^ 2 = 2 := by
  have h1 := (mem_unitary_iff g).1 hg
  have hc := complex_sq_norm_eq_re_sq_add_im_sq (g.2 1); rw [h1.2 1] at hc
  have h3 : ‖bifundamentalDoubletFirstRep.groupAction g basePointSpinor‖ ^ 2 = 3 := by
    rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.norm_groupAction hg]; exact (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).1
  rw [sq_norm_eq_sum_inl_add_sum_inr] at h3
  simp only [groupAction_basePointSpinor_inl, groupAction_basePointSpinor_inr, norm_mul, norm_smul, norm_star, h1.1 0, mul_one, Fin.sum_univ_two] at h3
  simp [complexMulMatrix, Real.norm_eq_abs, sq_abs] at h3
  linarith

theorem sum_sq_norm_basePointSpinor_inl : ∑ i : BifundamentalIndex, ‖basePointSpinor (.inl i)‖ ^ 2 = 2 := by
  simp [basePointSpinor_inl, basePointBifundamentalCoeff, norm_smul, norm_imaginaryUnits, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

theorem sum_inner_bifundamentalActBasePoint_basePointSpinor (g : GaugeAmbientAlgebra 2 2) : ∑ i, ⟪bifundamentalActBasePoint g i, basePointSpinor (.inl i)⟫ =
    (g.2 0).re * (conjImMatrix (g.1 1) 0 0 + (conjImMatrix (g.1 1) 1 1 + conjImMatrix (g.1 1) 2 2) / 2) := by
  have hs : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  simp [bifundamentalActBasePoint, basePointSpinor_inl, inner_smul_right, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, basePointBifundamentalCoeff, complexMulMatrix, quaternion_inner_eq_coords, imaginaryUnits]
  linear_combination (g.2 0).re * (conjImMatrix (g.1 1) 1 1 + conjImMatrix (g.1 1) 2 2) * hs

theorem conjImMatrix_weighted_diag_sum (p : ℍ) : conjImMatrix p 0 0 + (conjImMatrix p 1 1 + conjImMatrix p 2 2) / 2 = 2 * p.re ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
  simp [conjImMatrix, imCoords, imaginaryUnits]; ring

theorem sum_sq_norm_bifundamentalActBasePoint_mul_sign_sub {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {e : ℝ} (he : IsSign e) :
    ∑ i, ‖bifundamentalActBasePoint g i * (e : ℍ) - basePointSpinor (.inl i)‖ ^ 2 =
      4 - 2 * e * (g.2 0).re * (2 * (g.1 1).re ^ 2 - (g.1 1).imJ ^ 2 - (g.1 1).imK ^ 2) := by
  have hab : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  simp only [Quaternion.mul_coe_eq_smul, norm_sub_sq_real, norm_smul, real_inner_smul_left,
    Real.norm_eq_abs, hab, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_sq_norm_bifundamentalActBasePoint hg, sum_sq_norm_basePointSpinor_inl, ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_bifundamentalActBasePoint_basePointSpinor, conjImMatrix_weighted_diag_sum]; ring

theorem le_four_mul_of_sq_le_sixteen_mul_sq {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (h : x ^ 2 ≤ 16 * D ^ 2) : x ≤ 4 * D := by
  nlinarith [sq_nonneg (x - 4 * D), sq_nonneg (x + 4 * D)]

theorem two_sub_sign_mul_le_two_mul_two_sub_mul {a b e : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (he : e = if 0 ≤ a then 1 else -1) :
    2 - 2 * e * a ≤ 2 * (2 - 2 * b * a) ∧ 2 - 2 * e * b ≤ 2 * (2 - 2 * b * a) := by
  split_ifs at he with h <;> subst he
  · constructor <;> nlinarith [mul_nonneg h (by linarith : (0:ℝ) ≤ 1 - b), mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 + b)]
  · push_neg at h
    constructor <;> nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -a) (by linarith : (0:ℝ) ≤ 1 + b), mul_nonneg (by linarith : (0:ℝ) ≤ 1 + a) (by linarith : (0:ℝ) ≤ 1 - b)]

theorem two_sub_two_mul_le_two_mul_four_sub_two_mul {α P : ℝ} (hα : -1 ≤ α ∧ α ≤ 1) (hP : -1 ≤ P ∧ P ≤ 2) : 2 - 2 * α ≤ 2 * (4 - 2 * α * P) := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - α) (by linarith : (0:ℝ) ≤ 4 * P + 4),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 + α) (by linarith : (0:ℝ) ≤ 8 - 4 * P)]

theorem two_sub_sign_mul_le_four_sub_of_sum_sq_eq_one {α w x y z e : ℝ} (hα : -1 ≤ α ∧ α ≤ 1) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (he : e = if 0 ≤ w then 1 else -1) :
    2 - 2 * e * w ≤ 4 - 2 * α * (2 * w ^ 2 - y ^ 2 - z ^ 2) := by
  have hw : e * w = |w| := by split_ifs at he with h <;> subst he <;> simp [abs_of_nonneg, abs_of_neg, *] <;> push_neg at h <;> simp [abs_of_neg h]
  have h1 : w ^ 2 ≤ |w| := by
    have : |w| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    nlinarith [abs_nonneg w, sq_abs w]
  rcases le_total 0 (2 * w ^ 2 - y ^ 2 - z ^ 2) with hP | hP
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - α) hP, sq_nonneg x, sq_nonneg y, sq_nonneg z]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + α) (by linarith : (0:ℝ) ≤ -(2 * w ^ 2 - y ^ 2 - z ^ 2)), sq_nonneg x, sq_nonneg w]

theorem sq_eq_one_of_isSign {e : ℝ} (he : IsSign e) : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num

theorem quaternion_sq_norm_sub_sign {p : ℍ} {e : ℝ} (he : IsSign e) (hp : ‖p‖ = 1) : ‖p - (e : ℍ)‖ ^ 2 = 2 - 2 * e * p.re := by
  have h := quaternion_norm_sq_eq_coords p; rw [hp] at h
  rw [quaternion_norm_sq_eq_coords]; simp
  linear_combination sq_eq_one_of_isSign he - h

theorem complex_sq_norm_sub_sign {z : ℂ} {e : ℝ} (he : IsSign e) (hz : ‖z‖ = 1) : ‖z - (e : ℂ)‖ ^ 2 = 2 - 2 * e * z.re := by
  have h := complex_sq_norm_eq_re_sq_add_im_sq z; rw [hz] at h
  rw [complex_sq_norm_eq_re_sq_add_im_sq]; simp
  linear_combination sq_eq_one_of_isSign he - h

theorem neg_one_le_and_le_one_of_sq_le_one {x : ℝ} (h : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩

theorem exists_mem_unitary_norm_sub_le_of_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ∃ γ ∈ unitary (GaugeAmbientAlgebra 2 2),
    bifundamentalDoubletFirstRep.groupAction γ = 1 ∧ ‖g - γ‖ ≤ 4 * ‖bifundamentalDoubletFirstRep.groupAction g basePointSpinor - basePointSpinor‖ := by
  have h1 := (mem_unitary_iff g).1 hg
  set v := bifundamentalDoubletFirstRep.groupAction g basePointSpinor - basePointSpinor with hv
  set e1 : ℝ := if 0 ≤ (g.1 0).re then 1 else -1 with he1
  set e2 : ℝ := if 0 ≤ (g.1 1).re then 1 else -1 with he2
  have s1 : IsSign e1 := by rw [he1]; split_ifs <;> simp [IsSign]
  have s2 : IsSign e2 := by rw [he2]; split_ifs <;> simp [IsSign]
  have hD := sq_norm_eq_sum_inl_add_sum_inr v
  have hX := sum_sq_norm_groupAction_sub_basePointSpinor_inr hg
  rw [← hv] at hX
  have hRp : ∀ i, v (.inl i) = bifundamentalActBasePoint g i * star (g.1 0) - basePointSpinor (.inl i) := fun i => by
    simp [hv, groupAction_basePointSpinor_inl]
  have hE := sum_sq_norm_bifundamentalActBasePoint_mul_sign_sub hg s1
  have hEle : ∑ i, ‖bifundamentalActBasePoint g i * (e1 : ℍ) - basePointSpinor (.inl i)‖ ^ 2 ≤
      2 * ∑ i, ‖v (.inl i)‖ ^ 2 + 4 * ‖g.1 0 - (e1 : ℍ)‖ ^ 2 := by
    have key : ∀ i, ‖bifundamentalActBasePoint g i * (e1 : ℍ) - basePointSpinor (.inl i)‖ ^ 2 ≤
        2 * ‖v (.inl i)‖ ^ 2 + 2 * (‖bifundamentalActBasePoint g i‖ ^ 2 * ‖g.1 0 - (e1 : ℍ)‖ ^ 2) := by
      intro i
      have eq : bifundamentalActBasePoint g i * (e1 : ℍ) - basePointSpinor (.inl i) = v (.inl i) + bifundamentalActBasePoint g i * star ((e1 : ℍ) - g.1 0) := by
        rw [hRp, star_sub, Quaternion.star_coe]; noncomm_ring
      have hn : ‖bifundamentalActBasePoint g i * star ((e1 : ℍ) - g.1 0)‖ = ‖bifundamentalActBasePoint g i‖ * ‖g.1 0 - (e1 : ℍ)‖ := by
        rw [norm_mul, norm_star, norm_sub_rev]
      rw [eq]
      have := norm_add_le (v (.inl i)) (bifundamentalActBasePoint g i * star ((e1 : ℍ) - g.1 0))
      rw [hn] at this
      nlinarith [norm_nonneg (v (.inl i) + bifundamentalActBasePoint g i * star ((e1 : ℍ) - g.1 0)),
        sq_nonneg (‖v (.inl i)‖ - ‖bifundamentalActBasePoint g i‖ * ‖g.1 0 - (e1 : ℍ)‖)]
    calc _ ≤ ∑ i, (2 * ‖v (.inl i)‖ ^ 2 + 2 * (‖bifundamentalActBasePoint g i‖ ^ 2 * ‖g.1 0 - (e1 : ℍ)‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => key i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sum_sq_norm_bifundamentalActBasePoint hg]; ring
  have bq0 := quaternion_sq_norm_sub_sign s1 (h1.1 0)
  have bq1 := quaternion_sq_norm_sub_sign s2 (h1.1 1)
  have bc0 := complex_sq_norm_sub_sign s1 (h1.2 0)
  have bc1 := complex_sq_norm_sub_sign s1 (h1.2 1)
  have n0 := quaternion_norm_sq_eq_coords (g.1 0); rw [h1.1 0] at n0
  have n1 := quaternion_norm_sq_eq_coords (g.1 1); rw [h1.1 1] at n1
  have m0 := complex_sq_norm_eq_re_sq_add_im_sq (g.2 0); rw [h1.2 0] at m0
  have m1 := complex_sq_norm_eq_re_sq_add_im_sq (g.2 1); rw [h1.2 1] at m1
  have ra := neg_one_le_and_le_one_of_sq_le_one (x := (g.1 0).re) (by nlinarith [sq_nonneg (g.1 0).imI, sq_nonneg (g.1 0).imJ, sq_nonneg (g.1 0).imK])
  have rb := neg_one_le_and_le_one_of_sq_le_one (x := (g.2 1).re) (by nlinarith [sq_nonneg (g.2 1).im])
  have rα := neg_one_le_and_le_one_of_sq_le_one (x := e1 * (g.2 0).re) (by rw [mul_pow, sq_eq_one_of_isSign s1]; nlinarith [sq_nonneg (g.2 0).im])
  have rP : -1 ≤ 2 * (g.1 1).re ^ 2 - (g.1 1).imJ ^ 2 - (g.1 1).imK ^ 2 ∧
      2 * (g.1 1).re ^ 2 - (g.1 1).imJ ^ 2 - (g.1 1).imK ^ 2 ≤ 2 := by
    constructor <;> linarith [sq_nonneg (g.1 1).re, sq_nonneg (g.1 1).imI, sq_nonneg (g.1 1).imJ, sq_nonneg (g.1 1).imK]
  have hL1 := two_sub_sign_mul_le_two_mul_two_sub_mul ra rb he1
  have hL2 := two_sub_two_mul_le_two_mul_four_sub_two_mul rα rP
  have hL3 := two_sub_sign_mul_le_four_sub_of_sum_sq_eq_one (w := (g.1 1).re) (x := (g.1 1).imI) (y := (g.1 1).imJ) (z := (g.1 1).imK) rα (by linarith) he2
  have hD0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hR0 : 0 ≤ ∑ i, ‖v (.inl i)‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hγu : centralElement ![e1, e2] ![(e1 : ℂ), (e1 : ℂ)] ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [centralElement] <;> [rcases s1 with h | h; rcases s2 with h | h] <;> simp [h]
    · fin_cases b <;> simp [centralElement] <;> rcases s1 with h | h <;> simp [h]
  refine ⟨_, hγu, (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel _ hγu).2 ⟨e1, e2, s1, s2, rfl⟩, ?_⟩
  have k0 : ‖g.1 0 - (e1 : ℍ)‖ ≤ 4 * ‖v‖ := le_four_mul_of_sq_le_sixteen_mul_sq (norm_nonneg _) hD0 (by linarith)
  have k1 : ‖g.1 1 - (e2 : ℍ)‖ ≤ 4 * ‖v‖ := le_four_mul_of_sq_le_sixteen_mul_sq (norm_nonneg _) hD0 (by linarith)
  have k2 : ‖g.2 0 - (e1 : ℂ)‖ ≤ 4 * ‖v‖ := le_four_mul_of_sq_le_sixteen_mul_sq (norm_nonneg _) hD0 (by linarith)
  have k3 : ‖g.2 1 - (e1 : ℂ)‖ ≤ 4 * ‖v‖ := le_four_mul_of_sq_le_sixteen_mul_sq (norm_nonneg _) hD0 (by linarith)
  have h4 : 0 ≤ 4 * ‖v‖ := by positivity
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg h4, pi_norm_le_iff_of_nonneg h4]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simpa [centralElement]
  · fin_cases b <;> simpa [centralElement]

end BasePointOrbitDistance

theorem basePointOrbitFree_holds : BasePointOrbitFree :=
  ⟨4, fun _ hg => BasePointOrbitDistance.exists_mem_unitary_norm_sub_le_of_groupAction hg⟩

instance instFactBasePointOrbitFree : Fact BasePointOrbitFree := ⟨basePointOrbitFree_holds⟩

end MonopoleEquations
