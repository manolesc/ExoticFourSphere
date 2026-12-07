import MonopoleEquations.ControlledCharts.FaceShiftedPotential
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem isSmoothNear_const (c : ℝ) (y : RealFourSpace) : IsSmoothNear (fun _ : RealFourSpace => c) y :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

theorem complexSecondDeriv_const (c : ℝ) (y : RealFourSpace) : complexSecondDeriv (fun _ : RealFourSpace => c) y = 0 := by
  have := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_add_linear c 0 y; simpa using this

theorem complexSecondDeriv_logNormFst {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) : complexSecondDeriv logNormFst y = 0 :=
  (((Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt (h := fun z : ComplexTwoSpace => z.1) (x := y) analyticAt_fst).2.2.2.1 ha).2

theorem complexSecondDeriv_shiftedFacePotential {m s3 : ℝ} {g : RealFourSpace → ℝ} {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) (hg : IsSmoothNear g y) :
    complexSecondDeriv (shiftedFacePotential m s3 g) y = complexSecondDeriv g y := by
  have hL := (Fact.out : ComplexSecondDerivCalculus)
  have s1 : IsSmoothNear (fun x => -m * logNormFst x) y := by
    filter_upwards [isSmoothNear_logNormFst ha] with x hx using contDiffAt_const.mul hx
  have s2 : IsSmoothNear (fun x => -m * logNormFst x + g x) y := by
    filter_upwards [s1, hg] with x h1 h2 using h1.add h2
  have e : shiftedFacePotential m s3 g = fun x => (fun x => -m * logNormFst x + g x) x - (fun _ => s3) x := rfl
  rw [e, (hL.complexSecondDeriv_add_sub s2 (isSmoothNear_const s3 y)).2, complexSecondDeriv_const, sub_zero, (hL.complexSecondDeriv_add_sub s1 hg).1, hL.complexSecondDeriv_const_mul (-m) (isSmoothNear_logNormFst ha),
    complexSecondDeriv_logNormFst ha, smul_zero, zero_add]

theorem inner_complexSecondDeriv_smoothStep_comp_mul {ρ g : RealFourSpace → ℝ} {y : RealFourSpace} {m s3 : ℝ} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) (hρ : IsSmoothNear ρ y)
    (hg : IsSmoothNear g y) (v : RealFourSpace) :
    ⟪complexSecondDeriv (fun x => smoothStep (shiftedFacePotential m s3 g x) * ρ x) y v, v⟫ = smoothStep (shiftedFacePotential m s3 g y) * ⟪complexSecondDeriv ρ y v, v⟫ +
      ρ y * (deriv smoothStep (shiftedFacePotential m s3 g y) * ⟪complexSecondDeriv g y v, v⟫ + deriv (deriv smoothStep) (shiftedFacePotential m s3 g y) *
        ((fderiv ℝ (shiftedFacePotential m s3 g) y v ^ 2 + fderiv ℝ (shiftedFacePotential m s3 g) y (complexStructure v) ^ 2) / 2)) +
      deriv smoothStep (shiftedFacePotential m s3 g y) * (fderiv ℝ (shiftedFacePotential m s3 g) y v * fderiv ℝ ρ y v +
        fderiv ℝ (shiftedFacePotential m s3 g) y (complexStructure v) * fderiv ℝ ρ y (complexStructure v)) := by
  have hL := (Fact.out : ComplexSecondDerivCalculus)
  have hcd : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)
  have hℓ : IsSmoothNear (shiftedFacePotential m s3 g) y := isSmoothNear_shiftedFacePotential ha hg
  have hst : ∀ z, IsSmoothNear smoothStep z := fun z => Filter.Eventually.of_forall fun _ => hcd.contDiffAt
  have hS : IsSmoothNear (smoothStep ∘ shiftedFacePotential m s3 g) y := by
    filter_upwards [hℓ] with x hx using hcd.contDiffAt.comp x hx
  have e1 := hL.complexSecondDeriv_mul hS hρ
  have e2 := hL.complexSecondDeriv_comp hℓ (hst (shiftedFacePotential m s3 g y))
  have e3 : fderiv ℝ (smoothStep ∘ shiftedFacePotential m s3 g) y = deriv smoothStep (shiftedFacePotential m s3 g y) • fderiv ℝ (shiftedFacePotential m s3 g) y := by
    have h1 : HasDerivAt smoothStep (deriv smoothStep (shiftedFacePotential m s3 g y)) (shiftedFacePotential m s3 g y) :=
      (hcd.differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (shiftedFacePotential m s3 g) (fderiv ℝ (shiftedFacePotential m s3 g) y) y :=
      (hℓ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp_hasFDerivAt y h2).fderiv
  have e4 := complexSecondDeriv_shiftedFacePotential (m := m) (s3 := s3) ha hg
  show ⟪complexSecondDeriv (fun x => (smoothStep ∘ shiftedFacePotential m s3 g) x * ρ x) y v, v⟫ = _
  rw [e1, e2, e3, e4]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    real_inner_smul_left, hL.inner_complexSymmProduct_apply, smul_eq_mul, Function.comp_apply]
  ring
end

section
variable [Fact OrthogonalComplexStructureFacts]

theorem abs_apply_le_of_projSecondComplexCoord_bound (Lf : RealFourSpace →L[ℝ] ℝ) {C s : ℝ} (hC : ‖Lf‖ ≤ C) (hP : ∀ w, |Lf (projSecondComplexCoord w)| ≤ C * s * ‖w‖)
    (v : RealFourSpace) : |Lf v| ≤ C * (‖(realFourSpaceToComplexPair v).1‖ + s * ‖v‖) := by
  have e : Lf v = Lf (projFirstComplexCoord v) + Lf (projSecondComplexCoord v) := by rw [← map_add, projFirstComplexCoord_add_projSecondComplexCoord]
  have h1 : |Lf (projFirstComplexCoord v)| ≤ C * ‖(realFourSpaceToComplexPair v).1‖ := by
    rw [← Real.norm_eq_abs, ← norm_projFirstComplexCoord]
    exact le_trans (Lf.le_opNorm _) (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [e]; refine le_trans (abs_add_le _ _) ?_
  have := hP v
  linear_combination h1 + this

theorem abs_apply_apply_le_of_projSecondComplexCoord_bound (T : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ) {C s : ℝ} (hC : ‖T‖ ≤ C)
    (hP : ∀ v w, |T (projSecondComplexCoord v) (projSecondComplexCoord w)| ≤ C * s * ‖v‖ * ‖w‖) (v : RealFourSpace) :
    |T v v| ≤ C * (2 * ‖(realFourSpaceToComplexPair v).1‖ * ‖v‖ + s * ‖v‖ ^ 2) := by
  have e : T v v = T (projFirstComplexCoord v) v + T (projSecondComplexCoord v) (projFirstComplexCoord v) + T (projSecondComplexCoord v) (projSecondComplexCoord v) := by
    have h1 : T v = T (projFirstComplexCoord v) + T (projSecondComplexCoord v) := by rw [← map_add, projFirstComplexCoord_add_projSecondComplexCoord]
    have h2 : T (projSecondComplexCoord v) v = T (projSecondComplexCoord v) (projFirstComplexCoord v) + T (projSecondComplexCoord v) (projSecondComplexCoord v) := by rw [← map_add, projFirstComplexCoord_add_projSecondComplexCoord]
    rw [h1, ContinuousLinearMap.add_apply, h2]; ring
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) hC
  have b : ∀ a b : RealFourSpace, |T a b| ≤ C * ‖a‖ * ‖b‖ := by
    intro a b; rw [← Real.norm_eq_abs]
    refine le_trans (T.le_opNorm₂ a b) ?_
    gcongr
  have h1 := b (projFirstComplexCoord v) v; have h2 := b (projSecondComplexCoord v) (projFirstComplexCoord v); have h3 := hP v v
  rw [norm_projFirstComplexCoord] at h1 h2
  have h4 : C * ‖projSecondComplexCoord v‖ * ‖(realFourSpaceToComplexPair v).1‖ ≤ C * ‖v‖ * ‖(realFourSpaceToComplexPair v).1‖ := by
    gcongr; exact norm_projSecondComplexCoord_le v
  rw [e]
  have a1 := abs_add_le (T (projFirstComplexCoord v) v + T (projSecondComplexCoord v) (projFirstComplexCoord v)) (T (projSecondComplexCoord v) (projSecondComplexCoord v))
  have a2 := abs_add_le (T (projFirstComplexCoord v) v) (T (projSecondComplexCoord v) (projFirstComplexCoord v))
  linear_combination a1 + a2 + h1 + h2 + h4 + h3

theorem abs_le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt h

theorem le_two_mul_of_sq_add_sq_eq {m s n N C r bv bJ gv gJ L1 L2 : ℝ} (hm : 1 ≤ m) (hs : 0 < s)
    (hsq : bv ^ 2 + bJ ^ 2 = n ^ 2 / s ^ 2) (e1 : L1 = -m * bv + gv) (e2 : L2 = -m * bJ + gJ)
    (hgv : |gv| ≤ C * N) (hgJ : |gJ| ≤ C * N) (hr2 : r ^ 2 = (L1 ^ 2 + L2 ^ 2) / 2) (hr0 : 0 ≤ r)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hn : 0 ≤ n) : n ≤ 2 * s * (C * N + r) := by
  have m2 : bv ^ 2 + bJ ^ 2 ≤ m ^ 2 * (bv ^ 2 + bJ ^ 2) := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ hm : (1:ℝ) ≤ m ^ 2) (by positivity : 0 ≤ bv ^ 2 + bJ ^ 2)
    linarith
  have q1 : (m * bv) ^ 2 ≤ 2 * gv ^ 2 + 2 * L1 ^ 2 := by
    have : m * bv = gv - L1 := by rw [e1]; ring
    rw [this]; linear_combination sq_nonneg (gv + L1)
  have q2 : (m * bJ) ^ 2 ≤ 2 * gJ ^ 2 + 2 * L2 ^ 2 := by
    have : m * bJ = gJ - L2 := by rw [e2]; ring
    rw [this]; linear_combination sq_nonneg (gJ + L2)
  have gv2 : gv ^ 2 ≤ (C * N) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgv 2
  have gJ2 : gJ ^ 2 ≤ (C * N) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgJ 2
  have key : m ^ 2 * (bv ^ 2 + bJ ^ 2) ≤ 4 * (C * N + r) ^ 2 := by
    have hm2 : m ^ 2 * (bv ^ 2 + bJ ^ 2) = (m * bv) ^ 2 + (m * bJ) ^ 2 := by ring
    have hCNr : 0 ≤ C * N * r := by positivity
    rw [hm2]; linear_combination q1 + q2 + 2 * gv2 + 2 * gJ2 - 4 * hr2 + 8 * hCNr
  have hb : bv ^ 2 + bJ ^ 2 ≤ 4 * (C * N + r) ^ 2 := le_trans m2 key
  have e : n ^ 2 = s ^ 2 * (bv ^ 2 + bJ ^ 2) := by rw [hsq]; field_simp
  have h2 : n ^ 2 ≤ (2 * s * (C * N + r)) ^ 2 := by
    rw [e]; have := mul_le_mul_of_nonneg_left hb (sq_nonneg s); linear_combination this
  have := abs_le_of_sq_le_sq_of_nonneg (by positivity) h2; rwa [abs_of_nonneg hn] at this

variable [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem abs_inner_complexSecondDeriv_le {u : RealFourSpace → ℝ} {y : RealFourSpace} (hu : IsSmoothNear u y) {C : ℝ} (hC : ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C)
    (v : RealFourSpace) : |⟪complexSecondDeriv u y v, v⟫| ≤ C * ‖v‖ ^ 2 := by
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq hu]
  have b : ∀ a : RealFourSpace, |fderiv ℝ (fderiv ℝ u) y a a| ≤ C * ‖a‖ ^ 2 := by
    intro a; rw [← Real.norm_eq_abs]
    refine le_trans ((fderiv ℝ (fderiv ℝ u) y).le_opNorm₂ a a) ?_
    rw [sq, ← mul_assoc]; gcongr
  have h1 := b v; have h2 := b (complexStructure v); rw [norm_complexStructure] at h2
  rw [abs_div, abs_two]
  have := abs_add_le (fderiv ℝ (fderiv ℝ u) y v v) (fderiv ℝ (fderiv ℝ u) y (complexStructure v) (complexStructure v))
  linarith

theorem abs_inner_complexSecondDeriv_le_of_projSecondComplexCoord_bound {ρ : RealFourSpace → ℝ} {y : RealFourSpace} (hρ : IsSmoothNear ρ y) {C s : ℝ}
    (hC : ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ C)
    (hP : ∀ v w, |fderiv ℝ (fderiv ℝ ρ) y (projSecondComplexCoord v) (projSecondComplexCoord w)| ≤ C * s * ‖v‖ * ‖w‖) (v : RealFourSpace) :
    |⟪complexSecondDeriv ρ y v, v⟫| ≤ C * (2 * ‖(realFourSpaceToComplexPair v).1‖ * ‖v‖ + s * ‖v‖ ^ 2) := by
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSecondDeriv_eq hρ]
  have h1 := abs_apply_apply_le_of_projSecondComplexCoord_bound _ hC hP v; have h2 := abs_apply_apply_le_of_projSecondComplexCoord_bound _ hC hP (complexStructure v)
  rw [norm_complexStructure, norm_fst_realFourSpaceToComplexPair_complexStructure] at h2
  rw [abs_div, abs_two]
  have := abs_add_le (fderiv ℝ (fderiv ℝ ρ) y v v) (fderiv ℝ (fderiv ℝ ρ) y (complexStructure v) (complexStructure v))
  linarith

theorem fderiv_shiftedFacePotential {m s3 : ℝ} {g : RealFourSpace → ℝ} {y : RealFourSpace} (ha : (realFourSpaceToComplexPair y).1 ≠ 0) (hg : IsSmoothNear g y) :
    ∃ β : RealFourSpace →L[ℝ] ℝ, fderiv ℝ (shiftedFacePotential m s3 g) y = (-m) • β + fderiv ℝ g y ∧
      ∀ w, β w = ⟪(realFourSpaceToComplexPair y).1, (realFourSpaceToComplexPair w).1⟫ / ‖(realFourSpaceToComplexPair y).1‖ ^ 2 := by
  obtain ⟨β, hβ, hβw⟩ := hasFDerivAt_logNormFst ha
  refine ⟨β, ?_, hβw⟩
  have hg' : HasFDerivAt g (fderiv ℝ g y) y :=
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have := ((hβ.const_mul (-m)).add hg').sub_const s3
  exact this.fderiv

theorem abs_inner_complexSecondDeriv_smoothStep_mul_le {ρ g : RealFourSpace → ℝ} {y : RealFourSpace} {m s3 C K al : ℝ} (hm : 1 ≤ m) (ha : (realFourSpaceToComplexPair y).1 ≠ 0)
    (hs1 : ‖(realFourSpaceToComplexPair y).1‖ ≤ 1) (hρ : IsSmoothNear ρ y) (hg : IsSmoothNear g y) (hK0 : 0 ≤ K)
    (hK : ∀ x, |deriv smoothStep x| ≤ K ∧ |deriv (deriv smoothStep) x| ≤ K) (hC : 0 ≤ C)
    (b0 : |ρ y| ≤ C * ‖(realFourSpaceToComplexPair y).1‖) (b1 : ∀ w, |fderiv ℝ ρ y (projSecondComplexCoord w)| ≤ C * ‖(realFourSpaceToComplexPair y).1‖ * ‖w‖)
    (b1' : ‖fderiv ℝ ρ y‖ ≤ C)
    (b2 : ∀ v w, |fderiv ℝ (fderiv ℝ ρ) y (projSecondComplexCoord v) (projSecondComplexCoord w)| ≤ C * ‖(realFourSpaceToComplexPair y).1‖ * ‖v‖ * ‖w‖)
    (b2' : ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ C) (g1 : ‖fderiv ℝ g y‖ ≤ C)
    (g2 : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C) (hal : 1 ≤ al) (v : RealFourSpace) :
    |⟪complexSecondDeriv (fun x => smoothStep (shiftedFacePotential m s3 g x) * ρ x) y v, v⟫| ≤ 20 * (1 + K) * (1 + C) ^ 2 *
      (‖(realFourSpaceToComplexPair y).1‖ * al ^ 2 * ((fderiv ℝ (shiftedFacePotential m s3 g) y v ^ 2 +
        fderiv ℝ (shiftedFacePotential m s3 g) y (complexStructure v) ^ 2) / 2 / al ^ 2 + ‖v‖ ^ 2)) := by
  rw [inner_complexSecondDeriv_smoothStep_comp_mul ha hρ hg v]
  set L1 := fderiv ℝ (shiftedFacePotential m s3 g) y v
  set L2 := fderiv ℝ (shiftedFacePotential m s3 g) y (complexStructure v)
  set s := ‖(realFourSpaceToComplexPair y).1‖ with hs
  set n := ‖(realFourSpaceToComplexPair v).1‖ with hn
  set r := √((L1 ^ 2 + L2 ^ 2) / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (L1 ^ 2 + L2 ^ 2) / 2 := Real.sq_sqrt (by positivity)
  rw [← hr2]
  have hL1 : |L1| ≤ 2 * r := abs_le_of_sq_le_sq_of_nonneg (by positivity) (by nlinarith [sq_nonneg L2])
  have hL2 : |L2| ≤ 2 * r := abs_le_of_sq_le_sq_of_nonneg (by positivity) (by nlinarith [sq_nonneg L1])
  obtain ⟨β, hdl, hβ⟩ := fderiv_shiftedFacePotential (m := m) (s3 := s3) ha hg
  have hsq := sq_add_sq_complexStructure_eq_div ha β hβ v
  rw [← hn, ← hs] at hsq
  have e1 : L1 = -m * β v + fderiv ℝ g y v := by
    simp only [L1, hdl, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have e2 : L2 = -m * β (complexStructure v) + fderiv ℝ g y (complexStructure v) := by
    simp only [L2, hdl, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have gv : |fderiv ℝ g y v| ≤ C * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact le_trans ((fderiv ℝ g y).le_opNorm _) (by gcongr)
  have gJ : |fderiv ℝ g y (complexStructure v)| ≤ C * ‖v‖ := by
    rw [← Real.norm_eq_abs, ← norm_complexStructure v]; exact le_trans ((fderiv ℝ g y).le_opNorm _) (by gcongr)
  have hs0 : 0 < s := norm_pos_iff.2 ha
  have hn0 : 0 ≤ n := norm_nonneg _
  clear_value r L1 L2 s
  have hnb : n ≤ 2 * s * (C * ‖v‖ + r) :=
    le_two_mul_of_sq_add_sq_eq hm hs0 hsq e1 e2 gv gJ hr2 hr0 hC (norm_nonneg v) hn0
  obtain ⟨hK1, hK2⟩ := hK (shiftedFacePotential m s3 g y)
  refine abs_le_of_smoothStep_mul_bounds hs0.le hs1 (norm_nonneg v) hr0 hal hC hK0 (abs_smoothStep_le_one _) hK1 hK2 b0
    (abs_inner_complexSecondDeriv_le hg g2 v) (abs_inner_complexSecondDeriv_le_of_projSecondComplexCoord_bound hρ b2' b2 v) (abs_apply_le_of_projSecondComplexCoord_bound _ b1' b1 v) ?_ hn0 hnb hL1 hL2
  have := abs_apply_le_of_projSecondComplexCoord_bound _ b1' b1 (complexStructure v); rwa [norm_complexStructure, norm_fst_realFourSpaceToComplexPair_complexStructure] at this
end
end MonopoleEquations.FaceOverlapCorrection
