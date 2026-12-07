import MonopoleEquations.ConnectionsAndCurvature.UnitQuaternionPairLocalSections
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionPairLift

theorem norm_eq_one_of_mul_self_eq_one {ε : ℝ} (h : ε * ε = 1) : ‖ε‖ = 1 := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp

variable [Fact LeftRightMulIsDoubleCover]

theorem exists_mem_localSectionDomain {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (hd : 0 < O.det) : ∃ j, O ∈ localSectionDomain j := by
  obtain ⟨p, q, hp, hq, rfl⟩ := (Fact.out : LeftRightMulIsDoubleCover).2.2.2 O hO hd
  exact exists_leftRightMulCLM_mem_localSectionDomain hp hq

theorem leftRightMulCLM_factorSection_spec {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (hd : 0 < O.det) {j : Fin 4}
    (hj : O ∈ localSectionDomain j) : ‖leftFactorSection j O‖ = 1 ∧ ‖rightFactorSection j O‖ = 1 ∧ leftRightMulCLM (leftFactorSection j O) (rightFactorSection j O) = O := by
  obtain ⟨p, q, hp, hq, rfl⟩ := (Fact.out : LeftRightMulIsDoubleCover).2.2.2 O hO hd
  obtain ⟨ε, hε, h1, h2⟩ := exists_sign_factorSections_leftRightMulCLM hp hq hj
  rw [h1, h2, norm_smul, norm_smul, hp, hq, norm_eq_one_of_mul_self_eq_one hε, leftRightMulCLM_smul_smul ε hε]
  simp

theorem factorSection_eq_inner_smul {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (hd : 0 < O.det) {a b : Fin 4}
    (ha : O ∈ localSectionDomain a) (hb : O ∈ localSectionDomain b) :
    ⟪leftFactorSection a O, leftFactorSection b O⟫ * ⟪leftFactorSection a O, leftFactorSection b O⟫ = 1 ∧ leftFactorSection a O = ⟪leftFactorSection a O, leftFactorSection b O⟫ • leftFactorSection b O ∧
      rightFactorSection a O = ⟪leftFactorSection a O, leftFactorSection b O⟫ • rightFactorSection b O := by
  obtain ⟨p, q, hp, hq, rfl⟩ := (Fact.out : LeftRightMulIsDoubleCover).2.2.2 O hO hd
  obtain ⟨εa, ha1, ha2, ha3⟩ := exists_sign_factorSections_leftRightMulCLM hp hq ha
  obtain ⟨εb, hb1, hb2, hb3⟩ := exists_sign_factorSections_leftRightMulCLM hp hq hb
  have hk : ⟪leftFactorSection a (leftRightMulCLM p q), leftFactorSection b (leftRightMulCLM p q)⟫ = εa * εb := by
    rw [ha2, hb2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  rw [hk, ha2, hb2, ha3, hb3, smul_smul, smul_smul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (εb * εb) * ha1 + hb1
  · congr 1; linear_combination (-εa) * hb1
  · congr 1; linear_combination (-εa) * hb1

theorem exists_smooth_leftRightMul_lift_of_starConvex [Fact UnitaryCocycleIsCoboundary] {Ω : Set RealFourSpace} {z : RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hΩ : IsOpen Ω)
    (hz : StarConvex ℝ z Ω) (hO : ContDiffOn ℝ ∞ O Ω)
    (hOr : ∀ y ∈ Ω, (∀ v, ‖O y v‖ = ‖v‖) ∧ 0 < (O y).det) :
    ∃ p q : RealFourSpace → ℍ, ContDiffOn ℝ ∞ p Ω ∧ ContDiffOn ℝ ∞ q Ω ∧
      ∀ y ∈ Ω, ‖p y‖ = 1 ∧ ‖q y‖ = 1 ∧ leftRightMulCLM (p y) (q y) = O y := by
  classical
  set V : Fin 4 → Set RealFourSpace := fun j => Ω ∩ O ⁻¹' localSectionDomain j with hVdef
  have hVo : ∀ j, IsOpen (V j) := fun j => hO.continuousOn.isOpen_inter_preimage hΩ (isOpen_localSectionDomain j)
  have hVΩ : ∀ j, V j ⊆ Ω := fun j => Set.inter_subset_left
  have hcov : ∀ y ∈ Ω, ∃ a, y ∈ V a := fun y hy => by
    obtain ⟨j, hj⟩ := exists_mem_localSectionDomain (hOr y hy).1 (hOr y hy).2
    exact ⟨j, hy, hj⟩
  set P : Fin 4 → RealFourSpace → ℍ := fun j y => leftFactorSection j (O y) with hPdef
  set Q : Fin 4 → RealFourSpace → ℍ := fun j y => rightFactorSection j (O y) with hQdef
  have hP : ∀ j, ContDiffOn ℝ ∞ (P j) (V j) := fun j =>
    (contDiffOn_leftFactorSection j).comp (hO.mono Set.inter_subset_left) fun y hy => hy.2
  have hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) (V j) := fun j =>
    (contDiffOn_rightFactorSection j).comp (hO.mono Set.inter_subset_left) fun y hy => hy.2
  set k : Fin 4 → Fin 4 → RealFourSpace → ℝ := fun a b y => ⟪P a y, P b y⟫ with hkdef
  have hpair : ∀ a b, ∀ y ∈ V a ∩ V b, k a b y * k a b y = 1 ∧ P a y = k a b y • P b y ∧
      Q a y = k a b y • Q b y := fun a b y hy =>
    factorSection_eq_inner_smul (hOr y hy.1.1).1 (hOr y hy.1.1).2 hy.1.2 hy.2.2
  have hk : ∀ a b, ContDiffOn ℝ ∞ (k a b) (V a ∩ V b) := fun a b =>
    ((hP a).mono Set.inter_subset_left).inner ℝ ((hP b).mono Set.inter_subset_right)
  have hku : ∀ a b, ∀ y ∈ V a ∩ V b, k a b y ∈ unitary ℝ := fun a b y hy =>
    Unitary.mem_iff_eq_one_or_eq_neg_one.2 (mul_self_eq_one_iff.1 (hpair a b y hy).1)
  have hkc : ∀ a b c, ∀ y ∈ V a ∩ V b ∩ V c, k a b y * k b c y = k a c y := fun a b c y hy => by
    have h1 := (hpair a b y ⟨hy.1.1, hy.1.2⟩).2.1
    change k a b y * ⟪P b y, P c y⟫ = ⟪P a y, P c y⟫
    rw [← real_inner_smul_left, ← h1]
  have hC : UnitaryCocycleIsCoboundary := @Fact.out UnitaryCocycleIsCoboundary _
  obtain ⟨h, hh, hhu, hhc⟩ := hC hΩ hz hVo hVΩ hcov hk hku hkc
  have hh1 : ∀ a, ∀ y ∈ V a, h a y * h a y = 1 := fun a y hy =>
    mul_self_eq_one_iff.2 (Unitary.mem_iff_eq_one_or_eq_neg_one.1 (hhu a y hy))
  have hcomp : ∀ a b, ∀ y ∈ V a ∩ V b, h a y • P a y = h b y • P b y ∧
      h a y • Q a y = h b y • Q b y := fun a b y hy => by
    obtain ⟨hk1, hkP, hkQ⟩ := hpair a b y hy
    rw [← hhc a b y hy, hkP, hkQ, smul_smul, smul_smul]
    constructor <;> congr 1 <;> linear_combination h b y * hk1
  let idx : RealFourSpace → Fin 4 := fun y => if hy : ∃ a, y ∈ V a then Classical.choose hy else 0
  have hidx : ∀ y ∈ Ω, y ∈ V (idx y) := fun y hy => by
    simp only [idx, dif_pos (hcov y hy)]
    exact Classical.choose_spec (hcov y hy)
  refine ⟨fun y => h (idx y) y • P (idx y) y, fun y => h (idx y) y • Q (idx y) y, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha⟩ := hcov y hy
    have hn : V a ∈ 𝓝 y := (hVo a).mem_nhds ha
    have hc : ContDiffAt ℝ ∞ (fun y => h a y • P a y) y := ((hh a).smul (hP a)).contDiffAt hn
    refine (hc.congr_of_eventuallyEq (Filter.eventually_of_mem hn fun y' hy' => ?_)).contDiffWithinAt
    exact (hcomp _ _ y' ⟨hidx y' (hVΩ a hy'), hy'⟩).1
  · intro y hy
    obtain ⟨a, ha⟩ := hcov y hy
    have hn : V a ∈ 𝓝 y := (hVo a).mem_nhds ha
    have hc : ContDiffAt ℝ ∞ (fun y => h a y • Q a y) y := ((hh a).smul (hQ a)).contDiffAt hn
    refine (hc.congr_of_eventuallyEq (Filter.eventually_of_mem hn fun y' hy' => ?_)).contDiffWithinAt
    exact (hcomp _ _ y' ⟨hidx y' (hVΩ a hy'), hy'⟩).2
  · intro y hy
    have ha := hidx y hy
    obtain ⟨n1, n2, hact⟩ := leftRightMulCLM_factorSection_spec (hOr y hy).1 (hOr y hy).2 ha.2
    have he := hh1 _ y ha
    refine ⟨?_, ?_, ?_⟩
    · simp only [hPdef]; rw [norm_smul, norm_eq_one_of_mul_self_eq_one he, n1, one_mul]
    · simp only [hQdef]; rw [norm_smul, norm_eq_one_of_mul_self_eq_one he, n2, one_mul]
    · simp only [hPdef, hQdef]; rw [leftRightMulCLM_smul_smul _ he, hact]

end UnitQuaternionPairLift
open UnitQuaternionPairLift

theorem spinCoverLiftProperties_holds [Fact LeftRightMulIsDoubleCover] [Fact UnitaryCocycleIsCoboundary] : SpinCoverLiftProperties where
  exists_local_sections := ⟨localSectionDomain, leftFactorSection, rightFactorSection, fun j => ⟨isOpen_localSectionDomain j, contDiffOn_leftFactorSection j, contDiffOn_rightFactorSection j⟩,
    fun _ hO hd => ⟨exists_mem_localSectionDomain hO hd, fun _ hj => leftRightMulCLM_factorSection_spec hO hd hj⟩⟩
  exists_lift_of_starConvex := fun hΩ hz hO hOr => exists_smooth_leftRightMul_lift_of_starConvex hΩ hz hO hOr

instance instFactExistsSpinLift [Fact LeftRightMulIsDoubleCover] [Fact UnitaryCocycleIsCoboundary] : Fact SpinCoverLiftProperties :=
  ⟨spinCoverLiftProperties_holds⟩

end MonopoleEquations
