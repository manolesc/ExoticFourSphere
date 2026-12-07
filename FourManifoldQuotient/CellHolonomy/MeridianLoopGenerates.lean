import FourManifoldQuotient.CellHolonomy.DeckTranslationHolonomy

open scoped Manifold ContDiff
open Set Metric unitInterval

namespace FourManifoldQuotient
namespace MeridianCoverHolonomy

section
variable {Y : Type} [TopologicalSpace Y]

noncomputable def loopNatPow {x : Y} (γ : Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | n + 1 => (loopNatPow γ n).trans γ

noncomputable def loopZPow {x : Y} (γ : Path x x) : ℤ → Path x x
  | (n : ℕ) => loopNatPow γ n
  | Int.negSucc n => (loopNatPow γ (n + 1)).symm

theorem toFun_loopNatPow {G : Type} [Group G] (H : Holonomy Y G) {x : Y} (γ : Path x x) (n : ℕ) :
    H.toFun (loopNatPow γ n) = H.toFun γ ^ n := by
  induction n with
  | zero => simp [loopNatPow, H.toFun_refl]
  | succ n ih => rw [loopNatPow, H.map_trans, ih, pow_succ]

theorem toFun_loopZPow {G : Type} [Group G] (H : Holonomy Y G) {x : Y} (γ : Path x x) (n : ℤ) :
    H.toFun (loopZPow γ n) = H.toFun γ ^ n := by
  cases n with
  | ofNat n => simp [loopZPow, toFun_loopNatPow]
  | negSucc n => rw [loopZPow, H.toFun_symm, toFun_loopNatPow, zpow_negSucc]

end

noncomputable def meridianRadius : ℝ := Real.sqrt (1 / 2)
theorem meridianRadius_pos : 0 < meridianRadius := Real.sqrt_pos.2 (by norm_num)
theorem meridianRadius_lt_one : meridianRadius < 1 := by rw [meridianRadius, Real.sqrt_lt' one_pos]; norm_num
theorem meridianRadius_sq : meridianRadius ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

noncomputable def coverMeridian (A : Matrix (Fin 2) (Fin 2) ℤ) : C(I, ↥angleRadiusDomain) :=
  ⟨fun s => ⟨(0, (A 0 1 : ℝ) * (2 * Real.pi * s), (A 1 1 : ℝ) * (Real.pi * s), meridianRadius),
    mem_angleRadiusDomain.2 ⟨meridianRadius_pos, meridianRadius_lt_one⟩⟩, by fun_prop⟩

theorem coverMeridian_one (A : Matrix (Fin 2) (Fin 2) ℤ) : coverMeridian A 1 =
    translateAngles (translateAngles (coverMeridian A 0) 0 ((A 0 1 : ℝ) * (2 * Real.pi)) 0) 0 0 ((A 1 1 : ℝ) * Real.pi) := by
  apply Subtype.ext; simp [coverMeridian, translateAngles]

theorem phase_ofReal_mul_of_pos (ρ : ℝ) (hρ : 0 < ρ) (w : Circle) : phase ((ρ : ℂ) * w) = w := by
  unfold phase; rw [Complex.arg_real_mul _ hρ, Circle.exp_arg]

theorem half_mul_exp_eq_ofReal_mul_circleExp (s : ℝ) : (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s) =
    ((1 / 2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) := by
  rw [Circle.coe_exp]; push_cast; ring_nf

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X}
  {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  (Fl : QuotientFilling c A Sg)

theorem coverMap_coverMeridian_zero_eq_one : coverMap Fl (coverMeridian A 0) = coverMap Fl (coverMeridian A 1) := by
  have h2 := isDeckTranslation_intCast_mul Fl (isDeckTranslation_secondAngle_two_pi Fl) (A 0 1)
  have h3 := isDeckTranslation_intCast_mul Fl (isDeckTranslation_diskAngle_pi Fl) (A 1 1)
  simp only [mul_zero] at h2 h3
  rw [coverMeridian_one, h3, h2]

noncomputable def meridianLoop : Path (coverMap Fl (coverMeridian A 0)) (coverMap Fl (coverMeridian A 0)) :=
  (coverMapPath Fl (coverMeridian A)).cast rfl (coverMap_coverMeridian_zero_eq_one Fl)

theorem meridianLoop_apply (s : I) : (meridianLoop Fl s).1 =
    Fl.solidTorusMap ((1, 1), (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) := by
  rw [half_mul_exp_eq_ofReal_mul_circleExp (s : ℝ)]
  have hn : ‖((1 / 2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num
  have hne : ((1 / 2 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
  rw [Fl.solidTorusMap_eq_quotientMap_tube (1, 1) _ (torusDiskParam (coverMeridian A s).1).1 (torusDiskParam (coverMeridian A s).1).2 hne (by rw [hn]; norm_num) ?_]
  · rfl
  · have hw : (Circle.exp (2 * Real.pi * s)) ^ (A 1 1) =
        Circle.exp ((A 1 1 : ℝ) * (Real.pi * s)) * Circle.exp ((A 1 1 : ℝ) * (Real.pi * s)) := by
      rw [← Circle.exp_add, ← Circle.exp_intCast_mul]; congr 1; ring
    simp only [fillingGluingMap, phase_ofReal_mul_of_pos _ (by norm_num : (0 : ℝ) < 1 / 2), hn, one_zpow, one_mul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [torusDiskParam, coverMeridian]
    · simp [torusDiskParam, coverMeridian]
    · simp only [torusDiskParam, coverMeridian, ContinuousMap.coe_mk]
      rw [hw, Circle.coe_mul, mul_pow, ← Complex.ofReal_pow, meridianRadius_sq]
      push_cast; ring

end

theorem mem_zpowers_meridianLoop_of_surjective [Fact FillingHolonomyHasJumps] [Fact CyclicOfJumpsGenerate] [Fact MeridianExponents] {X : Type} [TopologicalSpace X]
    [ChartedSpace RealFourSpace X] [ClosedFourManifold X] {c : TubularInvolution X} (S : FundamentalPiece c) {A : Matrix (Fin 2) (Fin 2) ℤ}
    {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg)
    (hexpo : S.meridianExponent A = 1 ∨ S.meridianExponent A = -1) {G : Type} [Group G] (H : Holonomy (ZeroSectionTorusCompl Fl) G) (x : ZeroSectionTorusCompl Fl)
    (hsurj : ∀ g, ∃ γ : Path x x, H.toFun γ = g) : ∀ g, g ∈ Subgroup.zpowers (H.toFun (meridianLoop Fl)) := by
  obtain ⟨hpc, hJ⟩ := (Fact.out : FillingHolonomyHasJumps) X c S A Sg Fl
  obtain ⟨D, hK, hFlat, hL⟩ := hJ G H
  have hgenL : ∀ L : Subgroup G, D.tuple.vertexSubgroup ≤ L → (∀ p ∈ offFixedLocus c S.cornerFreePart S.map, ∀ p' ∈ offFixedLocus c S.cornerFreePart S.map,
      SameQuotientImage c S.map p p' → D.jump p p' ∈ L) → L = ⊤ := by
    intro L hA hj
    obtain ⟨t, r, φ₀, β, p, p', d, hr0, hr1, hZ, hAp, hm⟩ := S.exists_meridian_path
    have hp : p ∈ offFixedLocus c S.piece S.map := hAp.2.1 ▸ hAp.1 0
    let a : ZeroSectionTorusCompl Fl := ⟨Fl.quotientMap (S.map p), quotientMap_mem_compl_zeroSectionTorus Fl hp.2⟩
    have := hpc
    rw [eq_top_iff]
    intro y _
    let e : Path a x := PathConnectedSpace.somePath a x
    obtain ⟨γ, hγ⟩ := hsurj ((H.toFun e)⁻¹ * ((D.gaugeFn p)⁻¹ * y * D.gaugeFn p) * H.toFun e)
    have h1 := hL L hA hj p hp a (e.trans (γ.trans e.symm)) rfl
    rw [H.map_trans, H.map_trans, H.toFun_symm, hγ] at h1
    have e1 : D.gaugeFn p * (H.toFun e * ((H.toFun e)⁻¹ * ((D.gaugeFn p)⁻¹ * y * D.gaugeFn p) * H.toFun e * (H.toFun e)⁻¹)) *
        (D.gaugeFn p)⁻¹ = y := by group
    rwa [e1] at h1
  obtain ⟨j, hj1, hj2, hva, hvb, hv2, hv3⟩ := (Fact.out : CyclicOfJumpsGenerate) X c S G D hFlat hgenL
  obtain ⟨ζ, hζ, hζm, hζd⟩ := (Fact.out : MeridianExponents) X c S G D j hFlat hj1 hj2 hva hvb hv2 hv3
  have hcomm : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hζ x)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hζ y)
    exact zpow_mul_comm ζ m n
  have hZ := segmentHolonomy_diskAngle_zpow_meridianSign Fl H S D hK hcomm ζ hζm (coverMeridian A 0)
  have hD := segmentHolonomy_secondAngle_zpow_circleLoopSign Fl H S D hK hcomm ζ hζd (coverMeridian A 0)
  have eZ : segmentHolonomy Fl H (coverMeridian A 0) (translateAngles (coverMeridian A 0) 0 0 Real.pi) = ζ ^ (-S.meridianSign) := by
    rcases S.meridianSign_eq_one_or_neg_one with h | h
    · rw [h, zpow_one] at hZ; rw [h, zpow_neg_one]; exact hZ
    · rw [h, zpow_neg_one] at hZ; rw [h, neg_neg, zpow_one]; exact inv_injective hZ
  have eD : segmentHolonomy Fl H (coverMeridian A 0) (translateAngles (coverMeridian A 0) 0 (2 * Real.pi) 0) = ζ ^ (S.circleLoopSign * S.baseMeridianExponent) := by
    rcases S.circleLoopSign_eq_one_or_neg_one with h | h
    · rw [h, zpow_one] at hD; rw [h, one_mul]; exact hD
    · rw [h, zpow_neg_one] at hD; rw [h, neg_one_mul, zpow_neg, ← hD, inv_inv]
  have hmu : H.toFun (meridianLoop Fl) = ζ ^ S.meridianExponent A := by
    show H.toFun ((coverMapPath Fl (coverMeridian A)).cast rfl (coverMap_coverMeridian_zero_eq_one Fl)) = _
    rw [H.toFun_cast, toFun_coverMapPath, coverMeridian_one,
      ← segmentHolonomy_mul Fl H _ (translateAngles (coverMeridian A 0) 0 ((A 0 1 : ℝ) * (2 * Real.pi)) 0),
      segmentHolonomy_secondAngle_zpow Fl H hcomm (A 0 1) (coverMeridian A 0) (coverMeridian A 0), segmentHolonomy_diskAngle_zpow Fl H hcomm (A 1 1) _ (coverMeridian A 0), eZ, eD,
      ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; unfold FundamentalPiece.meridianExponent; ring
  have he2 : S.meridianExponent A * S.meridianExponent A = 1 := by rcases hexpo with h | h <;> rw [h] <;> norm_num
  intro g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hζ g)
  rw [hmu]
  refine Subgroup.mem_zpowers_iff.2 ⟨S.meridianExponent A * k, ?_⟩
  rw [← zpow_mul, ← mul_assoc, he2, one_mul, hk]

end MeridianCoverHolonomy

open MeridianCoverHolonomy in
theorem fillingMeridianGenerates [Fact FillingHolonomyHasJumps] [Fact CyclicOfJumpsGenerate] [Fact MeridianExponents] [Fact ExistsUniversalHolonomy] : FillingMeridianGenerates := by
  intro X _ _ _ c S A Sg _ _ _ Fl _ hexpo
  refine ⟨isTorusTubeEmbedding_of_injOn Fl.solidTorusMap Fl.solidTorusMap_injOn (isLocalHomeomorphOn_of_isLocalDiffeomorphAt Fl.solidTorusMap Fl.solidTorusMap_isLocalDiffeomorphAt), ?_⟩
  obtain ⟨hpc, -⟩ := (Fact.out : FillingHolonomyHasJumps) X c S A Sg Fl
  refine ⟨hpc, (1, 1), _, meridianLoop Fl, meridianLoop_apply Fl, ?_⟩
  have := hpc
  obtain ⟨Hu, hsurj, hinj⟩ := (Fact.out : ExistsUniversalHolonomy) (ZeroSectionTorusCompl Fl) (coverMap Fl (coverMeridian A 0))
  have hgen := mem_zpowers_meridianLoop_of_surjective S Fl hexpo Hu _ hsurj
  intro G _ H γ
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hgen (Hu.toFun γ))
  have hγ : γ.Homotopic (loopZPow (meridianLoop Fl) n) := hinj _ _ (by rw [toFun_loopZPow, hn])
  rw [H.eq_of_homotopic hγ, toFun_loopZPow]
  exact Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩

instance instFactFillingMeridianGenerates
    [Fact FillingHolonomyHasJumps] [Fact CyclicOfJumpsGenerate] [Fact MeridianExponents] [Fact ExistsUniversalHolonomy] : Fact FillingMeridianGenerates := ⟨fillingMeridianGenerates⟩

end FourManifoldQuotient
