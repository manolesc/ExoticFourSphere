import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusCutoffPotential

variable {r s : ℕ}

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun y => star (g y)) U :=
  ⟨(starCLM r s).contDiff.comp_contDiffOn hg.contDiffOn, fun y hy => Unitary.star_mem (hg.mem_unitary y hy)⟩

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem annulus_subset_annulus {p : RealFourSpace} {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    annulus p a' b' ⊆ annulus p a b := fun _ hx =>
  ⟨ball_subset_ball hb hx.1, fun h => hx.2 (closedBall_subset_closedBall ha h)⟩

theorem lt_norm_sub_and_lt_of_mem_annulus {p x : RealFourSpace} {a b : ℝ} (hx : x ∈ annulus p a b) : a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  have h1 := hx.1
  have h2 := hx.2
  simp only [mem_ball, mem_closedBall, not_le, dist_eq_norm] at h1 h2
  exact ⟨h2, h1⟩

theorem exists_abs_deriv_smoothTransition_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    by_cases h0 : t < 0
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with u hu
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      rw [this.deriv_eq]; simp
    · have h1 : 1 < t := by
        by_contra h
        exact ht ⟨not_lt.mp h0, not_lt.mp h⟩
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with u hu
        exact Real.smoothTransition.one_of_one_le (le_of_lt hu)
      rw [this.deriv_eq]; simp
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

def radialCutoff (p : RealFourSpace) (c β : ℝ) (x : RealFourSpace) : ℝ := Real.smoothTransition (c * ‖x - p‖ + β)

theorem contDiffOn_radialCutoff (p : RealFourSpace) (c β : ℝ) {U : Set RealFourSpace} (hU : ∀ x ∈ U, x ≠ p) :
    ContDiffOn ℝ ∞ (radialCutoff p c β) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x : RealFourSpace => ‖x - p‖) U :=
    ContDiffOn.norm ℝ (contDiffOn_id.sub contDiffOn_const) fun x hx => sub_ne_zero.2 (hU x hx)
  have h2 : ContDiffOn ℝ ∞ (fun x : RealFourSpace => c * ‖x - p‖ + β) U :=
    (contDiffOn_const.mul h1).add contDiffOn_const
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp_contDiffOn h2

theorem norm_fderiv_radialCutoff_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (p : RealFourSpace) (c β : ℝ)
    {x : RealFourSpace} (hx : x ≠ p) : ‖fderiv ℝ (radialCutoff p c β) x‖ ≤ M * |c| := by
  have hd : DifferentiableAt ℝ (fun y : RealFourSpace => ‖y - p‖) x :=
    (differentiableAt_id.sub_const p).norm ℝ (sub_ne_zero.2 hx)
  have hn1 : ‖fderiv ℝ (fun y : RealFourSpace => ‖y - p‖) x‖ ≤ 1 := by
    have hl : LipschitzWith 1 (fun y : RealFourSpace => ‖y - p‖) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have := abs_norm_sub_norm_le (a - p) (b - p)
      simpa [Real.dist_eq, dist_eq_norm] using this
    simpa using norm_fderiv_le_of_lipschitz ℝ hl
  have hL : HasFDerivAt (fun y : RealFourSpace => c * ‖y - p‖ + β)
      (c • fderiv ℝ (fun y : RealFourSpace => ‖y - p‖) x) x :=
    (hd.hasFDerivAt.const_mul c).add_const β
  have hh : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (c * ‖x - p‖ + β))
      (c * ‖x - p‖ + β) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hc := hh.comp_hasFDerivAt x hL
  have he : radialCutoff p c β = Real.smoothTransition ∘ fun y : RealFourSpace => c * ‖y - p‖ + β := rfl
  rw [he, hc.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  calc _ ≤ M * (|c| * 1) := by
        gcongr
        · exact hM _
    _ = M * |c| := by ring

theorem exists_annulus_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : RealFourSpace) (ρ : ℝ) (out : Bool), 0 < ρ →
    ∃ χ : RealFourSpace → ℝ, ContDiffOn ℝ ∞ χ (annulus p (2 * ρ / 3) (3 * ρ / 2)) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2), ‖fderiv ℝ χ x‖ ≤ M / ρ) ∧
      (if out then (∀ x ∈ annulus p (2 * ρ / 3) (11 * ρ / 10), χ x = 1) ∧
          (∀ x ∈ annulus p (5 * ρ / 4) (3 * ρ / 2), χ x = 0)
        else (∀ x ∈ annulus p (9 * ρ / 10) (3 * ρ / 2), χ x = 1) ∧
          (∀ x ∈ annulus p (2 * ρ / 3) (4 * ρ / 5), χ x = 0)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨M * 10, by positivity, fun p ρ out hρ => ?_⟩
  have hne : ∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2), x ≠ p := by
    intro x hx h
    have := (lt_norm_sub_and_lt_of_mem_annulus hx).1
    rw [h, sub_self, norm_zero] at this
    linarith
  have hb : ∀ c β : ℝ, |c| ≤ 10 / ρ → ∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2),
      ‖fderiv ℝ (radialCutoff p c β) x‖ ≤ M * 10 / ρ := fun c β hc x hx => by
    refine (norm_fderiv_radialCutoff_le hM p c β (hne x hx)).trans ?_
    calc M * |c| ≤ M * (10 / ρ) := by gcongr
      _ = M * 10 / ρ := by ring
  cases out
  · refine ⟨radialCutoff p (10 / ρ) (-8), contDiffOn_radialCutoff _ _ _ hne,
      fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      hb _ _ (by rw [abs_of_pos (by positivity)]), ?_⟩
    simp only [Bool.false_eq_true, if_false]
    constructor
    · intro x hx
      refine Real.smoothTransition.one_of_one_le ?_
      have h := (lt_norm_sub_and_lt_of_mem_annulus hx).1
      have : 10 / ρ * ‖x - p‖ = 10 * (‖x - p‖ / ρ) := by ring
      have h2 : 9 / 10 ≤ ‖x - p‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
      rw [this]; linarith
    · intro x hx
      refine Real.smoothTransition.zero_of_nonpos ?_
      have h := (lt_norm_sub_and_lt_of_mem_annulus hx).2
      have : 10 / ρ * ‖x - p‖ = 10 * (‖x - p‖ / ρ) := by ring
      have h2 : ‖x - p‖ / ρ ≤ 4 / 5 := by rw [div_le_iff₀ hρ]; linarith
      rw [this]; linarith
  · refine ⟨radialCutoff p (-(20 / 3) / ρ) (25 / 3), contDiffOn_radialCutoff _ _ _ hne,
      fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      hb _ _ ?_, ?_⟩
    · rw [abs_div, abs_of_pos hρ, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 3)]
      gcongr
      norm_num
    simp only [if_true]
    constructor
    · intro x hx
      refine Real.smoothTransition.one_of_one_le ?_
      have h := (lt_norm_sub_and_lt_of_mem_annulus hx).2
      have : -(20 / 3) / ρ * ‖x - p‖ = -(20 / 3) * (‖x - p‖ / ρ) := by ring
      have h2 : ‖x - p‖ / ρ ≤ 11 / 10 := by rw [div_le_iff₀ hρ]; linarith
      rw [this]; linarith
    · intro x hx
      refine Real.smoothTransition.zero_of_nonpos ?_
      have h := (lt_norm_sub_and_lt_of_mem_annulus hx).1
      have : -(20 / 3) / ρ * ‖x - p‖ = -(20 / 3) * (‖x - p‖ / ρ) := by ring
      have h2 : 5 / 4 ≤ ‖x - p‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
      rw [this]; linarith

theorem fieldStrength_flat_smul (χ : RealFourSpace → ℝ) (a : GaugePotential r s) (x : RealFourSpace) (hχ : DifferentiableAt ℝ χ x)
    (ha : DifferentiableAt ℝ a x) (i j : Fin 4) :
    fieldStrength Frame.flat (fun y => χ y • a y) x i j = χ x • fieldStrength Frame.flat a x i j +
      (fderiv ℝ χ x (EuclideanSpace.single i 1) • a x j -
        fderiv ℝ χ x (EuclideanSpace.single j 1) • a x i) +
      (χ x ^ 2 - χ x) • InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) := by
  have hcomp : ∀ m n, Frame.flat.directionalDeriv m (fun y => (χ y • a y) n) x =
      χ x • Frame.flat.directionalDeriv m (fun y => a y n) x +
        fderiv ℝ χ x (EuclideanSpace.single m 1) • a x n := by
    intro m n
    have hd : DifferentiableAt ℝ (fun y => a y n) x :=
      (piLpProj (InfinitesimalGaugeAlgebra r s) n).differentiableAt.comp x ha
    change fderiv ℝ (fun y => χ y • a y n) x (EuclideanSpace.single m 1) = _
    rw [fderiv_fun_smul hχ hd]
    simp [Frame.directionalDeriv, Frame.basisVector, Frame.flat]
  have hf : ∀ (b : GaugePotential r s) (m n : Fin 4), fieldStrength Frame.flat b x m n =
      Frame.flat.directionalDeriv m (fun y => b y n) x - Frame.flat.directionalDeriv n (fun y => b y m) x +
        InfinitesimalGaugeAlgebra.bracket (b x m) (b x n) := by
    intro b m n
    change _ - _ + _ - ∑ k, Frame.flat.structureCoeff m n k x • b x k = _
    simp [flat_structureCoeff]
  rw [hf, hf a, hcomp, hcomp]
  have hbr : InfinitesimalGaugeAlgebra.bracket ((χ x • a x) i) ((χ x • a x) j) = (χ x * χ x) • InfinitesimalGaugeAlgebra.bracket (a x i) (a x j) := by
    simp [mul_smul]
  rw [hbr]
  module

theorem gaugeTransform_congr_apply (e : Frame) (h : RealFourSpace → GaugeAmbientAlgebra r s) {B B' : GaugePotential r s} {x : RealFourSpace} (hB : B x = B' x) :
    gaugeTransform e h B x = gaugeTransform e h B' x := by
  simp only [gaugeTransform, hB]

def cutoffPotential (g : RealFourSpace → GaugeAmbientAlgebra r s) (χ : RealFourSpace → ℝ) (A : GaugePotential r s) : GaugePotential r s :=
  gaugeTransform Frame.flat (fun y => star (g y)) (fun y => χ y • gaugeTransform Frame.flat g A y)

section
variable [Fact CurvatureGaugeCovariant] {U : Set RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} {χ : RealFourSpace → ℝ} {x : RealFourSpace}

theorem contDiffOn_gaugeTransform (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) :
    ContDiffOn ℝ ∞ (gaugeTransform Frame.flat g A) U :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).1

theorem contDiffOn_smul_gaugeTransform (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U)
    (hχ : ContDiffOn ℝ ∞ χ U) :
    ContDiffOn ℝ ∞ (fun y => χ y • gaugeTransform Frame.flat g A y) U :=
  hχ.smul (contDiffOn_gaugeTransform hU hA hg)

theorem contDiffOn_cutoffPotential (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U)
    (hχ : ContDiffOn ℝ ∞ χ U) : ContDiffOn ℝ ∞ (cutoffPotential g χ A) U :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U _ _ (flat_isSmoothOn hU) (contDiffOn_smul_gaugeTransform hU hA hg hχ)
    (isSmoothUnitaryOn_star hg)).1

theorem gaugeTransform_star_gaugeTransform (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) :
    gaugeTransform Frame.flat (fun y => star (g y)) (gaugeTransform Frame.flat g A) x = A x :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).2.2.2.2.1 hx

theorem cutoffPotential_eq_of_eq_one (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U)
    (h1 : χ x = 1) : cutoffPotential g χ A x = A x := by
  rw [← gaugeTransform_star_gaugeTransform hU hA hg hx]
  exact gaugeTransform_congr_apply _ _ (by simp [h1])

theorem cutoffPotential_eq_of_eq_zero (h0 : χ x = 0) :
    cutoffPotential g χ A x = gaugeTransform Frame.flat (fun y => star (g y)) 0 x :=
  gaugeTransform_congr_apply _ _ (by simp [h0])

theorem norm_adjointAction (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U)
    (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.adjointAction (g x) ξ‖ = ‖ξ‖ :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).2.2.2.2.2.1 x hx ξ

theorem norm_cutoffPotential_sub_le (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U)
    (h01 : 0 ≤ χ x ∧ χ x ≤ 1) : ‖cutoffPotential g χ A x - A x‖ ≤ ‖gaugeTransform Frame.flat g A x‖ := by
  have hc : ∀ i, ‖(cutoffPotential g χ A x - A x) i‖ ≤ ‖gaugeTransform Frame.flat g A x i‖ := by
    intro i
    have he : (cutoffPotential g χ A x - A x) i =
        InfinitesimalGaugeAlgebra.adjointAction (star (g x)) ((χ x - 1) • gaugeTransform Frame.flat g A x i) := by
      rw [← gaugeTransform_star_gaugeTransform hU hA hg hx]
      change (InfinitesimalGaugeAlgebra.adjointAction (star (g x)) (χ x • gaugeTransform Frame.flat g A x i) - _) -
        (InfinitesimalGaugeAlgebra.adjointAction (star (g x)) (gaugeTransform Frame.flat g A x i) - _) = _
      rw [sub_smul, one_smul, map_sub]
      abel
    rw [he]
    have hn := norm_adjointAction (g := fun y => star (g y)) hU hA (isSmoothUnitaryOn_star hg) hx
      ((χ x - 1) • gaugeTransform Frame.flat g A x i)
    rw [hn, norm_smul, Real.norm_eq_abs]
    have : |χ x - 1| ≤ 1 := abs_le.2 ⟨by linarith [h01.1], by linarith [h01.2]⟩
    calc _ ≤ 1 * ‖gaugeTransform Frame.flat g A x i‖ := by gcongr
      _ = _ := one_mul _
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)

theorem norm_fieldStrength_cutoffPotential (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U)
    (hχ : ContDiffOn ℝ ∞ χ U) (hx : x ∈ U) (i j : Fin 4) :
    ‖fieldStrength Frame.flat (cutoffPotential g χ A) x i j‖ =
      ‖fieldStrength Frame.flat (fun y => χ y • gaugeTransform Frame.flat g A y) x i j‖ := by
  have h := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U _ _ (flat_isSmoothOn hU)
    (contDiffOn_smul_gaugeTransform hU hA hg hχ) (isSmoothUnitaryOn_star hg)).2
  rw [cutoffPotential, h.1 x hx i j]
  exact h.2.2.2.2.1 x hx _

theorem norm_fieldStrength_gaugeTransform (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U)
    (i j : Fin 4) :
    ‖fieldStrength Frame.flat (gaugeTransform Frame.flat g A) x i j‖ = ‖fieldStrength Frame.flat A x i j‖ := by
  have h := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).2
  rw [h.1 x hx i j]
  exact h.2.2.2.2.1 x hx _

end

theorem norm_fieldStrength_smul_le {χ : RealFourSpace → ℝ} {a : GaugePotential r s} {x : RealFourSpace} {C M ρ δ : ℝ} (hχ : DifferentiableAt ℝ χ x)
    (ha : DifferentiableAt ℝ a x) (hC : 0 ≤ C) (hM : 0 ≤ M) (hρ : 0 < ρ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (h01 : 0 ≤ χ x ∧ χ x ≤ 1) (hd : ‖fderiv ℝ χ x‖ ≤ M / ρ) (i j : Fin 4)
    (hF : ‖fieldStrength Frame.flat a x i j‖ ≤ δ / ρ ^ 2) (haB : ‖a x‖ ≤ C * δ / ρ) :
    ‖fieldStrength Frame.flat (fun y => χ y • a y) x i j‖ ≤
      (1 + 2 * M * C + ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ * C ^ 2) * δ / ρ ^ 2 := by
  set B := ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  have hcomp : ∀ n, ‖a x n‖ ≤ C * δ / ρ := fun n => (PiLp.norm_apply_le _ n).trans haB
  have h1 : ‖χ x • fieldStrength Frame.flat a x i j‖ ≤ δ / ρ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h01.1]
    calc _ ≤ 1 * ‖fieldStrength Frame.flat a x i j‖ := by gcongr; exact h01.2
      _ ≤ _ := by rw [one_mul]; exact hF
  have h2 : ∀ m n, ‖fderiv ℝ χ x (EuclideanSpace.single m 1) • a x n‖ ≤
      (M / ρ) * (C * δ / ρ) := by
    intro m n
    rw [norm_smul]
    have hm : ‖fderiv ℝ χ x (EuclideanSpace.single m 1)‖ ≤ M / ρ := by
      refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
      simpa using hd
    exact mul_le_mul hm (hcomp n) (norm_nonneg _) (by positivity)
  have h3 : ‖(χ x ^ 2 - χ x) • InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)‖ ≤ B * (C * δ / ρ) * (C * δ / ρ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hq : |χ x ^ 2 - χ x| ≤ 1 := abs_le.2 ⟨by nlinarith [h01.1, h01.2], by nlinarith [h01.1, h01.2]⟩
    have hb : ‖InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)‖ ≤ B * ‖a x i‖ * ‖a x j‖ :=
      (InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s).le_opNorm₂ _ _
    calc _ ≤ 1 * ‖InfinitesimalGaugeAlgebra.bracket (a x i) (a x j)‖ := by gcongr
      _ ≤ B * ‖a x i‖ * ‖a x j‖ := by rw [one_mul]; exact hb
      _ ≤ _ := by
        have := hcomp i
        have := hcomp j
        gcongr
  rw [fieldStrength_flat_smul χ a x hχ ha]
  have ht : 0 ≤ δ / ρ ^ 2 := by positivity
  have e2 : (M / ρ) * (C * δ / ρ) = M * C * (δ / ρ ^ 2) := by field_simp
  have e3 : B * (C * δ / ρ) * (C * δ / ρ) = B * C ^ 2 * δ * (δ / ρ ^ 2) := by field_simp
  have e4 : B * C ^ 2 * δ * (δ / ρ ^ 2) ≤ B * C ^ 2 * (δ / ρ ^ 2) := by
    have : 0 ≤ B * C ^ 2 := by positivity
    nlinarith [mul_nonneg this ht]
  have e5 : (1 + 2 * M * C + B * C ^ 2) * δ / ρ ^ 2 =
      δ / ρ ^ 2 + 2 * (M * C * (δ / ρ ^ 2)) + B * C ^ 2 * (δ / ρ ^ 2) := by ring
  rw [e5]
  have t1 := norm_add_le (χ x • fieldStrength Frame.flat a x i j +
    (fderiv ℝ χ x (EuclideanSpace.single i 1) • a x j -
      fderiv ℝ χ x (EuclideanSpace.single j 1) • a x i))
    ((χ x ^ 2 - χ x) • InfinitesimalGaugeAlgebra.bracket (a x i) (a x j))
  have t2 := norm_add_le (χ x • fieldStrength Frame.flat a x i j)
    (fderiv ℝ χ x (EuclideanSpace.single i 1) • a x j -
      fderiv ℝ χ x (EuclideanSpace.single j 1) • a x i)
  have t3 := norm_sub_le (fderiv ℝ χ x (EuclideanSpace.single i 1) • a x j)
    (fderiv ℝ χ x (EuclideanSpace.single j 1) • a x i)
  have := h2 i j
  have := h2 j i
  rw [e2] at *
  rw [e3] at h3
  linarith

end AnnulusCutoffPotential

open AnnulusCutoffPotential in
theorem annulusCutoffToPureGauge [Fact AnnulusGaugeBoundedByCurvature] [Fact CurvatureGaugeCovariant] : AnnulusCutoffToPureGauge := by
  intro r s
  obtain ⟨C, ε, hC, hε, H⟩ := (Fact.out : AnnulusGaugeBoundedByCurvature) r s
  obtain ⟨M, hM, Hχ⟩ := exists_annulus_cutoff
  set Cf := 1 + 2 * M * C + ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ * C ^ 2 with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf + C, min ε 1, by positivity, by positivity, ?_⟩
  intro A p ρ δ out hρ hδ hA hF
  have hsub : annulus p (2 * ρ / 3) (3 * ρ / 2) ⊆ annulus p (ρ / 2) (2 * ρ) :=
    annulus_subset_annulus (by linarith) (by linarith)
  obtain ⟨g, hg, hga⟩ := H A p ρ δ hρ (hδ.trans (min_le_left _ _)) hA hF
  obtain ⟨χ, hχs, hχ01, hχd, hχc⟩ := Hχ p ρ out hρ
  have hU := isOpen_annulus p (2 * ρ / 3) (3 * ρ / 2)
  have hAU : ContDiffOn ℝ ∞ A (annulus p (2 * ρ / 3) (3 * ρ / 2)) := hA.mono hsub
  refine ⟨fun y => star (g y), cutoffPotential g χ A, isSmoothUnitaryOn_star hg, contDiffOn_cutoffPotential hU hAU hg hχs, ?_, ?_⟩
  · intro x hx
    have hδ0 : 0 ≤ δ := by
      have h0 : 0 ≤ δ / ρ ^ 2 := (norm_nonneg _).trans (hF x (hsub hx) 0 0)
      have h1 : δ = δ / ρ ^ 2 * ρ ^ 2 := by field_simp
      rw [h1]; positivity
    have hδ1 : δ ≤ 1 := hδ.trans (min_le_right _ _)
    constructor
    · intro i j
      rw [norm_fieldStrength_cutoffPotential hU hAU hg hχs hx]
      have hxn := hU.mem_nhds hx
      have hb := norm_fieldStrength_smul_le (M := M) (C := C) (δ := δ) (ρ := ρ) (i := i) (j := j)
        ((hχs.contDiffAt hxn).differentiableAt (by simp))
        (((contDiffOn_gaugeTransform hU hAU hg).contDiffAt hxn).differentiableAt (by simp)) hC.le hM hρ hδ0 hδ1
        (hχ01 x) (hχd x hx) (by rw [norm_fieldStrength_gaugeTransform hU hAU hg hx]; exact hF x (hsub hx) i j) (hga x hx)
      have hb' : ‖fieldStrength Frame.flat (fun y => χ y • gaugeTransform Frame.flat g A y) x i j‖ ≤
          Cf * δ / ρ ^ 2 := hb
      have h0 : 0 ≤ C * δ / ρ ^ 2 := by positivity
      have e : (Cf + C) * δ / ρ ^ 2 = Cf * δ / ρ ^ 2 + C * δ / ρ ^ 2 := by ring
      rw [e]
      linarith
    · refine (norm_cutoffPotential_sub_le hU hAU hg hx (hχ01 x)).trans ((hga x hx).trans ?_)
      have h0 : 0 ≤ Cf * δ / ρ := by positivity
      have e : (Cf + C) * δ / ρ = Cf * δ / ρ + C * δ / ρ := by ring
      rw [e]
      linarith
  · cases out
    · simp only [Bool.false_eq_true, if_false] at hχc ⊢
      exact ⟨fun x hx => cutoffPotential_eq_of_eq_one hU hAU hg (annulus_subset_annulus (by linarith) le_rfl hx) (hχc.1 x hx),
        fun x hx => cutoffPotential_eq_of_eq_zero (hχc.2 x hx)⟩
    · simp only [if_true] at hχc ⊢
      exact ⟨fun x hx => cutoffPotential_eq_of_eq_one hU hAU hg (annulus_subset_annulus le_rfl (by linarith) hx) (hχc.1 x hx),
        fun x hx => cutoffPotential_eq_of_eq_zero (hχc.2 x hx)⟩

instance instFactAnnulusCutoffToPureGauge [Fact AnnulusGaugeBoundedByCurvature] [Fact CurvatureGaugeCovariant] : Fact AnnulusCutoffToPureGauge :=
  ⟨annulusCutoffToPureGauge⟩

end MonopoleEquations
