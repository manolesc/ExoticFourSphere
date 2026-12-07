import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace UnitaryChart
variable {r s : ℕ}

theorem hasFDerivAt_norm_inv_smul_of_inner_eq_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E} {L : F →L[ℝ] E} {u : E}
    (hf : ∀ x, f x = u + L x) (hu : ‖u‖ = 1) (hL : ∀ x, ⟪u, L x⟫ = 0) :
    HasFDerivAt (fun x => ‖f x‖⁻¹ • f x) L 0 := by
  have hf' : HasFDerivAt f L 0 := by
    have e : f = fun x => u + L x := funext hf
    rw [e]; exact ((hasFDerivAt_const u (0 : F)).add L.hasFDerivAt).congr_fderiv (zero_add L)
  have hf0 : f 0 = u := by simp [hf]
  have h1 : HasFDerivAt (fun x => ‖f x‖ ^ 2) (0 : F →L[ℝ] ℝ) 0 :=
    hf'.norm_sq.congr_fderiv (by ext x; simp [hf0, hL])
  have h0 : ‖f 0‖ ^ 2 ≠ 0 := by simp [hf0, hu]
  have h2 : HasFDerivAt (fun y => √(‖f y‖ ^ 2)) (0 : F →L[ℝ] ℝ) 0 := by simpa using h1.sqrt h0
  have h0' : √(‖f 0‖ ^ 2) ≠ 0 := by simp [hf0, hu]
  have h3 := ((hasDerivAt_inv h0').comp_hasFDerivAt (0 : F) h2).smul hf'
  have e : (fun x => ‖f x‖⁻¹ • f x) = fun x => (√(‖f x‖ ^ 2))⁻¹ • f x := by
    funext x; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine h3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  simp [hf0, hu]

theorem fst_one_add_toGaugeAlgebra_ne_zero (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a ≠ 0 := by
  intro h
  have := congrArg (fun q : ℍ => q.re) h
  simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst] at this

theorem snd_one_add_toGaugeAlgebra_ne_zero (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd] at this

theorem contDiff_unitaryChart : ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := by
  have h0 : ContDiff ℝ ∞ fun ξ : InfinitesimalGaugeAlgebra r s => 1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := contDiff_const.add InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff
  unfold InfinitesimalGaugeAlgebra.unitaryChart
  refine ContDiff.prodMk (contDiff_pi.2 fun a => ?_) (contDiff_pi.2 fun b => ?_)
  · have hf : ContDiff ℝ ∞ fun ξ : InfinitesimalGaugeAlgebra r s => (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a := contDiff_pi.1 h0.fst a
    exact ((hf.norm ℝ fun ξ => fst_one_add_toGaugeAlgebra_ne_zero ξ a).inv fun ξ => norm_ne_zero_iff.2 (fst_one_add_toGaugeAlgebra_ne_zero ξ a)).smul hf
  · have hf : ContDiff ℝ ∞ fun ξ : InfinitesimalGaugeAlgebra r s => (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b := contDiff_pi.1 h0.snd b
    exact ((hf.norm ℝ fun ξ => snd_one_add_toGaugeAlgebra_ne_zero ξ b).inv fun ξ => norm_ne_zero_iff.2 (snd_one_add_toGaugeAlgebra_ne_zero ξ b)).smul hf

theorem unitaryChart_zero : InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s) = 1 := by
  unfold InfinitesimalGaugeAlgebra.unitaryChart
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;> simp

theorem norm_inv_norm_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem unitaryChart_mem_unitary (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.unitaryChart ξ ∈ unitary (GaugeAmbientAlgebra r s) :=
  (mem_unitary_iff _).2 ⟨fun a => norm_inv_norm_smul_eq_one (fst_one_add_toGaugeAlgebra_ne_zero ξ a), fun b => norm_inv_norm_smul_eq_one (snd_one_add_toGaugeAlgebra_ne_zero ξ b)⟩

theorem star_unitaryChart (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.unitaryChart ξ) = InfinitesimalGaugeAlgebra.unitaryChart (-ξ) := by
  have hs : 1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (-ξ) = star (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
    rw [map_neg, star_add, star_one, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra]
  unfold InfinitesimalGaugeAlgebra.unitaryChart
  rw [hs]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp only [Prod.fst_star, Pi.star_apply, Quaternion.norm_star]
    ext <;> simp
  · simp only [Prod.snd_star, Pi.star_apply, star_smul, star_trivial, norm_star]

theorem inner_one_quaternion_eq_re (q : ℍ) : ⟪(1 : ℍ), q⟫ = q.re := by rw [quaternion_inner_eq_coords]; simp
theorem inner_one_complex_eq_re (z : ℂ) : ⟪(1 : ℂ), z⟫ = z.re := by simp [Complex.inner]

theorem hasFDerivAt_unitaryChart_zero : HasFDerivAt (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) InfinitesimalGaugeAlgebra.toGaugeAlgebra 0 := by
  have h1 : HasFDerivAt (fun ξ : InfinitesimalGaugeAlgebra r s => (InfinitesimalGaugeAlgebra.unitaryChart ξ).1)
      ((ContinuousLinearMap.fst ℝ _ _).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra) 0 := by
    refine hasFDerivAt_pi'.2 fun a => ?_
    exact hasFDerivAt_norm_inv_smul_of_inner_eq_zero (u := (1 : ℍ))
      (L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℍ) a).comp ((ContinuousLinearMap.fst ℝ _ _).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra))
      (fun x => rfl) norm_one (fun x => by
        rw [inner_one_quaternion_eq_re]; simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst])
  have h2 : HasFDerivAt (fun ξ : InfinitesimalGaugeAlgebra r s => (InfinitesimalGaugeAlgebra.unitaryChart ξ).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra) 0 := by
    refine hasFDerivAt_pi'.2 fun b => ?_
    exact hasFDerivAt_norm_inv_smul_of_inner_eq_zero (u := (1 : ℂ))
      (L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) b).comp ((ContinuousLinearMap.snd ℝ _ _).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra))
      (fun x => rfl) norm_one (fun x => by
        rw [inner_one_complex_eq_re]; simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd])
  exact (h1.prodMk h2).congr_fderiv
    (ContinuousLinearMap.ext fun x => rfl : _ = (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s))

def divByRealPart (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s :=
  (fun a => ⟪(1 : ℍ), g.1 a⟫⁻¹ • g.1 a, fun b => ⟪(1 : ℂ), g.2 b⟫⁻¹ • g.2 b)

def unitaryChartInv (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.ofGaugeAlgebra (divByRealPart g)

theorem abs_re_le_norm_quaternion (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have h : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [quaternion_norm_sq_eq_coords]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have := sq_le_sq.1 h
  rwa [abs_norm] at this

theorem re_pos_of_mem_ball_one {g : GaugeAmbientAlgebra r s} (hg : g ∈ Metric.ball (1 : GaugeAmbientAlgebra r s) 1) :
    (∀ a, 0 < (g.1 a).re) ∧ ∀ b, 0 < (g.2 b).re := by
  rw [Metric.mem_ball, dist_eq_norm] at hg
  constructor
  · intro a
    have h1 : ‖(g - 1).1 a‖ < 1 := lt_of_le_of_lt ((norm_le_pi_norm _ a).trans (norm_fst_le _)) hg
    have h2 := abs_re_le_norm_quaternion ((g - 1).1 a)
    have h3 : ((g - 1).1 a).re = (g.1 a).re - 1 := by simp
    rw [h3] at h2
    linarith [abs_le.1 h2]
  · intro b
    have h1 : ‖(g - 1).2 b‖ < 1 := lt_of_le_of_lt ((norm_le_pi_norm _ b).trans (norm_snd_le _)) hg
    have h2 := Complex.abs_re_le_norm ((g - 1).2 b)
    have h3 : ((g - 1).2 b).re = (g.2 b).re - 1 := by simp
    rw [h3] at h2
    linarith [abs_le.1 h2]

theorem contDiffOn_unitaryChartInv : ContDiffOn ℝ ∞ (unitaryChartInv : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s) (Metric.ball 1 1) := by
  refine InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ?_
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun a => ?_) (contDiffOn_pi.2 fun b => ?_)
  · have hf : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => g.1 a := contDiff_pi.1 contDiff_fst a
    refine ((contDiff_const.inner ℝ hf).contDiffOn.inv fun g hg => ?_).smul hf.contDiffOn
    rw [inner_one_quaternion_eq_re]; exact ((re_pos_of_mem_ball_one hg).1 a).ne'
  · have hf : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => g.2 b := contDiff_pi.1 contDiff_snd b
    refine ((contDiff_const.inner ℝ hf).contDiffOn.inv fun g hg => ?_).smul hf.contDiffOn
    rw [inner_one_complex_eq_re]; exact ((re_pos_of_mem_ball_one hg).2 b).ne'

theorem unitaryChartInv_one : unitaryChartInv (1 : GaugeAmbientAlgebra r s) = 0 := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [unitaryChartInv, divByRealPart, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, imCoords]
  · simp [unitaryChartInv, divByRealPart, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]

theorem fst_one_add_toGaugeAlgebra_unitaryChartInv (g : GaugeAmbientAlgebra r s) (a : Fin r) (h : (g.1 a).re ≠ 0) :
    (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).1 a = (g.1 a).re⁻¹ • g.1 a := by
  ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, unitaryChartInv, divByRealPart, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, inner_one_quaternion_eq_re, imCoords, h]

theorem snd_one_add_toGaugeAlgebra_unitaryChartInv (g : GaugeAmbientAlgebra r s) (b : Fin s) (h : (g.2 b).re ≠ 0) :
    (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).2 b = (g.2 b).re⁻¹ • g.2 b := by
  apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd, unitaryChartInv, divByRealPart, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr, h]

theorem inv_norm_smul_smul_eq_self_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : ‖x‖ = 1)
    {c : ℝ} (hc : 0 < c) : ‖c • x‖⁻¹ • (c • x) = x := by
  rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hc, smul_smul, inv_mul_cancel₀ hc.ne',
    one_smul]

theorem unitaryChart_unitaryChartInv {g : GaugeAmbientAlgebra r s} (hu : g ∈ unitary (GaugeAmbientAlgebra r s)) (hb : g ∈ Metric.ball (1 : GaugeAmbientAlgebra r s) 1) :
    InfinitesimalGaugeAlgebra.unitaryChart (unitaryChartInv g) = g := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff g).1 hu
  obtain ⟨p1, p2⟩ := re_pos_of_mem_ball_one hb
  unfold InfinitesimalGaugeAlgebra.unitaryChart
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · show ‖(1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).1 a‖⁻¹ • (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).1 a = g.1 a
    rw [fst_one_add_toGaugeAlgebra_unitaryChartInv g a (p1 a).ne']
    exact inv_norm_smul_smul_eq_self_of_pos (h1 a) (inv_pos.2 (p1 a))
  · show ‖(1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).2 b‖⁻¹ • (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra (unitaryChartInv g)).2 b = g.2 b
    rw [snd_one_add_toGaugeAlgebra_unitaryChartInv g b (p2 b).ne']
    exact inv_norm_smul_smul_eq_self_of_pos (h2 b) (inv_pos.2 (p2 b))

end UnitaryChart

open UnitaryChart in
theorem unitaryChartSmoothLocalInverse : UnitaryChartSmoothLocalInverse := fun _ _ =>
  ⟨contDiff_unitaryChart, unitaryChart_zero, fun ξ => ⟨unitaryChart_mem_unitary ξ, star_unitaryChart ξ⟩, hasFDerivAt_unitaryChart_zero, unitaryChartInv, contDiffOn_unitaryChartInv,
    unitaryChartInv_one, fun _ hu hb => unitaryChart_unitaryChartInv hu hb⟩

instance instFactUnitaryChartSmoothLocalInverse : Fact UnitaryChartSmoothLocalInverse := ⟨unitaryChartSmoothLocalInverse⟩
end MonopoleEquations
