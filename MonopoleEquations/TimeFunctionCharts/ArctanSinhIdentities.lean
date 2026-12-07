import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.ArctanSinhIdentities

theorem arctanSinh_eq (h : ℝ) : TubeModelGeometry.arctanSinh h = Real.arctan (Real.sinh h) := rfl

theorem pi_div_two_sub_arctanSinh_eq (h : ℝ) : π / 2 - TubeModelGeometry.arctanSinh h = 2 * Real.arctan (Real.exp (-h)) := by
  have hx : 0 < Real.exp (-h) := Real.exp_pos _
  have a0 : 0 < Real.arctan (Real.exp (-h)) := Real.arctan_pos.2 hx
  have a1 := Real.arctan_lt_pi_div_two (Real.exp (-h))
  have ht : Real.tan (π / 2 - 2 * Real.arctan (Real.exp (-h))) = Real.sinh h := by
    have he : Real.exp h = (Real.exp (-h))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [Real.tan_pi_div_two_sub, Real.tan_two_mul, Real.tan_arctan, inv_div, Real.sinh_eq, he]
    field_simp
  have : TubeModelGeometry.arctanSinh h = π / 2 - 2 * Real.arctan (Real.exp (-h)) := by
    rw [arctanSinh_eq, ← ht]
    exact Real.arctan_tan (by linarith) (by linarith)
  linarith

theorem div_two_le_arctan_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.arctan x := by
  have a0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 h0
  have a1 : Real.arctan x ≤ π / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_mono h1
  have hp := Real.pi_pos
  have hc : 1 / 2 ≤ Real.cos (Real.arctan x) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi a0 (by linarith) (by linarith)
  have hs : Real.sin (Real.arctan x) ≤ Real.arctan x := Real.sin_le a0
  have ht : Real.tan (Real.arctan x) = x := Real.tan_arctan x
  rw [Real.tan_eq_sin_div_cos, div_eq_iff (by linarith)] at ht
  nlinarith

theorem arctan_le_self_of_nonneg {x : ℝ} (h0 : 0 ≤ x) : Real.arctan x ≤ x := by
  have a0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.2 h0
  have := Real.le_tan a0 (Real.arctan_lt_pi_div_two x)
  rwa [Real.tan_arctan] at this

theorem pi_mul_half_sub_arctanSinh_div_pi_div_two_eq (h : ℝ) : π * (1 / 2 - TubeModelGeometry.arctanSinh h / π) / 2 = Real.arctan (Real.exp (-h)) := by
  have := pi_div_two_sub_arctanSinh_eq h
  have hp := Real.pi_ne_zero
  field_simp
  linarith

theorem isSmoothNear_arsinh_tan {u : ℝ} (hu : |u| < π / 2) : IsSmoothNear (fun t => Real.arsinh (Real.tan t)) u := by
  rw [abs_lt] at hu
  have : Ioo (-(π / 2)) (π / 2) ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
  filter_upwards [this] with y hy
  exact (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo hy).ne').arsinh

theorem tan_pi_mul_div_two_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : 0 < Real.tan (π * u / 2) := by
  have hp := Real.pi_pos
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)

theorem isSmoothNear_neg_log_tan_pi_mul_div_two {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    IsSmoothNear (fun t => -Real.log (Real.tan (π * t / 2))) u := by
  have : Ioo (0 : ℝ) 1 ∈ 𝓝 u := isOpen_Ioo.mem_nhds ⟨h0, h1⟩
  filter_upwards [this] with y hy
  have hp := Real.pi_pos
  have hc : Real.cos (π * y / 2) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 < π * y / 2 := by have := hy.1; positivity
      linarith
    · have := hy.2; nlinarith
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => π * t / 2) y := by fun_prop
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => Real.tan (π * t / 2)) y :=
    ContDiffAt.comp (g := Real.tan) y (Real.contDiffAt_tan.2 hc) hl
  exact (ht.log (tan_pi_mul_div_two_pos hy.1 hy.2).ne').neg

theorem half_sub_arctanSinh_neg_log_tan_div_pi_eq {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    1 / 2 - TubeModelGeometry.arctanSinh (-Real.log (Real.tan (π * u / 2))) / π = u := by
  have hp := Real.pi_pos
  have ht := tan_pi_mul_div_two_pos h0 h1
  have hh := pi_div_two_sub_arctanSinh_eq (-Real.log (Real.tan (π * u / 2)))
  rw [neg_neg, Real.exp_log ht, Real.arctan_tan (by nlinarith) (by nlinarith)] at hh
  have : TubeModelGeometry.arctanSinh (-Real.log (Real.tan (π * u / 2))) = π / 2 - π * u := by linarith
  rw [this]
  field_simp
  ring

theorem neg_log_tan_one_sub_eq_log_tan (u : ℝ) :
    -Real.log (Real.tan (π * (1 - u) / 2)) = Real.log (Real.tan (π * u / 2)) := by
  have : π * (1 - u) / 2 = π / 2 - π * u / 2 := by ring
  rw [this, Real.tan_pi_div_two_sub, Real.log_inv, neg_neg]

end MonopoleEquations.ArctanSinhIdentities

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ArctanSinhIdentities

theorem arctanSinhProperties : ArctanSinhProperties := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_sinh.arctan
  · exact Real.arctan_strictMono.comp Real.sinh_strictMono
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [arctanSinh_eq, Real.sinh_neg, Real.arctan_neg]
    · rw [arctanSinh_eq, abs_lt]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    · rw [arctanSinh_eq, Real.tan_arctan, Real.arsinh_sinh]
    · rw [pi_mul_half_sub_arctanSinh_div_pi_div_two_eq, Real.tan_arctan, Real.log_exp, neg_neg]
    · intro h0
      have hx : 0 ≤ Real.exp (-h) := (Real.exp_pos _).le
      have h1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [pi_div_two_sub_arctanSinh_eq]
      have := div_two_le_arctan_of_le_one hx h1
      have := arctan_le_self_of_nonneg hx
      constructor <;> linarith
  · intro u hu
    refine ⟨?_, isSmoothNear_arsinh_tan hu⟩
    have hu' := abs_lt.1 hu
    rw [arctanSinh_eq, Real.sinh_arsinh, Real.arctan_tan hu'.1 hu'.2]
  · intro u h0 h1
    exact ⟨half_sub_arctanSinh_neg_log_tan_div_pi_eq h0 h1, isSmoothNear_neg_log_tan_pi_mul_div_two h0 h1, neg_log_tan_one_sub_eq_log_tan u⟩
  · intro l t
    have : l * -t / 2 = -(l * t / 2) := by ring
    simp only [BubblingData.arsinhTanHalf, this, Real.tan_neg, Real.arsinh_neg]

instance instFactArctanSinhProperties : Fact ArctanSinhProperties := ⟨arctanSinhProperties⟩

end MonopoleEquations.BubbleGluing
