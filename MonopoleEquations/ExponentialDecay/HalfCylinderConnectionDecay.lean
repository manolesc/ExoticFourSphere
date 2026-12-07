import MonopoleEquations.ExponentialDecay.ShiftedPotentialDerivBound
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDecayBounds
open PlanarFieldEquations

theorem exists_expBoundedOnLeftHalfPlane_shiftedPotentialIm (hE : FieldEquationsCoordFormulas) (hCy : CylinderChartProperties) (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u)
    (pφ pb q : ℝ) (Cφ Cb : ℕ → ℝ) (hφ : ExpBoundedOnLeftHalfPlane pφ 0 Cφ (spinorField u)) (hb : ExpBoundedOnLeftHalfPlane pb 0 Cb (fiberPotentials u))
    (hq1 : q ≤ pφ + pφ) (hq2 : q ≤ pb + pb) (a : ℝ) (ha : a = 2 * coneExponent τ + q) (hapos : 0 < a) :
    ∃ C', ExpBoundedOnLeftHalfPlane a 0 C' (shiftedPotentialIm τ y u) := by
  obtain ⟨Ca, hCa, -, -⟩ := hu.exists_expBoundedOnLeftHalfPlane
  obtain ⟨K, hK⟩ := exists_bound_derivAlongReal_shiftedPotentialIm t₀ t' τ y u hE hCy hτ hu pφ pb q Cφ Cb hφ hb hq1 hq2
  have hCa0 := nonneg_of_expBoundedOnLeftHalfPlane _ Ca _ hCa
  refine ⟨fun j => |K j| / a + Ca j * Real.exp a, fun j w hw0 => ?_⟩
  have hE0 : 0 ≤ Ca j * Real.exp a := mul_nonneg (hCa0 j) (Real.exp_pos a).le
  by_cases hw : w.re < -1
  · have h1 := iteratedFDerivNorm_le_of_derivAlongReal_le (-1) (1 / 10) a (Ca j) (K j) j (shiftedPotentialIm τ y u) (by norm_num) hapos
      (contDiffOn_shiftedPotentialIm t₀ t' τ y u hCy hτ hu) (fun v hv => hCa j v (by linarith))
      (fun v hv => by rw [ha]; exact hK j v hv) w hw
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : K j / a ≤ |K j| / a := div_le_div_of_nonneg_right (le_abs_self _) hapos.le
    linarith
  · push Not at hw
    have h1 := hCa j w hw0
    have h2 : Real.exp (1 / 10 * w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : iteratedFDerivNorm j (shiftedPotentialIm τ y u) w ≤ Ca j := h1.trans (by nlinarith [hCa0 j])
    have h4 : 1 ≤ Real.exp a * Real.exp (a * w.re) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h5 : 0 ≤ |K j| / a * Real.exp (a * w.re) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hapos.le) (Real.exp_pos _).le
    calc iteratedFDerivNorm j (shiftedPotentialIm τ y u) w ≤ Ca j * (Real.exp a * Real.exp (a * w.re)) := by nlinarith [hCa0 j]
      _ ≤ (|K j| / a + Ca j * Real.exp a) * Real.exp (a * w.re) := by nlinarith

end HalfCylinderDecayBounds

open PlanarFieldEquations in
theorem connectionDecayOnHalfCylinder_of_coordFormulas [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] : ConnectionDecayOnHalfCylinder := by
  intro t₀ t' _ _ τ hτ y u hu
  have hE : FieldEquationsCoordFormulas := Fact.out
  have hCy : CylinderChartProperties := Fact.out
  have hκ : 2 / 3 ≤ coneExponent τ := by simp only [coneExponent]; linarith [hτ.1]
  obtain ⟨C, -, hb, hφ⟩ := hu.exists_expBoundedOnLeftHalfPlane
  refine ⟨HalfCylinderDecayBounds.exists_expBoundedOnLeftHalfPlane_shiftedPotentialIm hE hCy t₀ t' τ y u hτ hu _ _ (-coneExponent τ) C C hφ hb (by linarith) (by linarith)
    (coneExponent τ) (by ring) (by linarith), ?_⟩
  intro C' hb' hφ'
  exact HalfCylinderDecayBounds.exists_expBoundedOnLeftHalfPlane_shiftedPotentialIm hE hCy t₀ t' τ y u hτ hu 0 0 0 C' C' hφ' hb' (by norm_num) (by norm_num)
    (2 * coneExponent τ) (by ring) (by linarith)

instance instFactConnectionDecayOnHalfCylinder [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] : Fact ConnectionDecayOnHalfCylinder :=
  ⟨connectionDecayOnHalfCylinder_of_coordFormulas⟩

end MonopoleEquations
