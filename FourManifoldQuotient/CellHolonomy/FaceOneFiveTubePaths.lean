import FourManifoldQuotient.CellHolonomy.FaceOneFiveTubeMap

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceOneFiveTube

noncomputable def basePoint : ↥(pantsTube verticalTubeRadius) := ⟨tubePoint 0 0 (Real.pi / 2), tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
noncomputable def leftPoint : ↥(pantsTube verticalTubeRadius) := ⟨tubePoint (-2) 0 (Real.pi / 2), tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
noncomputable def rightPoint : ↥(pantsTube verticalTubeRadius) := ⟨tubePoint 2 0 (Real.pi / 2), tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
noncomputable def oppositeAnglePoint : ↥(pantsTube verticalTubeRadius) := ⟨tubePoint 0 0 (-(Real.pi / 2)), tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

noncomputable def tubePath (u v θ : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hθ : Continuous θ)
    (hm : ∀ t : I, tubePoint (u t) (v t) (θ t) ∈ pantsTube verticalTubeRadius) {p q : ↥(pantsTube verticalTubeRadius)}
    (hp : tubePoint (u 0) (v 0) (θ 0) = p.1) (hq : tubePoint (u 1) (v 1) (θ 1) = q.1) : Path p q where
  toFun t := ⟨tubePoint (u t) (v t) (θ t), hm t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold tubePoint
    have h1 : Continuous fun t : I => complexOfReIm (u t) (v t) :=
      continuous_complexOfReIm.comp ((hu.comp continuous_subtype_val).prodMk (hv.comp continuous_subtype_val))
    have h2 : Continuous fun t : I => Circle.exp (θ t) :=
      Circle.exp.continuous.comp (hθ.comp continuous_subtype_val)
    exact h1.prodMk (h2.prodMk continuous_const)
  source' := Subtype.ext (by simpa using hp)
  target' := Subtype.ext (by simpa using hq)

lemma coe_tubePath_apply (u v θ : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hθ : Continuous θ)
    (hm : ∀ t : I, tubePoint (u t) (v t) (θ t) ∈ pantsTube verticalTubeRadius) {p q : ↥(pantsTube verticalTubeRadius)}
    (hp : tubePoint (u 0) (v 0) (θ 0) = p.1) (hq : tubePoint (u 1) (v 1) (θ 1) = q.1) (t : I) :
    (tubePath u v θ hu hv hθ hm hp hq t).1 = tubePoint (u t) (v t) (θ t) := rfl

noncomputable def upperArcToLeft : Path basePoint leftPoint :=
  tubePath (fun t => -2 * t) (fun t => 4 * t * (1 - t)) (fun _ => Real.pi / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => by
      have h0 := t.2.1; have h1 := t.2.2
      refine tubePoint_mem_pantsTube (Or.inl (by intro h; linarith)) ?_ ?_ ?_
      · by_cases h : (t : ℝ) = 1 / 2
        · right; simp only [h]; norm_num
        · left; intro h'; apply h; linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * (t : ℝ) - 1), mul_nonneg h0 (sub_nonneg.mpr h1)])
    (by simp [basePoint]) (by simp [leftPoint])

noncomputable def lowerArcFromLeft : Path leftPoint basePoint :=
  tubePath (fun t => -2 + 2 * t) (fun t => -(4 * t * (1 - t))) (fun _ => Real.pi / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => by
      have h0 := t.2.1; have h1 := t.2.2
      refine tubePoint_mem_pantsTube (Or.inl (by intro h; linarith)) ?_ ?_ ?_
      · by_cases h : (t : ℝ) = 1 / 2
        · right; simp only [h]; norm_num
        · left; intro h'; apply h; linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * (t : ℝ) - 1), mul_nonneg h0 (sub_nonneg.mpr h1)])
    (by simp [leftPoint]) (by simp [basePoint])

noncomputable def lowerArcToRight : Path basePoint rightPoint :=
  tubePath (fun t => 2 * t) (fun t => -(4 * t * (1 - t))) (fun _ => Real.pi / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => by
      have h0 := t.2.1; have h1 := t.2.2
      refine tubePoint_mem_pantsTube ?_ (Or.inl (by intro h; linarith)) ?_ ?_
      · by_cases h : (t : ℝ) = 1 / 2
        · right; simp only [h]; norm_num
        · left; intro h'; apply h; linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * (t : ℝ) - 1), mul_nonneg h0 (sub_nonneg.mpr h1)])
    (by simp [basePoint]) (by simp [rightPoint])

noncomputable def upperArcFromRight : Path rightPoint basePoint :=
  tubePath (fun t => 2 - 2 * t) (fun t => 4 * t * (1 - t)) (fun _ => Real.pi / 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => by
      have h0 := t.2.1; have h1 := t.2.2
      refine tubePoint_mem_pantsTube ?_ (Or.inl (by intro h; linarith)) ?_ ?_
      · by_cases h : (t : ℝ) = 1 / 2
        · right; simp only [h]; norm_num
        · left; intro h'; apply h; linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * (t : ℝ) - 1), mul_nonneg h0 (sub_nonneg.mpr h1)])
    (by simp [rightPoint]) (by simp [basePoint])

noncomputable def angleHalfTurn : Path basePoint oppositeAnglePoint :=
  tubePath (fun _ => 0) (fun _ => 0) (fun t => Real.pi / 2 + Real.pi * t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by show tubePoint 0 0 (Real.pi / 2 + Real.pi * 0) = tubePoint 0 0 (Real.pi / 2); rw [mul_zero, add_zero])
    (by show tubePoint 0 0 (Real.pi / 2 + Real.pi * 1) = tubePoint 0 0 (-(Real.pi / 2))
        rw [show Real.pi / 2 + Real.pi * 1 = -(Real.pi / 2) + 2 * Real.pi by ring, tubePoint, tubePoint,
          Circle.exp_add_two_pi])

noncomputable def angleHalfTurnBack : Path oppositeAnglePoint basePoint :=
  tubePath (fun _ => 0) (fun _ => 0) (fun t => -(Real.pi / 2) + Real.pi * t)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => tubePoint_mem_pantsTube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by show tubePoint 0 0 (-(Real.pi / 2) + Real.pi * 0) = tubePoint 0 0 (-(Real.pi / 2)); rw [mul_zero, add_zero])
    (by show tubePoint 0 0 (-(Real.pi / 2) + Real.pi * 1) = tubePoint 0 0 (Real.pi / 2)
        rw [show -(Real.pi / 2) + Real.pi * 1 = Real.pi / 2 by ring])

end FaceOneFiveTube

end FourManifoldQuotient
