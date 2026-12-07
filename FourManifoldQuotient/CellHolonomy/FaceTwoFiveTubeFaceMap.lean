import FourManifoldQuotient.CellHolonomy.PantsTables
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Complex Real

namespace FourManifoldQuotient
namespace FaceTwoFiveTube

noncomputable def faceMap : ℂ × Circle × ℝ → ℂ × ℂ :=
  fun p => (p.2.2 * p.2.1, -1 + p.2.2 * p.2.1 * p.1)

theorem arrangementForm_faceMap (p : ℂ × Circle × ℝ) (i : Fin 5) :
    arrangementForm i (faceMap p) = ![(p.2.2 * p.2.1 : ℂ), p.2.2 * p.2.1 * (p.1 + 1), p.2.2 * p.2.1 * (p.1 - 1),
      -2 + p.2.2 * p.2.1 * (p.1 + 1), -2 + p.2.2 * p.2.1 * (p.1 - 1)] i := by
  fin_cases i <;> simp [arrangementForm, faceMap] <;> ring

theorem norm_mul_add_lt_one (p : ℂ × Circle × ℝ) (hp : p ∈ pantsTube verticalTubeRadius) (e : ℂ) (he : ‖e‖ = 1) :
    ‖(p.2.2 * p.2.1 : ℂ) * (p.1 + e)‖ < 1 := by
  obtain ⟨_, _, h0, h1⟩ := hp
  have hr : ‖(p.2.2 : ℂ)‖ = p.2.2 := by simp [abs_of_pos h0]
  rw [norm_mul, norm_mul, hr, Circle.norm_coe, mul_one]
  have h2 : ‖p.1 + e‖ ≤ ‖p.1‖ + 1 := by rw [← he]; exact norm_add_le _ _
  have h3 : p.2.2 * (‖p.1‖ + 1) < 1 := by
    unfold verticalTubeRadius at h1; rw [lt_div_iff₀ (by positivity)] at h1; exact h1
  nlinarith

theorem faceMap_mem_arrangementComplement (p : ℂ × Circle × ℝ) (hp : p ∈ pantsTube verticalTubeRadius) : faceMap p ∈ arrangementComplement := by
  intro i
  rw [arrangementForm_faceMap]
  have hz : (p.2.2 * p.2.1 : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.2.2.1.ne') (Circle.coe_ne_zero _)
  have h1 : p.1 + 1 ≠ 0 := fun h => hp.2.1 (by linear_combination h)
  have h2 : p.1 - 1 ≠ 0 := fun h => hp.1 (by linear_combination h)
  have n1 := norm_mul_add_lt_one p hp 1 (by simp)
  have n2 := norm_mul_add_lt_one p hp (-1) (by simp)
  rw [← sub_eq_add_neg] at n2
  fin_cases i
  · exact hz
  · exact mul_ne_zero hz h1
  · exact mul_ne_zero hz h2
  · intro h
    change (-2 + (p.2.2 * p.2.1 : ℂ) * (p.1 + 1)) = 0 at h
    have : (p.2.2 * p.2.1 : ℂ) * (p.1 + 1) = 2 := by linear_combination h
    rw [this] at n1; norm_num at n1
  · intro h
    change (-2 + (p.2.2 * p.2.1 : ℂ) * (p.1 - 1)) = 0 at h
    have : (p.2.2 * p.2.1 : ℂ) * (p.1 - 1) = 2 := by linear_combination h
    rw [this] at n2; norm_num at n2

noncomputable def continuousFaceMap : C(↥(pantsTube verticalTubeRadius), ↥arrangementComplement) where
  toFun p := ⟨faceMap p.1, faceMap_mem_arrangementComplement p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold faceMap
    fun_prop

theorem continuousFaceMap_fst (p : ↥(pantsTube verticalTubeRadius)) : (continuousFaceMap p).1 = faceMap p.1 := rfl

noncomputable def tubePoint (w : ℂ) (θ : ℝ) : ℂ × Circle × ℝ := (w, Circle.exp θ, 1 / 10)

theorem tubePoint_mem_pantsTube (a b θ : ℝ) (h1 : ¬ (a = 1 ∧ b = 0)) (h2 : ¬ (a = -1 ∧ b = 0)) (h3 : |a| + |b| < 9) :
    tubePoint (a + b * I) θ ∈ pantsTube verticalTubeRadius := by
  refine ⟨?_, ?_, by norm_num [tubePoint], ?_⟩
  · intro h; apply h1
    have hr := congrArg re h; have hi := congrArg im h
    simp [tubePoint] at hr hi; exact ⟨hr, hi⟩
  · intro h; apply h2
    have hr := congrArg re h; have hi := congrArg im h
    simp [tubePoint] at hr hi; exact ⟨hr, hi⟩
  · have hn : ‖(a + b * I : ℂ)‖ ≤ |a| + |b| := by
      have := Complex.norm_le_abs_re_add_abs_im (a + b * I); simpa using this
    simp only [tubePoint, verticalTubeRadius]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

theorem continuousFaceMap_tubePoint_mem_chamberSlitSet_iff (C : Fin 12) (w : ℂ) (θ : ℝ) (h : tubePoint w θ ∈ pantsTube verticalTubeRadius) :
    continuousFaceMap ⟨tubePoint w θ, h⟩ ∈ chamberSlitSet C ↔ ∀ i, (chamberSignVector C i : ℂ) * ![(((1/10 : ℝ) : ℂ) * Circle.exp θ : ℂ),
      ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w + 1), ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w - 1),
      -2 + ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w + 1),
      -2 + ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w - 1)] i ∈ slitPlane := by
  simp only [chamberSlitSet, mem_ofPred_eq, continuousFaceMap_fst, arrangementForm_faceMap]; rfl

theorem continuousFaceMap_tubePoint_mem_imaginaryDirectionTube_iff (D : Fin 6) (w : ℂ) (θ : ℝ) (h : tubePoint w θ ∈ pantsTube verticalTubeRadius) :
    continuousFaceMap ⟨tubePoint w θ, h⟩ ∈ imaginaryDirectionTube D ↔ ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * (![(((1/10 : ℝ) : ℂ) * Circle.exp θ : ℂ),
      ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w + 1), ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w - 1),
      -2 + ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w + 1),
      -2 + ((1/10 : ℝ) : ℂ) * Circle.exp θ * (w - 1)] i).im := by
  simp only [imaginaryDirectionTube, mem_ofPred_eq, continuousFaceMap_fst, arrangementForm_faceMap]; rfl

noncomputable def tubePath (a b θ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) (hθ : Continuous θ)
    (h : ∀ t : unitInterval, tubePoint (a t + b t * I) (θ t) ∈ pantsTube verticalTubeRadius) (p q : ↥(pantsTube verticalTubeRadius))
    (hp : tubePoint (a 0 + b 0 * I) (θ 0) = p.1) (hq : tubePoint (a 1 + b 1 * I) (θ 1) = q.1) : Path p q where
  toFun t := ⟨tubePoint (a t + b t * I) (θ t), h t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold tubePoint
    have h1 : Continuous fun t : unitInterval => Circle.exp (θ t) :=
      Circle.exp.continuous.comp (hθ.comp continuous_subtype_val)
    fun_prop
  source' := Subtype.ext (by simpa using hp)
  target' := Subtype.ext (by simpa using hq)

theorem toFun_comap_tubePath_of_isStandardGauge {G : Type} [Group G] {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hH : IsStandardGauge H v)
    (C : Fin 12) (D D' : Fin 6) (a b θ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hθ : Continuous θ) (h : ∀ t : unitInterval, tubePoint (a t + b t * I) (θ t) ∈ pantsTube verticalTubeRadius)
    (p q : ↥(pantsTube verticalTubeRadius)) (hp : tubePoint (a 0 + b 0 * I) (θ 0) = p.1) (hq : tubePoint (a 1 + b 1 * I) (θ 1) = q.1)
    (hC : ∀ t : unitInterval, continuousFaceMap ⟨_, h t⟩ ∈ chamberSlitSet C) (hD : continuousFaceMap p ∈ imaginaryDirectionTube D) (hD' : continuousFaceMap q ∈ imaginaryDirectionTube D') :
    (H.comap continuousFaceMap).toFun (tubePath a b θ ha hb hθ h p q hp hq) = (v.evalWord (chamberDirectionWord C D))⁻¹ * v.evalWord (chamberDirectionWord C D') :=
  hH.toFun_eq_of_mem_chamberSlitSet C D D' _ hD hD' (fun t => hC t)

noncomputable def angleLift (θ : ℝ → ℝ) (hθ : Continuous θ) : C(unitInterval, ℝ) :=
  ⟨fun t => θ t, hθ.comp continuous_subtype_val⟩

theorem toFun_tubePath_of_forall_nonneg {G : Type} [Group G] {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ)
    (a b θ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hθ : Continuous θ) (h : ∀ t : unitInterval, tubePoint (a t + b t * I) (θ t) ∈ pantsTube verticalTubeRadius)
    (p q : ↥(pantsTube verticalTubeRadius)) (hp : tubePoint (a 0 + b 0 * I) (θ 0) = p.1) (hq : tubePoint (a 1 + b 1 * I) (θ 1) = q.1)
    (hup : ∀ t : unitInterval, 0 ≤ b t) :
    K.toFun (tubePath a b θ ha hb hθ h p q hp hq) = μ ^ angleTurns (angleLift θ hθ) :=
  hK.holonomy_eq_of_upperHalfPlane _ (angleLift θ hθ) (fun t => rfl) (fun t => by simpa [tubePoint, tubePath] using hup t)

theorem toFun_tubePath_of_forall_nonpos {G : Type} [Group G] {K : Holonomy ↥(pantsTube verticalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ)
    (a b θ : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hθ : Continuous θ) (h : ∀ t : unitInterval, tubePoint (a t + b t * I) (θ t) ∈ pantsTube verticalTubeRadius)
    (p q : ↥(pantsTube verticalTubeRadius)) (hp : tubePoint (a 0 + b 0 * I) (θ 0) = p.1) (hq : tubePoint (a 1 + b 1 * I) (θ 1) = q.1)
    (hlow : ∀ t : unitInterval, b t ≤ 0) :
    K.toFun (tubePath a b θ ha hb hθ h p q hp hq) =
      (lowerIntervalCorrection α β p.1.1)⁻¹ * lowerIntervalCorrection α β q.1.1 * μ ^ angleTurns (angleLift θ hθ) :=
  hK.holonomy_eq_of_lowerHalfPlane _ (angleLift θ hθ) (fun t => rfl) (fun t => by simpa [tubePoint, tubePath] using hlow t)

theorem angleTurns_angleLift_const (c : ℝ) : angleTurns (angleLift (fun _ => c) continuous_const) = 0 := by
  simp [angleTurns, angleLift]

end FaceTwoFiveTube
end FourManifoldQuotient
