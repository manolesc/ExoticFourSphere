import FourManifoldQuotient.CellHolonomy.SegmentPathMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Set unitInterval Metric

namespace FourManifoldQuotient

namespace SegmentPath

lemma exists_path_avoiding_zero (z w : ↥(ball (0 : ℂ) 1)) (hz : (z : ℂ) ≠ 0) (hw : (w : ℂ) ≠ 0) :
    ∃ ζ : Path z w, ∀ t, (ζ t : ℂ) ≠ 0 := by
  let T := Complex.exp '' {c : ℂ | c.re < 0}
  have hT : IsPathConnected T :=
    ((convex_halfSpace_re_lt 0).isPathConnected ⟨-1, by simp⟩).image Complex.continuous_exp
  have mem : ∀ v : ↥(ball (0 : ℂ) 1), (v : ℂ) ≠ 0 → (v : ℂ) ∈ T := by
    intro v hv
    refine ⟨Complex.log v, ?_, Complex.exp_log hv⟩
    show (Complex.log v).re < 0
    rw [Complex.log_re]
    have h1 : ‖(v : ℂ)‖ < 1 := mem_ball_zero_iff.mp v.2
    exact Real.log_neg (norm_pos_iff.mpr hv) h1
  have sub : ∀ c ∈ T, c ∈ ball (0 : ℂ) 1 ∧ c ≠ 0 := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨?_, Complex.exp_ne_zero c⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr hc
  have hj := hT.joinedIn _ (mem z hz) _ (mem w hw)
  refine ⟨{ toFun := fun t => ⟨hj.somePath t, (sub _ (hj.somePath_mem t)).1⟩
            continuous_toFun := hj.somePath.continuous.subtype_mk _
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp) }, fun t => (sub _ (hj.somePath_mem t)).2⟩

end SegmentPath

open SegmentPath in
theorem codimTwoHolonomyExtension_holds : CodimTwoHolonomyExtension := by
  intro B G _ _ H K U hU0 hin p q γ hp hq _
  obtain ⟨ζ, hζ⟩ := exists_path_avoiding_zero p.2 q.2 (hU0 p hp) (hU0 q hq)
  let η : Path (p.1, p.2) (q.1, q.2) :=
    { toFun := fun x => ((γ x).1, ζ x)
      continuous_toFun := (continuous_fst.comp γ.continuous).prodMk ζ.continuous
      source' := by simp
      target' := by simp }
  have e := toFun_mul_toFun_verticalPath_eq_of_fst_eq (convex_ball (0 : ℂ) 1) H γ η (fun _ => rfl)
  rw [toFun_verticalPath_self, toFun_verticalPath_self, mul_one, one_mul] at e
  rw [e]
  exact hin η hp hq (fun t => hζ t)

end FourManifoldQuotient
