import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeSmallChains
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeBoundaryLocalization
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HemisphereWeakHomotopyEquiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace SphereBandRetraction

open Hemisphere

variable (n : ℕ)

variable {n}

lemma abs_apply_last_le_one (x : unitSphere (n + 1)) : |x.1 (Fin.last (n + 1))| ≤ 1 := by
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h2 : x.1 (Fin.last (n + 1)) ^ 2 ≤ ‖x.1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => x.1 i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  rw [h1, one_pow] at h2
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [h2])

def updateLast (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) (c : ℝ) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last (n + 1)) c)

@[simp] lemma updateLast_apply_last (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) (c : ℝ) :
    updateLast x c (Fin.last (n + 1)) = c := by
  simp [updateLast]

lemma updateLast_apply_castSucc (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) (c : ℝ) (j : Fin (n + 1)) :
    updateLast x c (Fin.castSucc j) = x (Fin.castSucc j) := by
  simp [updateLast]

lemma updateLast_self (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    updateLast x (x (Fin.last (n + 1))) = x := by
  ext i; simp [updateLast]

lemma continuous_updateLast :
    Continuous fun p : EuclideanSpace ℝ (Fin (n + 1 + 1)) × ℝ => updateLast p.1 p.2 := by
  unfold updateLast
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  by_cases hi : i = Fin.last (n + 1)
  · subst hi; simpa using continuous_snd
  · simp only [Function.update_of_ne hi]
    exact (PiLp.continuous_apply 2 _ i).comp continuous_fst

lemma norm_sq_updateLast (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) (c : ℝ) :
    ‖updateLast x c‖ ^ 2 = ‖x‖ ^ 2 - x (Fin.last (n + 1)) ^ 2 + c ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_castSucc (f := fun i => x i ^ 2)] at h
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (f := fun i => updateLast x c i ^ 2), h]
  simp only [updateLast_apply_last, updateLast_apply_castSucc]
  ring

lemma norm_sq_updateLast_of_mem_sphere (x : unitSphere (n + 1)) (c : ℝ) :
    ‖updateLast x.1 c‖ ^ 2 = 1 - x.1 (Fin.last (n + 1)) ^ 2 + c ^ 2 := by
  rw [norm_sq_updateLast]
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [h1, one_pow]

def normalize (v : EuclideanSpace ℝ (Fin (n + 1 + 1))) : EuclideanSpace ℝ (Fin (n + 1 + 1)) := ‖v‖⁻¹ • v

lemma norm_normalize {v : EuclideanSpace ℝ (Fin (n + 1 + 1))} (hv : v ≠ 0) : ‖normalize v‖ = 1 :=
  norm_smul_inv_norm hv

lemma normalize_apply_eq_inv_norm_mul (v : EuclideanSpace ℝ (Fin (n + 1 + 1))) (i : Fin (n + 1 + 1)) :
    normalize v i = ‖v‖⁻¹ * v i := by
  simp [normalize]

lemma normalize_of_norm_eq_one {v : EuclideanSpace ℝ (Fin (n + 1 + 1))} (hv : ‖v‖ = 1) : normalize v = v := by
  simp [normalize, hv]

lemma continuousOn_normalize : ContinuousOn (normalize (n := n)) {0}ᶜ := by
  intro v hv
  have hv' : v ≠ 0 := hv
  exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv')).smul
    continuousAt_id).continuousWithinAt

def meridianPoint (x : unitSphere (n + 1)) (c : ℝ) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  normalize (updateLast x.1 c)

lemma sq_apply_last_le_one (x : unitSphere (n + 1)) : x.1 (Fin.last (n + 1)) ^ 2 ≤ 1 := by
  have := abs_apply_last_le_one (n := n) x
  rw [← sq_abs]; nlinarith [abs_nonneg (x.1 (Fin.last (n + 1)))]

lemma updateLast_ne_zero {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) : updateLast x.1 c ≠ 0 := by
  intro h0
  have := norm_sq_updateLast_of_mem_sphere (n := n) x c
  rw [h0, norm_zero, zero_pow two_ne_zero] at this
  have h1 := sq_apply_last_le_one (n := n) x
  rcases h with h | h
  · nlinarith [sq_nonneg c]
  · have hc : 0 < c ^ 2 := by positivity
    nlinarith

lemma norm_meridianPoint {x : unitSphere (n + 1)} {c : ℝ} (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) :
    ‖meridianPoint x c‖ = 1 :=
  norm_normalize (updateLast_ne_zero h)

lemma meridianPoint_mem_sphere {x : unitSphere (n + 1)} {c : ℝ} (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) :
    meridianPoint x c ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]; exact norm_meridianPoint h

lemma meridianPoint_apply_last (x : unitSphere (n + 1)) (c : ℝ) :
    meridianPoint x c (Fin.last (n + 1)) = ‖updateLast x.1 c‖⁻¹ * c := by
  rw [meridianPoint, normalize_apply_eq_inv_norm_mul, updateLast_apply_last]

@[simp] lemma meridianPoint_self (x : unitSphere (n + 1)) : meridianPoint x (x.1 (Fin.last (n + 1))) = x.1 := by
  rw [meridianPoint, updateLast_self, normalize_of_norm_eq_one]
  exact mem_sphere_zero_iff_norm.mp x.2

lemma meridianPoint_last_nonneg_iff {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) :
    0 ≤ meridianPoint x c (Fin.last (n + 1)) ↔ 0 ≤ c := by
  rw [meridianPoint_apply_last]
  have hpos : 0 < ‖updateLast x.1 c‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (updateLast_ne_zero h))
  exact mul_nonneg_iff_of_pos_left hpos

lemma meridianPoint_last_nonpos_iff {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) :
    meridianPoint x c (Fin.last (n + 1)) ≤ 0 ↔ c ≤ 0 := by
  rw [meridianPoint_apply_last]
  have hpos : 0 < ‖updateLast x.1 c‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (updateLast_ne_zero h))
  constructor
  · intro hle
    by_contra hc
    have hc' : 0 < c := lt_of_not_ge hc
    linarith [mul_pos hpos hc']
  · intro hc; exact mul_nonpos_of_nonneg_of_nonpos hpos.le hc

lemma meridianPoint_last_eq_zero_iff {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) :
    meridianPoint x c (Fin.last (n + 1)) = 0 ↔ c = 0 := by
  rw [meridianPoint_apply_last]
  have hne : ‖updateLast x.1 c‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (updateLast_ne_zero h))
  simp [hne]

lemma sq_meridianPoint_last_le {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) (hc : c ^ 2 ≤ x.1 (Fin.last (n + 1)) ^ 2) :
    meridianPoint x c (Fin.last (n + 1)) ^ 2 ≤ x.1 (Fin.last (n + 1)) ^ 2 := by
  rw [meridianPoint_apply_last, mul_pow, inv_pow, norm_sq_updateLast_of_mem_sphere]
  have hd : 0 < 1 - x.1 (Fin.last (n + 1)) ^ 2 + c ^ 2 := by
    have := norm_sq_updateLast_of_mem_sphere (n := n) x c
    rw [← this]; exact pow_pos (norm_pos_iff.mpr (updateLast_ne_zero h)) 2
  rw [inv_mul_le_iff₀ hd]
  have h1 := sq_apply_last_le_one (n := n) x
  nlinarith

lemma abs_meridianPoint_last_le {x : unitSphere (n + 1)} {c : ℝ}
    (h : x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c ≠ 0) (hc : |c| ≤ |x.1 (Fin.last (n + 1))|) :
    |meridianPoint x c (Fin.last (n + 1))| ≤ |x.1 (Fin.last (n + 1))| :=
  sq_le_sq.mp (sq_meridianPoint_last_le h (sq_le_sq.mpr hc))

lemma continuousOn_meridianPoint :
    ContinuousOn (fun p : unitSphere (n + 1) × ℝ => meridianPoint p.1 p.2)
      {p | p.1.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ p.2 ≠ 0} := by
  refine continuousOn_normalize.comp
    (continuous_updateLast.comp (continuous_subtype_val.fst'.prodMk continuous_snd)).continuousOn
    fun p hp => ?_
  exact updateLast_ne_zero hp

section

variable (A B : Set (unitSphere (n + 1))) (hAB : A ⊆ B)
  (c : I × (unitSphere (n + 1)) → ℝ) (hc : Continuous c)
  (hgood : ∀ (t : I) (x : unitSphere (n + 1)), x ∈ B → x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ c (t, x) ≠ 0)

def meridianSpherePoint (t : I) (x : ↥B) : unitSphere (n + 1) :=
  ⟨meridianPoint x.1 (c (t, x.1)), meridianPoint_mem_sphere (hgood t x.1 x.2)⟩

@[simp] lemma meridianSpherePoint_coe (t : I) (x : ↥B) : (meridianSpherePoint B c hgood t x).1 = meridianPoint x.1 (c (t, x.1)) := rfl

include hc in
lemma continuous_meridianSpherePoint : Continuous fun p : I × ↥B => meridianSpherePoint B c hgood p.1 p.2 := by
  have hf : Continuous fun p : I × ↥B => ((p.2 : unitSphere (n + 1)), c (p.1, p.2)) :=
    continuous_subtype_val.snd'.prodMk (hc.comp (continuous_fst.prodMk continuous_subtype_val.snd'))
  have hmem : ∀ p : I × ↥B,
      ((p.2 : unitSphere (n + 1)), c (p.1, p.2)) ∈ {q : (unitSphere (n + 1)) × ℝ |
        q.1.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ q.2 ≠ 0} :=
    fun p => hgood p.1 p.2 p.2.2
  have h2 := continuousOn_meridianPoint.comp_continuous hf hmem
  rw [Function.comp_def] at h2
  exact h2.subtype_mk _

variable (hstay : ∀ (t : I) (x : ↥B), meridianSpherePoint B c hgood t x ∈ B)
  (h1 : ∀ x : unitSphere (n + 1), x ∈ B → c (1, x) = x.1 (Fin.last (n + 1)))
  (h0 : ∀ x : ↥B, meridianSpherePoint B c hgood 0 x ∈ A)
  (hfix : ∀ (t : I) (x : unitSphere (n + 1)), x ∈ A → c (t, x) = x.1 (Fin.last (n + 1)))

def meridianRetraction : C(↥B, ↥A) where
  toFun x := ⟨meridianSpherePoint B c hgood 0 x, h0 x⟩
  continuous_toFun :=
    ((continuous_meridianSpherePoint B c hc hgood).comp (continuous_const.prodMk continuous_id)).subtype_mk _

def meridianHomotopy :
    ContinuousMap.Homotopy
      ((⟨Set.inclusion hAB, continuous_inclusion hAB⟩ : C(↥A, ↥B)).comp
        (meridianRetraction A B c hc hgood h0))
      (ContinuousMap.id ↥B) where
  toFun p := ⟨meridianSpherePoint B c hgood p.1 p.2, hstay p.1 p.2⟩
  continuous_toFun := (continuous_meridianSpherePoint B c hc hgood).subtype_mk _
  map_zero_left x := rfl
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    change meridianPoint x.1 (c (1, x.1)) = x.1.1
    rw [h1 x.1 x.2, meridianPoint_self]

include hfix in
lemma meridianRetraction_comp_inclusion :
    (meridianRetraction A B c hc hgood h0).comp ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ =
      ContinuousMap.id ↥A := by
  ext x : 1
  apply Subtype.ext; apply Subtype.ext
  change meridianPoint (Set.inclusion hAB x).1 (c (0, (Set.inclusion hAB x).1)) = x.1.1
  rw [Set.coe_inclusion, hfix 0 x.1 x.2, meridianPoint_self]

def meridianHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥A ↥B where
  toFun := ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  invFun := meridianRetraction A B c hc hgood h0
  left_inv := by
    rw [meridianRetraction_comp_inclusion A B hAB c hc hgood h0 hfix]
  right_inv := ⟨meridianHomotopy A B hAB c hc hgood hstay h1 h0⟩

@[simp] lemma meridianHomotopyEquiv_apply_coe (a : ↥A) :
    ((meridianHomotopyEquiv A B hAB c hc hgood hstay h1 h0 hfix) a : unitSphere (n + 1)) = a := rfl

end

section

variable (n)

def openLowerBand : Set (unitSphere (n + 1)) := {x | x.1 (Fin.last (n + 1)) < 1 / 2}
def openUpperBand : Set (unitSphere (n + 1)) := {x | -(1 / 2) < x.1 (Fin.last (n + 1))}

variable {n}

@[simp] lemma mem_openLowerBand {x : unitSphere (n + 1)} :
    x ∈ openLowerBand n ↔ x.1 (Fin.last (n + 1)) < 1 / 2 := Iff.rfl
@[simp] lemma mem_openUpperBand {x : unitSphere (n + 1)} :
    x ∈ openUpperBand n ↔ -(1 / 2) < x.1 (Fin.last (n + 1)) := Iff.rfl

lemma isOpen_openLowerBand : IsOpen (openLowerBand n) := isOpen_lt continuous_lastCoord continuous_const
lemma isOpen_openUpperBand : IsOpen (openUpperBand n) := isOpen_lt continuous_const continuous_lastCoord
lemma openLowerBand_union_openUpperBand : openLowerBand n ∪ openUpperBand n = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : x.1 (Fin.last (n + 1)) < 1 / 2
  · exact Or.inl h
  · right; rw [mem_openUpperBand]; linarith [not_lt.mp h]
lemma closedLower_subset_openLowerBand : closedLower n ⊆ openLowerBand n := fun x hx => by
  rw [mem_openLowerBand]; linarith [mem_closedLower.mp hx]
lemma closedUpper_subset_openUpperBand : closedUpper n ⊆ openUpperBand n := fun x hx => by
  rw [mem_openUpperBand]; linarith [mem_closedUpper.mp hx]
lemma equator_subset_openLowerBand_inter_openUpperBand : equator n ⊆ openLowerBand n ∩ openUpperBand n := fun x hx => by
  rw [mem_equator] at hx
  exact ⟨by rw [mem_openLowerBand, hx]; norm_num, by rw [mem_openUpperBand, hx]; norm_num⟩

lemma coe_unitInterval_le_one (t : I) : (t : ℝ) ≤ 1 := t.2.2
lemma coe_unitInterval_nonneg (t : I) : 0 ≤ (t : ℝ) := t.2.1

def upperBandSlideHeight (p : I × (unitSphere (n + 1))) : ℝ :=
  max (p.2.1 (Fin.last (n + 1))) ((p.1 : ℝ) * p.2.1 (Fin.last (n + 1)))

lemma continuous_upperBandSlideHeight : Continuous (upperBandSlideHeight (n := n)) :=
  (continuous_lastCoord.comp continuous_snd).max
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_lastCoord.comp continuous_snd))

lemma sq_last_lt_one_or_upperBandSlideHeight_ne_zero (t : I) (x : unitSphere (n + 1)) (hx : x ∈ openUpperBand n) :
    x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ upperBandSlideHeight (t, x) ≠ 0 := by
  by_cases hp : 0 < x.1 (Fin.last (n + 1))
  · exact Or.inr (ne_of_gt (lt_of_lt_of_le hp (le_max_left _ _)))
  · left; rw [mem_openUpperBand] at hx; nlinarith [not_lt.mp hp]

lemma upperBandSlideHeight_of_nonneg (t : I) {x : unitSphere (n + 1)} (hx : 0 ≤ x.1 (Fin.last (n + 1))) :
    upperBandSlideHeight (t, x) = x.1 (Fin.last (n + 1)) :=
  max_eq_left (mul_le_of_le_one_left hx (coe_unitInterval_le_one t))

lemma upperBandSlideHeight_of_nonpos (t : I) {x : unitSphere (n + 1)} (hx : x.1 (Fin.last (n + 1)) ≤ 0) :
    upperBandSlideHeight (t, x) = (t : ℝ) * x.1 (Fin.last (n + 1)) := by
  refine max_eq_right ?_
  nlinarith [coe_unitInterval_le_one t, coe_unitInterval_nonneg t]

lemma meridianSpherePoint_mem_openUpperBand (t : I) (x : ↥(openUpperBand n)) : meridianSpherePoint (openUpperBand n) upperBandSlideHeight sq_last_lt_one_or_upperBandSlideHeight_ne_zero t x ∈ openUpperBand n := by
  rw [mem_openUpperBand, meridianSpherePoint_coe]
  by_cases hx : 0 ≤ x.1.1 (Fin.last (n + 1))
  · have : 0 ≤ meridianPoint x.1 (upperBandSlideHeight (t, x.1)) (Fin.last (n + 1)) :=
      (meridianPoint_last_nonneg_iff (sq_last_lt_one_or_upperBandSlideHeight_ne_zero t x.1 x.2)).mpr (by rw [upperBandSlideHeight_of_nonneg t hx]; exact hx)
    linarith
  · have hx' : x.1.1 (Fin.last (n + 1)) < 0 := lt_of_not_ge hx
    have hc : |upperBandSlideHeight (t, x.1)| ≤ |x.1.1 (Fin.last (n + 1))| := by
      rw [upperBandSlideHeight_of_nonpos t hx'.le, abs_mul, abs_of_nonneg (coe_unitInterval_nonneg t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (coe_unitInterval_le_one t)
    have h1 := abs_meridianPoint_last_le (sq_last_lt_one_or_upperBandSlideHeight_ne_zero t x.1 x.2) hc
    have h2 : |x.1.1 (Fin.last (n + 1))| < 1 / 2 := by
      rw [abs_of_neg hx']; have := mem_openUpperBand.mp x.2; linarith
    have h3 := neg_abs_le (meridianPoint x.1 (upperBandSlideHeight (t, x.1)) (Fin.last (n + 1)))
    linarith

lemma upperBandSlideHeight_one (x : unitSphere (n + 1)) (_ : x ∈ openUpperBand n) :
    upperBandSlideHeight (1, x) = x.1 (Fin.last (n + 1)) := by simp [upperBandSlideHeight]

lemma meridianSpherePoint_zero_mem_closedUpper (x : ↥(openUpperBand n)) : meridianSpherePoint (openUpperBand n) upperBandSlideHeight sq_last_lt_one_or_upperBandSlideHeight_ne_zero 0 x ∈ closedUpper n := by
  rw [mem_closedUpper, meridianSpherePoint_coe, meridianPoint_last_nonneg_iff (sq_last_lt_one_or_upperBandSlideHeight_ne_zero 0 x.1 x.2)]
  simp [upperBandSlideHeight]

lemma upperBandSlideHeight_eq_of_mem_closedUpper (t : I) (x : unitSphere (n + 1)) (hx : x ∈ closedUpper n) :
    upperBandSlideHeight (t, x) = x.1 (Fin.last (n + 1)) := upperBandSlideHeight_of_nonneg t (mem_closedUpper.mp hx)

def closedUpperHomotopyEquivOpenUpperBand : ContinuousMap.HomotopyEquiv ↥(closedUpper n) ↥(openUpperBand n) :=
  meridianHomotopyEquiv (closedUpper n) (openUpperBand n) closedUpper_subset_openUpperBand upperBandSlideHeight continuous_upperBandSlideHeight sq_last_lt_one_or_upperBandSlideHeight_ne_zero meridianSpherePoint_mem_openUpperBand upperBandSlideHeight_one
    meridianSpherePoint_zero_mem_closedUpper upperBandSlideHeight_eq_of_mem_closedUpper

@[simp] lemma closedUpperHomotopyEquivOpenUpperBand_apply_coe (a : closedUpper n) :
    ((closedUpperHomotopyEquivOpenUpperBand a : openUpperBand n) : unitSphere (n + 1)) = a := rfl

def lowerBandSlideHeight (p : I × (unitSphere (n + 1))) : ℝ :=
  min (p.2.1 (Fin.last (n + 1))) ((p.1 : ℝ) * p.2.1 (Fin.last (n + 1)))

lemma continuous_lowerBandSlideHeight : Continuous (lowerBandSlideHeight (n := n)) :=
  (continuous_lastCoord.comp continuous_snd).min
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_lastCoord.comp continuous_snd))

lemma sq_lt_one_or_lowerBandSlideHeight_ne_zero (t : I) (x : unitSphere (n + 1)) (hx : x ∈ openLowerBand n) :
    x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ lowerBandSlideHeight (t, x) ≠ 0 := by
  by_cases hn : x.1 (Fin.last (n + 1)) < 0
  · exact Or.inr (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) hn))
  · left; rw [mem_openLowerBand] at hx; nlinarith [not_lt.mp hn]

lemma lowerBandSlideHeight_of_nonpos (t : I) {x : unitSphere (n + 1)} (hx : x.1 (Fin.last (n + 1)) ≤ 0) :
    lowerBandSlideHeight (t, x) = x.1 (Fin.last (n + 1)) := by
  refine min_eq_left ?_
  nlinarith [coe_unitInterval_le_one t, coe_unitInterval_nonneg t]

lemma lowerBandSlideHeight_of_nonneg (t : I) {x : unitSphere (n + 1)} (hx : 0 ≤ x.1 (Fin.last (n + 1))) :
    lowerBandSlideHeight (t, x) = (t : ℝ) * x.1 (Fin.last (n + 1)) :=
  min_eq_right (mul_le_of_le_one_left hx (coe_unitInterval_le_one t))

lemma meridianSpherePoint_mem_openLowerBand (t : I) (x : ↥(openLowerBand n)) : meridianSpherePoint (openLowerBand n) lowerBandSlideHeight sq_lt_one_or_lowerBandSlideHeight_ne_zero t x ∈ openLowerBand n := by
  rw [mem_openLowerBand, meridianSpherePoint_coe]
  by_cases hx : x.1.1 (Fin.last (n + 1)) ≤ 0
  · have : meridianPoint x.1 (lowerBandSlideHeight (t, x.1)) (Fin.last (n + 1)) ≤ 0 :=
      (meridianPoint_last_nonpos_iff (sq_lt_one_or_lowerBandSlideHeight_ne_zero t x.1 x.2)).mpr (by rw [lowerBandSlideHeight_of_nonpos t hx]; exact hx)
    linarith
  · have hx' : 0 < x.1.1 (Fin.last (n + 1)) := lt_of_not_ge hx
    have hc : |lowerBandSlideHeight (t, x.1)| ≤ |x.1.1 (Fin.last (n + 1))| := by
      rw [lowerBandSlideHeight_of_nonneg t hx'.le, abs_mul, abs_of_nonneg (coe_unitInterval_nonneg t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (coe_unitInterval_le_one t)
    have h1 := abs_meridianPoint_last_le (sq_lt_one_or_lowerBandSlideHeight_ne_zero t x.1 x.2) hc
    have h2 : |x.1.1 (Fin.last (n + 1))| < 1 / 2 := by
      rw [abs_of_pos hx']; exact mem_openLowerBand.mp x.2
    have h3 := le_abs_self (meridianPoint x.1 (lowerBandSlideHeight (t, x.1)) (Fin.last (n + 1)))
    linarith

lemma lowerBandSlideHeight_one (x : unitSphere (n + 1)) (_ : x ∈ openLowerBand n) :
    lowerBandSlideHeight (1, x) = x.1 (Fin.last (n + 1)) := by simp [lowerBandSlideHeight]

lemma meridianSpherePoint_zero_mem_closedLower (x : ↥(openLowerBand n)) : meridianSpherePoint (openLowerBand n) lowerBandSlideHeight sq_lt_one_or_lowerBandSlideHeight_ne_zero 0 x ∈ closedLower n := by
  rw [mem_closedLower, meridianSpherePoint_coe, meridianPoint_last_nonpos_iff (sq_lt_one_or_lowerBandSlideHeight_ne_zero 0 x.1 x.2)]
  simp [lowerBandSlideHeight]

lemma lowerBandSlideHeight_eq_of_mem_closedLower (t : I) (x : unitSphere (n + 1)) (hx : x ∈ closedLower n) :
    lowerBandSlideHeight (t, x) = x.1 (Fin.last (n + 1)) := lowerBandSlideHeight_of_nonpos t (mem_closedLower.mp hx)

def closedLowerHomotopyEquivOpenLowerBand : ContinuousMap.HomotopyEquiv ↥(closedLower n) ↥(openLowerBand n) :=
  meridianHomotopyEquiv (closedLower n) (openLowerBand n) closedLower_subset_openLowerBand lowerBandSlideHeight continuous_lowerBandSlideHeight sq_lt_one_or_lowerBandSlideHeight_ne_zero meridianSpherePoint_mem_openLowerBand lowerBandSlideHeight_one
    meridianSpherePoint_zero_mem_closedLower lowerBandSlideHeight_eq_of_mem_closedLower

@[simp] lemma closedLowerHomotopyEquivOpenLowerBand_apply_coe (a : closedLower n) :
    ((closedLowerHomotopyEquivOpenLowerBand a : openLowerBand n) : unitSphere (n + 1)) = a := rfl

def middleBandSlideHeight (p : I × (unitSphere (n + 1))) : ℝ := (p.1 : ℝ) * p.2.1 (Fin.last (n + 1))

lemma continuous_middleBandSlideHeight : Continuous (middleBandSlideHeight (n := n)) :=
  (continuous_subtype_val.comp continuous_fst).mul (continuous_lastCoord.comp continuous_snd)

lemma abs_lt_half_of_mem_inter {x : unitSphere (n + 1)} (hx : x ∈ openLowerBand n ∩ openUpperBand n) :
    |x.1 (Fin.last (n + 1))| < 1 / 2 :=
  abs_lt.mpr ⟨mem_openUpperBand.mp hx.2, mem_openLowerBand.mp hx.1⟩

lemma sq_lt_one_or_middleBandSlideHeight_ne_zero (t : I) (x : unitSphere (n + 1)) (hx : x ∈ openLowerBand n ∩ openUpperBand n) :
    x.1 (Fin.last (n + 1)) ^ 2 < 1 ∨ middleBandSlideHeight (t, x) ≠ 0 := by
  left
  have := abs_lt_half_of_mem_inter hx
  rw [← sq_abs]; nlinarith [abs_nonneg (x.1 (Fin.last (n + 1)))]

lemma meridianSpherePoint_mem_middleBand (t : I) (x : ↥(openLowerBand n ∩ openUpperBand n)) :
    meridianSpherePoint (openLowerBand n ∩ openUpperBand n) middleBandSlideHeight sq_lt_one_or_middleBandSlideHeight_ne_zero t x ∈ openLowerBand n ∩ openUpperBand n := by
  have hc : |middleBandSlideHeight (t, x.1)| ≤ |x.1.1 (Fin.last (n + 1))| := by
    rw [middleBandSlideHeight, abs_mul, abs_of_nonneg (coe_unitInterval_nonneg t)]
    exact mul_le_of_le_one_left (abs_nonneg _) (coe_unitInterval_le_one t)
  have h1 := abs_meridianPoint_last_le (sq_lt_one_or_middleBandSlideHeight_ne_zero t x.1 x.2) hc
  have h2 := abs_lt_half_of_mem_inter (n := n) x.2
  have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
  exact ⟨h3.2, h3.1⟩

lemma middleBandSlideHeight_one (x : unitSphere (n + 1)) (_ : x ∈ openLowerBand n ∩ openUpperBand n) :
    middleBandSlideHeight (1, x) = x.1 (Fin.last (n + 1)) := by simp [middleBandSlideHeight]

lemma meridianSpherePoint_zero_mem_equator (x : ↥(openLowerBand n ∩ openUpperBand n)) :
    meridianSpherePoint (openLowerBand n ∩ openUpperBand n) middleBandSlideHeight sq_lt_one_or_middleBandSlideHeight_ne_zero 0 x ∈ equator n := by
  rw [mem_equator, meridianSpherePoint_coe, meridianPoint_last_eq_zero_iff (sq_lt_one_or_middleBandSlideHeight_ne_zero 0 x.1 x.2)]
  simp [middleBandSlideHeight]

lemma middleBandSlideHeight_eq_of_mem_equator (t : I) (x : unitSphere (n + 1)) (hx : x ∈ equator n) :
    middleBandSlideHeight (t, x) = x.1 (Fin.last (n + 1)) := by
  rw [mem_equator] at hx; simp [middleBandSlideHeight, hx]

def equatorHomotopyEquivMiddleBand : ContinuousMap.HomotopyEquiv ↥(equator n) ↥(openLowerBand n ∩ openUpperBand n) :=
  meridianHomotopyEquiv (equator n) (openLowerBand n ∩ openUpperBand n) equator_subset_openLowerBand_inter_openUpperBand middleBandSlideHeight continuous_middleBandSlideHeight sq_lt_one_or_middleBandSlideHeight_ne_zero
    meridianSpherePoint_mem_middleBand middleBandSlideHeight_one meridianSpherePoint_zero_mem_equator middleBandSlideHeight_eq_of_mem_equator

@[simp] lemma equatorHomotopyEquivMiddleBand_apply_coe (a : equator n) :
    ((equatorHomotopyEquivMiddleBand a : ↥(openLowerBand n ∩ openUpperBand n)) : unitSphere (n + 1)) = a := rfl

end

end SphereBandRetraction

namespace SphereBandRetraction

open Hemisphere

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C) (n : ℕ)

abbrev equatorInClosedUpper : Set ↥(closedUpper n) := Subtype.val ⁻¹' equator n

abbrev equatorToClosedUpper : TopCat.of ↥(equatorInClosedUpper n) ⟶ TopCat.of ↥(closedUpper n) := subspaceInclusion (TopCat.of ↥(closedUpper n)) (equatorInClosedUpper n)

abbrev closedLowerToSphere : TopCat.of ↥(closedLower n) ⟶ TopCat.of (unitSphere (n + 1)) :=
  subspaceInclusion (TopCat.of (unitSphere (n + 1))) (closedLower n)

lemma mapsTo_val_equatorInClosedUpper_closedLower :
    MapsTo (Subtype.val : ↥(closedUpper n) → unitSphere (n + 1)) (equatorInClosedUpper n) (closedLower n) :=
  fun _ ha => equator_subset_closedLower ha

abbrev closedUpperInclusion : C(↥(closedUpper n), unitSphere (n + 1)) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev relativeHemisphereMap (k : ℕ) :
    relativeSingularHomology C R (equatorToClosedUpper n) k ⟶ relativeSingularHomology C R (closedLowerToSphere n) k :=
  relativeSingularHomologyMapOfMapsTo C R (closedUpperInclusion n) (mapsTo_val_equatorInClosedUpper_closedLower n) k

abbrev closedUpperToOpenUpperBand : TopCat.of ↥(closedUpper n) ⟶ TopCat.of ↥(openUpperBand n) :=
  subspaceInclusionOfSubset (X := TopCat.of (unitSphere (n + 1))) closedUpper_subset_openUpperBand

def equatorInClosedUpperHomotopyEquivMiddleBand : ContinuousMap.HomotopyEquiv ↥(equatorInClosedUpper n) ↥(openLowerBand n ∩ openUpperBand n) :=
  (preimageValHomeomorph (equator_subset_closedUpper (n := n))).toHomotopyEquiv.trans equatorHomotopyEquivMiddleBand

abbrev equatorInClosedUpperToMiddleBand : TopCat.of ↥(equatorInClosedUpper n) ⟶ TopCat.of ↥(openLowerBand n ∩ openUpperBand n) :=
  TopCat.ofHom (equatorInClosedUpperHomotopyEquivMiddleBand n).toFun

lemma equatorInClosedUpperToMiddleBand_apply_coe (a : equatorInClosedUpper n) :
    ((equatorInClosedUpperToMiddleBand n a : ↥(openLowerBand n ∩ openUpperBand n)) : unitSphere (n + 1)) = a.1.1 :=
  rfl

lemma equatorToClosedUpper_comp_closedUpperToOpenUpperBand :
    equatorToClosedUpper n ≫ closedUpperToOpenUpperBand n =
      equatorInClosedUpperToMiddleBand n ≫ interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n) := rfl

lemma isIso_singularHomologyMap_closedUpperToOpenUpperBand (k : ℕ) : IsIso (singularHomologyMap C R (closedUpperToOpenUpperBand n) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R closedUpper_subset_openUpperBand closedUpperHomotopyEquivOpenUpperBand (fun _ => rfl) k

lemma isIso_singularHomologyMap_equatorInClosedUpperToMiddleBand (k : ℕ) : IsIso (singularHomologyMap C R (equatorInClosedUpperToMiddleBand n) k) := by
  rw [← singularHomologyIsoOfHomotopyEquiv_hom]; infer_instance

lemma isIso_relativeSingularHomologyMap_closedUpper_openUpperBand (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R (equatorToClosedUpper n)
      (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
      (equatorInClosedUpperToMiddleBand n) (closedUpperToOpenUpperBand n) (equatorToClosedUpper_comp_closedUpperToOpenUpperBand n) k) :=
  isIso_relativeSingularHomologyMap C R (equatorToClosedUpper n)
    (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n)) (equatorInClosedUpperToMiddleBand n)
    (closedUpperToOpenUpperBand n) (equatorToClosedUpper_comp_closedUpperToOpenUpperBand n) (subspaceInclusion_injective _ _) (interInclusionRight_injective _ _ _)
    (fun k => by
      have h := isIso_singularHomologyMap_equatorInClosedUpperToMiddleBand C R n k
      rwa [singularHomologyMap_eq_homologyMap] at h)
    (fun k => by
      have h := isIso_singularHomologyMap_closedUpperToOpenUpperBand C R n k
      rwa [singularHomologyMap_eq_homologyMap] at h) k

lemma isIso_relativeSingularHomologyMap_excision (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
      (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openLowerBand n))
      (subspaceInclusionOfSubset (Set.inter_subset_left : openLowerBand n ∩ openUpperBand n ⊆ openLowerBand n))
      (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openUpperBand n)) rfl k) := by
  rw [← excisionIso_hom C R (TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n)
    isOpen_openLowerBand isOpen_openUpperBand openLowerBand_union_openUpperBand k]
  infer_instance

lemma isIso_relativeSingularHomologyMapOfSubset_closedLower (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfSubset C R (TopCat.of (unitSphere (n + 1))) (closedLower_subset_openLowerBand (n := n)) k) := by
  rw [← relativeSingularHomologyIsoOfSubset_hom C R (TopCat.of (unitSphere (n + 1))) closedLower_subset_openLowerBand (fun k =>
    isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R closedLower_subset_openLowerBand closedLowerHomotopyEquivOpenLowerBand
      (fun _ => rfl) k) k]
  infer_instance

lemma relativeHemisphereMap_comp (k : ℕ) :
    relativeHemisphereMap C R n k ≫
        relativeSingularHomologyMapOfSubset C R (TopCat.of (unitSphere (n + 1))) (closedLower_subset_openLowerBand (n := n)) k =
      relativeSingularHomologyMap C R (equatorToClosedUpper n) (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
          (equatorInClosedUpperToMiddleBand n) (closedUpperToOpenUpperBand n) (equatorToClosedUpper_comp_closedUpperToOpenUpperBand n) k ≫
        relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
          (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openLowerBand n))
          (subspaceInclusionOfSubset (Set.inter_subset_left : openLowerBand n ∩ openUpperBand n ⊆ openLowerBand n))
          (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openUpperBand n)) rfl k := by
  rw [relativeSingularHomologyMap_comp C R _ _ (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openLowerBand n))
      _ _ _ _ _ _ rfl k,
    relativeSingularHomologyMap_comp C R _ _ (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openLowerBand n))
      _ _ _ _ _ _ rfl k]
  exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k

theorem isIso_relativeHemisphereMap (k : ℕ) : IsIso (relativeHemisphereMap C R n k) := by
  haveI := isIso_relativeSingularHomologyMap_closedUpper_openUpperBand C R n k
  haveI := isIso_relativeSingularHomologyMap_excision C R n k
  haveI := isIso_relativeSingularHomologyMapOfSubset_closedLower C R n k
  have h := relativeHemisphereMap_comp C R n k
  have : relativeHemisphereMap C R n k =
      (relativeSingularHomologyMap C R (equatorToClosedUpper n)
          (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
          (equatorInClosedUpperToMiddleBand n) (closedUpperToOpenUpperBand n) (equatorToClosedUpper_comp_closedUpperToOpenUpperBand n) k ≫
        relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of (unitSphere (n + 1))) (openLowerBand n) (openUpperBand n))
          (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openLowerBand n))
          (subspaceInclusionOfSubset (Set.inter_subset_left : openLowerBand n ∩ openUpperBand n ⊆ openLowerBand n))
          (subspaceInclusion (TopCat.of (unitSphere (n + 1))) (openUpperBand n)) rfl k) ≫
        inv (relativeSingularHomologyMapOfSubset C R (TopCat.of (unitSphere (n + 1)))
          (closedLower_subset_openLowerBand (n := n)) k) := by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

theorem isIso_relativeSingularHomologyMapOfMapsTo_closedUpper_closedLower
    (h : MapsTo (Subtype.val : ↥(closedUpper n) → unitSphere (n + 1)) (equatorInClosedUpper n) (closedLower n)) (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfMapsTo C R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(closedUpper n), unitSphere (n + 1))) h k) :=
  isIso_relativeHemisphereMap C R n k

def relativeHemisphereIso (k : ℕ) : relativeSingularHomology C R (equatorToClosedUpper n) k ≅ relativeSingularHomology C R (closedLowerToSphere n) k :=
  haveI := isIso_relativeHemisphereMap C R n k
  asIso (relativeHemisphereMap C R n k)

@[simp] lemma relativeHemisphereIso_hom (k : ℕ) :
    (relativeHemisphereIso C R n k).hom = relativeHemisphereMap C R n k := rfl

lemma isIso_pairConnectingHom_of_contractibleSpace {A X : TopCat.{0}} [ContractibleSpace X] (i : A ⟶ X)
    (hi : Function.Injective i) (k : ℕ) : IsIso (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) := by
  haveI : Mono (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) :=
    (exact_toRelativeSingularHomology_pairConnectingHom C R i hi (k + 2) (k + 1) rfl).mono_g
      ((isZero_singularHomology_of_contractibleSpace C R X (Nat.succ_ne_zero _)).eq_of_src _ _)
  haveI : Epi (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) :=
    (exact_pairConnectingHom_singularHomologyMap C R i hi (k + 2) (k + 1) rfl).epi_f
      ((isZero_singularHomology_of_contractibleSpace C R X (Nat.succ_ne_zero _)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem isIso_pairConnectingHom_equatorToClosedUpper (k : ℕ) :
    IsIso (pairConnectingHom C R (equatorToClosedUpper n) (subspaceInclusion_injective _ _) (k + 2) (k + 1) rfl) :=
  isIso_pairConnectingHom_of_contractibleSpace C R (equatorToClosedUpper n) _ k

theorem isIso_toRelativeSingularHomology_closedLowerToSphere (k : ℕ) (hk : 1 ≤ k) :
    IsIso (toRelativeSingularHomology C R (closedLowerToSphere n) k) :=
  isIso_toRelativeSingularHomology_of_contractible C R (TopCat.of (unitSphere (n + 1))) (closedLower n) k hk

def suspensionIso (k : ℕ) :
    singularHomology C R (TopCat.of ↥(equatorInClosedUpper n)) (k + 1) ≅ singularHomology C R (TopCat.of (unitSphere (n + 1))) (k + 2) :=
  haveI := isIso_pairConnectingHom_equatorToClosedUpper C R n k
  haveI := isIso_toRelativeSingularHomology_closedLowerToSphere C R n (k + 2) (by omega)
  (asIso (pairConnectingHom C R (equatorToClosedUpper n) (subspaceInclusion_injective _ _) (k + 2) (k + 1) rfl)).symm ≪≫
    relativeHemisphereIso C R n (k + 2) ≪≫ (asIso (toRelativeSingularHomology C R (closedLowerToSphere n) (k + 2))).symm

lemma suspensionIso_eq (k : ℕ) :
    haveI := isIso_pairConnectingHom_equatorToClosedUpper C R n k
    haveI := isIso_toRelativeSingularHomology_closedLowerToSphere C R n (k + 2) (by omega)
    (suspensionIso C R n k).hom =
      inv (pairConnectingHom C R (equatorToClosedUpper n) (subspaceInclusion_injective _ _) (k + 2) (k + 1) rfl) ≫
        relativeHemisphereMap C R n (k + 2) ≫ inv (toRelativeSingularHomology C R (closedLowerToSphere n) (k + 2)) := rfl

end

end SphereBandRetraction

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
