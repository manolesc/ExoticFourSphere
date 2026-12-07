import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularFiltrationBasis
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.LowestIndexLayer
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric CategoryTheory
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {lam0 : ℕ}

structure NondegenerateHeightFunction.DescendingDiscData (T : C.NondegenerateHeightFunction) (lam0 : ℕ) where
  slabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  heightFunction_eq : slabData.heightFunction = T.toFun ∘ Subtype.val
  topLevel : ℝ
  lt_topLevel : ∀ p : T.CriticalPointOfIndex lam0, T.toFun p.1 < topLevel
  adaptedChart : ∀ p : T.CriticalPointOfIndex lam0, slabData.AdaptedChart p.toInterior lam0
  radius : T.CriticalPointOfIndex lam0 → ℝ
  radius_pos : ∀ p, 0 < radius p
  closedBall_subset_target : ∀ p, Metric.closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (radius p) ⊆ (adaptedChart p).chart.target

open NondegenerateHeightFunction (DescendingDiscData)

variable (D : T.DescendingDiscData lam0)

namespace NondegenerateHeightFunction

variable (T) (lam0)

lemma injective_toFun_criticalPointOfIndex : Function.Injective (fun p : T.CriticalPointOfIndex lam0 => T.toFun p.1) := fun p q h =>
  Subtype.ext (NondegenerateHeightFunction.injOn_criticalPoints T p.mem_criticalSet q.mem_criticalSet h)

@[reducible] def linearOrderByValue : LinearOrder (T.CriticalPointOfIndex lam0) :=
  LinearOrder.lift' (fun p : T.CriticalPointOfIndex lam0 => T.toFun p.1) (T.injective_toFun_criticalPointOfIndex lam0)

abbrev cardCriticalPointOfIndex : ℕ := Fintype.card (T.CriticalPointOfIndex lam0)

def enumByValue : Fin (T.cardCriticalPointOfIndex lam0) ≃ T.CriticalPointOfIndex lam0 := (@monoEquivOfFin (T.CriticalPointOfIndex lam0) _ (T.linearOrderByValue lam0) _ rfl).toEquiv

lemma toFun_enumByValue_lt_of_lt {i j : Fin (T.cardCriticalPointOfIndex lam0)} (h : i < j) : T.toFun (T.enumByValue lam0 i).1 < T.toFun (T.enumByValue lam0 j).1 :=
  @OrderIso.strictMono _ _ _ (T.linearOrderByValue lam0).toPartialOrder.toPreorder (@monoEquivOfFin (T.CriticalPointOfIndex lam0) _ (T.linearOrderByValue lam0) _ rfl) _ _ h

variable {T} {lam0}

end NondegenerateHeightFunction

namespace NondegenerateHeightFunction.DescendingDiscData

lemma heightFunction_toInterior_eq (p : T.CriticalPointOfIndex lam0) : D.slabData.heightFunction p.toInterior = T.toFun p.1 := by
  have h := congrFun D.heightFunction_eq p.toInterior; simpa using h

structure BandWidth (a : ℝ) (p : T.CriticalPointOfIndex lam0) where
  width : ℝ
  width_pos : 0 < width
  sumSq_le_subset_target : {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ | sumSq y ≤ 2 * width} ⊆ (D.adaptedChart p).chart.target
  lt_sub_width : a < T.toFun p.1 - width
  add_width_lt_topLevel : T.toFun p.1 + width < D.topLevel
  heightFunction_add_width_lt_one : T.toFun p.1 + width < 1
  two_mul_width_lt_abs_sub : ∀ z ∈ T.criticalSet, z ≠ p.1 → 2 * width < |T.toFun z - T.toFun p.1|

theorem nonempty_bandWidth_of_lt {a : ℝ} (ha : ∀ p : T.CriticalPointOfIndex lam0, a < T.toFun p.1) (p : T.CriticalPointOfIndex lam0) :
    Nonempty (D.BandWidth a p) := by
  classical
  set F := T.finite_criticalSet.toFinset.erase p.1 with hF
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ F, d ≤ |T.toFun z - T.toFun p.1| := by
    by_cases hFe : F = ∅
    · exact ⟨1, one_pos, by simp [hFe]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := F.exists_min_image (fun z => |T.toFun z - T.toFun p.1|) (Finset.nonempty_iff_ne_empty.2 hFe)
      refine ⟨|T.toFun z₀ - T.toFun p.1|, abs_pos.2 (sub_ne_zero.2 fun h => ?_), hmin⟩
      have hz₀' := Finset.mem_erase.1 hz₀
      exact hz₀'.1 (NondegenerateHeightFunction.injOn_criticalPoints T ((Set.Finite.mem_toFinset _).1 hz₀'.2) p.mem_criticalSet h)
  have hR : 0 < D.radius p := D.radius_pos p
  have hc1 : T.toFun p.1 < 1 := T.toFun_lt_one_of_mem_criticalSet p.mem_criticalSet
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < min (min ((D.radius p) ^ 2 / 2) (d / 2)) (min (T.toFun p.1 - a) (min (D.topLevel - T.toFun p.1) (1 - T.toFun p.1))) := by
    have : 0 < min (min ((D.radius p) ^ 2 / 2) (d / 2)) (min (T.toFun p.1 - a) (min (D.topLevel - T.toFun p.1) (1 - T.toFun p.1))) :=
      lt_min (lt_min (by positivity) (by linarith)) (lt_min (by linarith [ha p]) (lt_min (by linarith [D.lt_topLevel p]) (by linarith)))
    exact ⟨_ / 2, by positivity, half_lt_self this⟩
  have h1 : ε < (D.radius p) ^ 2 / 2 := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε < d / 2 := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ε < T.toFun p.1 - a := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ε < D.topLevel - T.toFun p.1 := lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : ε < 1 - T.toFun p.1 := lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hball := (D.adaptedChart p).sumSq_le_subset_chart_target (D.closedBall_subset_target p) (show 2 * ε ≤ D.radius p ^ 2 by linarith) hR.le
  have hsep : ∀ z ∈ T.criticalSet, z ≠ p.1 → 2 * ε < |T.toFun z - T.toFun p.1| := fun z hz hzp => by
    have hzF : z ∈ F := Finset.mem_erase.2 ⟨hzp, (Set.Finite.mem_toFinset _).2 hz⟩
    have := hd z hzF
    linarith
  exact ⟨⟨ε, hε0, hball, by linarith, by linarith, by linarith, hsep⟩⟩

namespace BandWidth

variable {D} {a : ℝ} {p : T.CriticalPointOfIndex lam0} (w : D.BandWidth a p)

lemma eq_of_mem_criticalSet_of_mem_band (z : C.total) (hz : z ∈ T.criticalSet) (hfz : T.toFun z ∈ Icc (T.toFun p.1 - w.width) (T.toFun p.1 + w.width)) : z = p.1 := by
  by_contra h
  have := w.two_mul_width_lt_abs_sub z hz h
  have hle : |T.toFun z - T.toFun p.1| ≤ w.width := abs_sub_le_iff.2 ⟨by linarith [hfz.2], by linarith [hfz.1]⟩
  linarith [w.width_pos]

lemma eq_toInterior_of_isCriticalPoint_of_mem_band (x : ManifoldInterior n C.total) (hx : IsCriticalPoint (𝓡 (n + 1)) D.slabData.heightFunction x)
    (hfx : D.slabData.heightFunction x ∈ Icc (D.slabData.heightFunction p.toInterior - w.width) (D.slabData.heightFunction p.toInterior + w.width)) : x = p.toInterior := by
  have hx' : (x : C.total) ∈ T.criticalSet := by
    rw [D.heightFunction_eq] at hx; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet x).1 hx
  have hFx : D.slabData.heightFunction x = T.toFun x.1 := by have := congrFun D.heightFunction_eq x; simpa using this
  rw [D.heightFunction_toInterior_eq, hFx] at hfx
  exact Subtype.ext (w.eq_of_mem_criticalSet_of_mem_band x.1 hx' hfx)

lemma add_width_lt_sub_width_of_lt {q : T.CriticalPointOfIndex lam0} (w' : D.BandWidth a q) (hpq : T.toFun p.1 < T.toFun q.1) :
    T.toFun p.1 + w.width < T.toFun q.1 - w'.width := by
  have hne : q.1 ≠ p.1 := fun h => by have := congrArg T.toFun h; linarith
  have h1 := w.two_mul_width_lt_abs_sub q.1 q.mem_criticalSet hne
  have h2 := w'.two_mul_width_lt_abs_sub p.1 p.mem_criticalSet (Ne.symm hne)
  rw [abs_of_pos (by linarith)] at h1
  rw [abs_of_neg (by linarith)] at h2
  linarith

end BandWidth

structure CollarLevel where
  value : ℝ
  value_pos : 0 < value
  regularInteriorLevel : D.slabData.RegularInteriorLevel value
  lower_add_two_mul_margin_le : D.slabData.lower + 2 * D.slabData.margin ≤ value
  value_lt_criticalValue : ∀ p : T.CriticalPointOfIndex lam0, value < T.toFun p.1
  le_topLevel : value ≤ D.topLevel
  index_eq_of_mem_Icc : ∀ z (hz : z ∈ T.criticalSet), value ≤ T.toFun z → T.toFun z ≤ D.topLevel → T.index z hz = lam0
  criticalPointAboveLevel : ∀ p : T.CriticalPointOfIndex lam0, D.slabData.CriticalPointAboveLevel p.toInterior value

lemma eq_negativeIndex_secondDeriv (p : T.CriticalPointOfIndex lam0) : lam0 = negativeIndex (secondDeriv (𝓡 (n + 1)) D.slabData.heightFunction p.toInterior) := by
  rw [D.heightFunction_eq]; exact p.index_eq.symm

namespace BandWidth

variable {D} {L : D.CollarLevel} {p : T.CriticalPointOfIndex lam0} (w : D.BandWidth L.value p)

lemma collarLevel_lt_sub_width : L.value < D.slabData.heightFunction p.toInterior - w.width := by rw [D.heightFunction_toInterior_eq]; exact w.lt_sub_width
lemma sub_width_pos : 0 < D.slabData.heightFunction p.toInterior - w.width := L.value_pos.trans w.collarLevel_lt_sub_width
lemma flowLevel_add_width_lt_one : D.slabData.heightFunction p.toInterior + w.width < 1 := by rw [D.heightFunction_toInterior_eq]; exact w.heightFunction_add_width_lt_one
lemma add_width_le_topLevel : D.slabData.heightFunction p.toInterior + w.width ≤ D.topLevel := by rw [D.heightFunction_toInterior_eq]; exact w.add_width_lt_topLevel.le

def descendingDisc : C(ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam0, ↥(T.toFun ⁻¹' Iic (D.slabData.heightFunction p.toInterior + w.width))) :=
  NondegenerateHeightFunction.descendingDiscMapToSublevel T (D.adaptedChart p) (D.eq_negativeIndex_secondDeriv p) w.width_pos w.sumSq_le_subset_target D.heightFunction_eq (L.criticalPointAboveLevel p) L.regularInteriorLevel w.collarLevel_lt_sub_width

lemma descendingDisc_mapsTo {s : ℝ} (hs : L.value ≤ s) :
    MapsTo w.descendingDisc (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.diskBoundary lam0) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s)) := fun u hu => by
  show T.toFun ((D.adaptedChart p).descendingDisc (D.eq_negativeIndex_secondDeriv p) w.width_pos w.sumSq_le_subset_target L.value u.1).1 ≤ s
  have h := (D.adaptedChart p).heightFunction_descendingDisc_of_norm_eq_one (D.eq_negativeIndex_secondDeriv p) w.width_pos w.sumSq_le_subset_target (L.criticalPointAboveLevel p) (u := u.1) hu
  have hFx := congrFun D.heightFunction_eq ((D.adaptedChart p).descendingDisc (D.eq_negativeIndex_secondDeriv p) w.width_pos w.sumSq_le_subset_target L.value u.1)
  simp only [Function.comp] at hFx
  rw [← hFx, h]; exact hs

theorem isIso_relativeSingularHomologyMap_descendingDisc (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) (k : ℕ) :
    IsIso (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomologyMapOfMapsTo Cat R w.descendingDisc (w.descendingDisc_mapsTo w.collarLevel_lt_sub_width.le) k) :=
  NondegenerateHeightFunction.isIso_homologyMap_descendingDiscMapToSublevel Cat R T (D.adaptedChart p) (D.eq_negativeIndex_secondDeriv p) w.width_pos w.sumSq_le_subset_target (L.criticalPointAboveLevel p) L.regularInteriorLevel w.collarLevel_lt_sub_width
    D.heightFunction_eq w.eq_toInterior_of_isCriticalPoint_of_mem_band w.sub_width_pos w.flowLevel_add_width_lt_one k

end BandWidth

section

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

def refinedLevel : ℕ → ℝ
  | 0 => L.value
  | m + 1 => if h : m / 2 < (T.cardCriticalPointOfIndex lam0) then
      (if m % 2 = 0 then D.slabData.heightFunction (T.enumByValue lam0 ⟨m / 2, h⟩).toInterior - (wd (T.enumByValue lam0 ⟨m / 2, h⟩)).width
       else D.slabData.heightFunction (T.enumByValue lam0 ⟨m / 2, h⟩).toInterior + (wd (T.enumByValue lam0 ⟨m / 2, h⟩)).width)
    else D.topLevel

lemma refinedLevel_zero : D.refinedLevel L wd 0 = L.value := rfl

lemma refinedLevel_succ_of_lt {m : ℕ} (h : m / 2 < (T.cardCriticalPointOfIndex lam0)) : D.refinedLevel L wd (m + 1) =
    (if m % 2 = 0 then D.slabData.heightFunction (T.enumByValue lam0 ⟨m / 2, h⟩).toInterior - (wd (T.enumByValue lam0 ⟨m / 2, h⟩)).width
     else D.slabData.heightFunction (T.enumByValue lam0 ⟨m / 2, h⟩).toInterior + (wd (T.enumByValue lam0 ⟨m / 2, h⟩)).width) := dif_pos h

lemma refinedLevel_odd {j : ℕ} (hj : j < (T.cardCriticalPointOfIndex lam0)) : D.refinedLevel L wd (2 * j + 1) = D.slabData.heightFunction (T.enumByValue lam0 ⟨j, hj⟩).toInterior - (wd (T.enumByValue lam0 ⟨j, hj⟩)).width := by
  rw [D.refinedLevel_succ_of_lt L wd (by omega : (2 * j) / 2 < (T.cardCriticalPointOfIndex lam0))]
  have e : (⟨(2 * j) / 2, by omega⟩ : Fin (T.cardCriticalPointOfIndex lam0)) = ⟨j, hj⟩ := Fin.ext (by simp)
  rw [e, if_pos (by omega)]

lemma refinedLevel_even {j : ℕ} (hj : j < (T.cardCriticalPointOfIndex lam0)) : D.refinedLevel L wd (2 * j + 2) = D.slabData.heightFunction (T.enumByValue lam0 ⟨j, hj⟩).toInterior + (wd (T.enumByValue lam0 ⟨j, hj⟩)).width := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 from rfl, D.refinedLevel_succ_of_lt L wd (by omega : (2 * j + 1) / 2 < (T.cardCriticalPointOfIndex lam0))]
  have e : (⟨(2 * j + 1) / 2, by omega⟩ : Fin (T.cardCriticalPointOfIndex lam0)) = ⟨j, hj⟩ := Fin.ext (show (2 * j + 1) / 2 = j by omega)
  rw [e, if_neg (by omega)]

lemma refinedLevel_eq_topLevel_of_le {m : ℕ} (hm : 2 * (T.cardCriticalPointOfIndex lam0) + 1 ≤ m) : D.refinedLevel L wd m = D.topLevel := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have : ¬ m / 2 < (T.cardCriticalPointOfIndex lam0) := by omega
  simp only [refinedLevel, this, dif_neg, not_false_eq_true]

lemma refinedLevel_le_succ (m : ℕ) : D.refinedLevel L wd m ≤ D.refinedLevel L wd (m + 1) := by
  rcases Nat.lt_or_ge m (2 * (T.cardCriticalPointOfIndex lam0) + 1) with hm | hm
  · obtain ⟨j, hj, rfl | rfl⟩ : ∃ j, j ≤ (T.cardCriticalPointOfIndex lam0) ∧ (m = 2 * j ∨ m = 2 * j + 1) := ⟨m / 2, by omega, by omega⟩
    · rcases Nat.lt_or_ge j (T.cardCriticalPointOfIndex lam0) with hj' | hj'
      · rw [D.refinedLevel_odd L wd hj']
        rcases j with _ | j
        · rw [refinedLevel_zero]; exact (wd _).collarLevel_lt_sub_width.le
        · rw [show 2 * (j + 1) = 2 * j + 2 by ring, D.refinedLevel_even L wd (by omega : j < (T.cardCriticalPointOfIndex lam0))]
          have hlt : T.toFun (T.enumByValue lam0 ⟨j, by omega⟩).1 < T.toFun (T.enumByValue lam0 ⟨j + 1, hj'⟩).1 := T.toFun_enumByValue_lt_of_lt lam0 (by simp [Fin.lt_def])
          have := (wd (T.enumByValue lam0 ⟨j, by omega⟩)).add_width_lt_sub_width_of_lt (wd (T.enumByValue lam0 ⟨j + 1, hj'⟩)) hlt
          rw [D.heightFunction_toInterior_eq, D.heightFunction_toInterior_eq]; exact this.le
      · have hjr : j = (T.cardCriticalPointOfIndex lam0) := le_antisymm hj hj'
        subst hjr
        rw [D.refinedLevel_eq_topLevel_of_le L wd le_rfl]
        rcases Nat.eq_zero_or_pos (T.cardCriticalPointOfIndex lam0) with h0 | h0
        · rw [h0, Nat.mul_zero, refinedLevel_zero]
          exact L.le_topLevel
        · obtain ⟨j', hj'⟩ : ∃ j', (T.cardCriticalPointOfIndex lam0) = j' + 1 := ⟨(T.cardCriticalPointOfIndex lam0) - 1, by omega⟩
          rw [show 2 * (T.cardCriticalPointOfIndex lam0) = 2 * j' + 2 by omega, D.refinedLevel_even L wd (by omega : j' < (T.cardCriticalPointOfIndex lam0))]
          exact (wd _).add_width_le_topLevel
    · have hj' : j < (T.cardCriticalPointOfIndex lam0) := by omega
      rw [D.refinedLevel_odd L wd hj', D.refinedLevel_even L wd hj']
      linarith [(wd (T.enumByValue lam0 ⟨j, hj'⟩)).width_pos]
  · rw [D.refinedLevel_eq_topLevel_of_le L wd hm, D.refinedLevel_eq_topLevel_of_le L wd (by omega)]

lemma monotone_refinedLevel : Monotone (D.refinedLevel L wd) := monotone_nat_of_le_succ (D.refinedLevel_le_succ L wd)

lemma refinedLevel_le_topLevel (m : ℕ) : D.refinedLevel L wd m ≤ D.topLevel := by
  have := D.monotone_refinedLevel L wd (show m ≤ max m (2 * (T.cardCriticalPointOfIndex lam0) + 1) from le_max_left _ _)
  rwa [D.refinedLevel_eq_topLevel_of_le L wd (le_max_right _ _)] at this

lemma collarLevel_value_le_refinedLevel (m : ℕ) : L.value ≤ D.refinedLevel L wd m := by
  have := D.monotone_refinedLevel L wd (Nat.zero_le m); rwa [refinedLevel_zero] at this

end

section

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

abbrev topSublevel : TopCat.{0} := TopCat.of ↥(T.toFun ⁻¹' Iic D.topLevel)

def sublevelInTop (s : ℝ) : Set ↥(T.toFun ⁻¹' Iic D.topLevel) := {x | T.toFun x.1 ≤ s}

lemma sublevelInTop_mono {s t : ℝ} (h : s ≤ t) : D.sublevelInTop s ⊆ D.sublevelInTop t := fun _ hx => le_trans hx h

def refinedFiltration (m : ℕ) : Set ↥(T.toFun ⁻¹' Iic D.topLevel) := D.sublevelInTop (D.refinedLevel L wd m)

lemma refinedFiltration_subset_succ (m : ℕ) : D.refinedFiltration L wd m ⊆ D.refinedFiltration L wd (m + 1) := D.sublevelInTop_mono (D.refinedLevel_le_succ L wd m)

def sublevelInTopHomeomorph {t : ℝ} (htb : t ≤ D.topLevel) : ↥(D.sublevelInTop t) ≃ₜ ↥(T.toFun ⁻¹' Iic t) where
  toFun x := ⟨x.1.1, show T.toFun x.1.1 ≤ t from x.2⟩
  invFun y := ⟨⟨y.1, show T.toFun y.1 ≤ D.topLevel from le_trans (mem_Iic.1 y.2) htb⟩, show T.toFun y.1 ≤ t from y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)

def sublevelPairHomeomorph {s t : ℝ} (htb : t ≤ D.topLevel) :
    ↥(Subtype.val ⁻¹' D.sublevelInTop s : Set ↥(D.sublevelInTop t)) ≃ₜ ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s) : Set ↥(T.toFun ⁻¹' Iic t)) where
  toFun x := ⟨D.sublevelInTopHomeomorph htb x.1, show T.toFun x.1.1.1 ≤ s from x.2⟩
  invFun y := ⟨(D.sublevelInTopHomeomorph htb).symm y.1, show T.toFun y.1.1 ≤ s from y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((D.sublevelInTopHomeomorph htb).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((D.sublevelInTopHomeomorph htb).symm.continuous.comp continuous_subtype_val).subtype_mk _

def relativeHomologySublevelIso (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {s t : ℝ} (hst : s ≤ t) (htb : t ≤ D.topLevel)
    (k : ℕ) : relativeSingularHomology Cat R (subspaceInclusionOfSubset (X := D.topSublevel) (D.sublevelInTop_mono hst)) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic t)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s))) k :=
  relativeSingularHomologyIsoPreimage Cat R (D.sublevelInTop_mono hst) k ≪≫
    relativeSingularHomologyIsoOfIsIsoPair Cat R _ _ (TopCat.isoOfHomeo (D.sublevelPairHomeomorph (s := s) htb)).hom (TopCat.isoOfHomeo (D.sublevelInTopHomeomorph htb)).hom
      (by rfl) (subspaceInclusion_injective _ _) (subspaceInclusion_injective _ _) k

end

section

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

omit D in
lemma exists_enumByValue_eq (p : T.CriticalPointOfIndex lam0) : ∃ i, T.enumByValue lam0 i = p := (T.enumByValue lam0).surjective p

omit D in
lemma toFun_enumByValue_lt_iff {i j : Fin (T.cardCriticalPointOfIndex lam0)} : T.toFun (T.enumByValue lam0 i).1 < T.toFun (T.enumByValue lam0 j).1 ↔ i < j := by
  constructor
  · intro h
    by_contra hij
    rw [not_lt] at hij
    rcases hij.eq_or_lt with e | hlt
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (T.toFun_enumByValue_lt_of_lt lam0 hlt)
  · exact T.toFun_enumByValue_lt_of_lt lam0

theorem toFun_notMem_Icc_refinedLevel_of_mem_criticalSet {m : ℕ} (hm : ¬ (m % 2 = 1 ∧ m / 2 < (T.cardCriticalPointOfIndex lam0))) :
    ∀ z ∈ T.criticalSet, T.toFun z ∉ Icc (D.refinedLevel L wd m) (D.refinedLevel L wd (m + 1)) := by
  intro z hz hzI
  have hzb : T.toFun z ≤ D.topLevel := hzI.2.trans (D.refinedLevel_le_topLevel L wd _)
  have hidx : T.index z hz = lam0 := L.index_eq_of_mem_Icc z hz ((D.collarLevel_value_le_refinedLevel L wd m).trans hzI.1) hzb
  obtain ⟨i, hi⟩ := exists_enumByValue_eq (T := T) ⟨z, hz, hidx⟩
  have hzi : T.toFun z = T.toFun (T.enumByValue lam0 i).1 := by rw [hi]
  rcases Nat.lt_or_ge m (2 * (T.cardCriticalPointOfIndex lam0) + 1) with hm' | hm'
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ (T.cardCriticalPointOfIndex lam0) ∧ m = 2 * j := by
      refine ⟨m / 2, by omega, ?_⟩
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · exfalso; exact hm ⟨by omega, by omega⟩
    rcases Nat.lt_or_ge j (T.cardCriticalPointOfIndex lam0) with hj' | hj'
    · have hup : T.toFun z < T.toFun (T.enumByValue lam0 ⟨j, hj'⟩).1 := by
        have := hzI.2; rw [D.refinedLevel_odd L wd hj', D.heightFunction_toInterior_eq] at this; linarith [(wd (T.enumByValue lam0 ⟨j, hj'⟩)).width_pos]
      have hij : i < ⟨j, hj'⟩ := (toFun_enumByValue_lt_iff (T := T)).1 (hzi ▸ hup)
      rcases j with _ | j
      · exact absurd hij (Nat.not_lt_zero _)
      · have hlo : T.toFun (T.enumByValue lam0 ⟨j, by omega⟩).1 < T.toFun z := by
          have := hzI.1
          rw [show 2 * (j + 1) = 2 * j + 2 by ring, D.refinedLevel_even L wd (by omega : j < (T.cardCriticalPointOfIndex lam0)), D.heightFunction_toInterior_eq] at this
          linarith [(wd (T.enumByValue lam0 ⟨j, by omega⟩)).width_pos]
        have hji : (⟨j, by omega⟩ : Fin (T.cardCriticalPointOfIndex lam0)) < i := (toFun_enumByValue_lt_iff (T := T)).1 (hzi ▸ hlo)
        have h1 := Fin.lt_def.1 hji; have h2 := Fin.lt_def.1 hij
        simp only at h1 h2
        omega
    · have hjr : j = (T.cardCriticalPointOfIndex lam0) := le_antisymm hj hj'
      subst hjr
      rcases Nat.eq_zero_or_pos (T.cardCriticalPointOfIndex lam0) with h0 | h0
      · exact absurd i.2 (by omega)
      · obtain ⟨j', hj''⟩ : ∃ j', (T.cardCriticalPointOfIndex lam0) = j' + 1 := ⟨(T.cardCriticalPointOfIndex lam0) - 1, by omega⟩
        have hlo : T.toFun (T.enumByValue lam0 ⟨j', by omega⟩).1 < T.toFun z := by
          have := hzI.1
          rw [show 2 * (T.cardCriticalPointOfIndex lam0) = 2 * j' + 2 by omega, D.refinedLevel_even L wd (by omega : j' < (T.cardCriticalPointOfIndex lam0)), D.heightFunction_toInterior_eq] at this
          linarith [(wd (T.enumByValue lam0 ⟨j', by omega⟩)).width_pos]
        have hji : (⟨j', by omega⟩ : Fin (T.cardCriticalPointOfIndex lam0)) < i := (toFun_enumByValue_lt_iff (T := T)).1 (hzi ▸ hlo)
        exact absurd hji (by simp [Fin.lt_def]; omega)
  · rw [D.refinedLevel_eq_topLevel_of_le L wd hm'] at hzI
    exact absurd hzI.1 (not_le.2 (hzi ▸ D.lt_topLevel _))

end

namespace BandWidth

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {D} {L : D.CollarLevel} {p : T.CriticalPointOfIndex lam0} (w : D.BandWidth L.value p)

def discInSublevel (t : ℝ) (ht : D.slabData.heightFunction p.toInterior + w.width ≤ t) : C(disk lam0, ↥(T.toFun ⁻¹' Iic t)) := (T.sublevelInclusion ht).comp w.descendingDisc

@[simp] lemma discInSublevel_apply_coe (t : ℝ) (ht : D.slabData.heightFunction p.toInterior + w.width ≤ t) (u : disk lam0) :
    ((w.discInSublevel t ht u : ↥(T.toFun ⁻¹' Iic t)) : C.total) = ((w.descendingDisc u : ↥(T.toFun ⁻¹' Iic (D.slabData.heightFunction p.toInterior + w.width))) : C.total) := rfl

lemma discInSublevel_mapsTo (t : ℝ) (ht : D.slabData.heightFunction p.toInterior + w.width ≤ t) {s : ℝ} (hs : L.value ≤ s) :
    MapsTo (w.discInSublevel t ht) (diskBoundary lam0) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s)) := fun _ hu => w.descendingDisc_mapsTo hs hu

theorem isIso_relativeHomologyMap_discInSublevel (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat)
    {s t : ℝ} (hs : s = D.slabData.heightFunction p.toInterior - w.width) (ht : t = D.slabData.heightFunction p.toInterior + w.width) (k : ℕ) :
    IsIso (relativeSingularHomologyMapOfMapsTo Cat R (w.discInSublevel t ht.symm.le) (w.discInSublevel_mapsTo t ht.symm.le (s := s) (by rw [hs]; exact w.collarLevel_lt_sub_width.le)) k) := by
  subst hs; subst ht
  have h := w.isIso_relativeSingularHomologyMap_descendingDisc Cat R k
  have heq : relativeSingularHomologyMapOfMapsTo Cat R (w.discInSublevel _ le_rfl) (w.discInSublevel_mapsTo _ le_rfl (s := D.slabData.heightFunction p.toInterior - w.width) w.collarLevel_lt_sub_width.le) k =
      relativeSingularHomologyMapOfMapsTo Cat R w.descendingDisc (w.descendingDisc_mapsTo w.collarLevel_lt_sub_width.le) k :=
    relativeSingularHomologyMap_congr Cat R _ _ (by apply TopCat.ext; intro u; rfl) (by apply TopCat.ext; intro u; rfl) _ _ k
  rw [heq]; exact h

end BandWidth

omit D in
def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.sublevelHomeomorphOfBounded (T : C.NondegenerateHeightFunction) {t : ℝ} (htop : ∀ x : C.total, T.toFun x ≤ t) :
    ↥(T.toFun ⁻¹' Iic t) ≃ₜ C.total where
  toFun x := x.1
  invFun y := ⟨y, htop y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit D in
def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.sublevelPairHomeomorphOfBounded (T : C.NondegenerateHeightFunction) {s t : ℝ} (htop : ∀ x : C.total, T.toFun x ≤ t) :
    ↥(Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s) : Set ↥(T.toFun ⁻¹' Iic t)) ≃ₜ ↥(T.toFun ⁻¹' Iic s) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, htop y.1⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit D in
theorem _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.isZero_relativeHomology_sublevel_of_no_criticalValue
    (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) (T : C.NondegenerateHeightFunction)
    {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (hreg : ∀ z ∈ T.criticalSet, T.toFun z ∉ Icc s t) (k : ℕ) :
    Limits.IsZero (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomology Cat R (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic t))
      (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s))) k) := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · exact T.isZero_relativeSingularHomology_of_no_critical_value Cat R hs0 hst ht1 hreg k
  have htop : ∀ x : C.total, T.toFun x ≤ t := fun x => (T.mem_Icc x).2.trans ht1
  rcases lt_or_ge s 1 with hs1 | hs1
  · have hall : ∀ z ∈ T.criticalSet, T.toFun z < s := fun z hz => by
      by_contra h; exact hreg z hz ⟨not_lt.1 h, (T.mem_Icc z).2.trans ht1⟩
    obtain ⟨e⟩ := T.nonempty_relativeSingularHomology_total_iso Cat R le_rfl hs0 hs1 hall k
    have hz : Limits.IsZero (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomology Cat R (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic s)) k) :=
      (NondegenerateHeightFunction.isZero_relativeSingularHomology_self Cat R (T.toFun ⁻¹' Iic s) k).of_iso e
    refine hz.of_iso ?_
    exact ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomologyIsoOfIsIsoPair Cat R _ _
      (TopCat.isoOfHomeo (T.sublevelPairHomeomorphOfBounded (s := s) htop)).hom (TopCat.isoOfHomeo (T.sublevelHomeomorphOfBounded htop)).hom
      (by rfl) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.subspaceInclusion_injective _ _) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.subspaceInclusion_injective _ _) k
  · have huniv : (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s) : Set ↥(T.toFun ⁻¹' Iic t)) = Subtype.val ⁻¹' (T.toFun ⁻¹' Iic t) := by
      ext x; exact ⟨fun _ => x.2, fun _ => (T.mem_Icc x.1).2.trans hs1⟩
    rw [huniv]
    exact NondegenerateHeightFunction.isZero_relativeSingularHomology_self Cat R (T.toFun ⁻¹' Iic t) k

section

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.IsCriticalLayer (T : C.NondegenerateHeightFunction) (lam0 : ℕ) (m : ℕ) : Prop :=
  m % 2 = 1 ∧ m / 2 < (T.cardCriticalPointOfIndex lam0)

instance instDecidablePredNatIsCriticalLayer : DecidablePred (T.IsCriticalLayer lam0) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.criticalLayerPoint (T : C.NondegenerateHeightFunction) (lam0 : ℕ) {m : ℕ} (hm : T.IsCriticalLayer lam0 m) :
    T.CriticalPointOfIndex lam0 := T.enumByValue lam0 ⟨m / 2, hm.2⟩

lemma refinedLevel_of_isCriticalLayer {m : ℕ} (hm : T.IsCriticalLayer lam0 m) : D.refinedLevel L wd m = D.slabData.heightFunction (T.criticalLayerPoint lam0 hm).toInterior - (wd (T.criticalLayerPoint lam0 hm)).width := by
  have : m = 2 * (m / 2) + 1 := by have := hm.1; omega
  conv_lhs => rw [this]
  exact D.refinedLevel_odd L wd hm.2

lemma refinedLevel_succ_of_isCriticalLayer {m : ℕ} (hm : T.IsCriticalLayer lam0 m) : D.refinedLevel L wd (m + 1) = D.slabData.heightFunction (T.criticalLayerPoint lam0 hm).toInterior + (wd (T.criticalLayerPoint lam0 hm)).width := by
  have : m + 1 = 2 * (m / 2) + 2 := by have := hm.1; omega
  rw [this]; exact D.refinedLevel_even L wd hm.2

lemma refinedLevel_pos (m : ℕ) : 0 < D.refinedLevel L wd m := L.value_pos.trans_le (D.collarLevel_value_le_refinedLevel L wd m)

theorem isZero_layerHomology_of_not_isCriticalLayer (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {m : ℕ} (hm : ¬ T.IsCriticalLayer lam0 m)
    (k : ℕ) : Limits.IsZero (layerHomology (X := D.topSublevel) Cat R (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m k) := by
  have hz := isZero_relativeHomology_sublevel_of_no_criticalValue Cat R T (D.refinedLevel_pos L wd m) (D.refinedLevel_le_succ L wd m) (D.toFun_notMem_Icc_refinedLevel_of_mem_criticalSet L wd hm) k
  exact hz.of_iso (D.relativeHomologySublevelIso Cat R (D.refinedLevel_le_succ L wd m) (D.refinedLevel_le_topLevel L wd (m + 1)) k)

def criticalLayerDisc {m : ℕ} (hm : T.IsCriticalLayer lam0 m) : C(disk lam0, ↥(D.refinedFiltration L wd (m + 1))) where
  toFun u := ⟨⟨((wd (T.criticalLayerPoint lam0 hm)).descendingDisc u : ↥(T.toFun ⁻¹' Iic _)).1, show T.toFun _ ≤ D.topLevel from
      le_trans (mem_Iic.1 ((wd (T.criticalLayerPoint lam0 hm)).descendingDisc u).2) (wd (T.criticalLayerPoint lam0 hm)).add_width_le_topLevel⟩,
    show T.toFun ((wd (T.criticalLayerPoint lam0 hm)).descendingDisc u : ↥(T.toFun ⁻¹' Iic _)).1 ≤ D.refinedLevel L wd (m + 1) from by
      rw [D.refinedLevel_succ_of_isCriticalLayer L wd hm]; exact mem_Iic.1 ((wd (T.criticalLayerPoint lam0 hm)).descendingDisc u).2⟩
  continuous_toFun := ((continuous_subtype_val.comp (wd (T.criticalLayerPoint lam0 hm)).descendingDisc.continuous).subtype_mk _).subtype_mk _

def criticalLayerDiscBoundary {m : ℕ} (hm : T.IsCriticalLayer lam0 m) (m' : ℕ) : TopCat.of ↥(diskBoundary lam0) ⟶ TopCat.of ↥(D.refinedFiltration L wd m') :=
  TopCat.ofHom ⟨fun u => ⟨(D.criticalLayerDisc L wd hm u.1).1, show T.toFun _ ≤ D.refinedLevel L wd m' from (wd (T.criticalLayerPoint lam0 hm)).descendingDisc_mapsTo (D.collarLevel_value_le_refinedLevel L wd m') u.2⟩,
    ((continuous_subtype_val.comp ((D.criticalLayerDisc L wd hm).continuous.comp continuous_subtype_val)).subtype_mk _)⟩

abbrev criticalLayerDiscHomologyMap (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {m : ℕ} (hm : T.IsCriticalLayer lam0 m) {m' : ℕ}
    (hm' : m' ≤ m + 1) (k : ℕ) :
    relativeSingularHomologyDisk Cat R lam0 k ⟶ relativeSingularHomology Cat R (subspaceInclusionOfSubset (X := D.topSublevel) (monotone_nat_of_le_succ (D.refinedFiltration_subset_succ L wd) hm')) k :=
  relativeSingularHomologyMap Cat R (subspaceInclusion (TopCat.of (disk lam0)) (diskBoundary lam0)) _ (D.criticalLayerDiscBoundary L wd hm m') (TopCat.ofHom (D.criticalLayerDisc L wd hm)) rfl k

theorem isIso_discLayerHomologyMap_of_isCriticalLayer (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {m : ℕ} (hm : T.IsCriticalLayer lam0 m) (k : ℕ) :
    IsIso (D.criticalLayerDiscHomologyMap L wd Cat R hm (Nat.le_succ m) k) := by
  have h := (wd (T.criticalLayerPoint lam0 hm)).isIso_relativeHomologyMap_discInSublevel Cat R (D.refinedLevel_of_isCriticalLayer L wd hm) (D.refinedLevel_succ_of_isCriticalLayer L wd hm) k
  have heq : D.criticalLayerDiscHomologyMap L wd Cat R hm (Nat.le_succ m) k ≫ (D.relativeHomologySublevelIso Cat R (D.refinedLevel_le_succ L wd m) (D.refinedLevel_le_topLevel L wd (m + 1)) k).hom =
      relativeSingularHomologyMapOfMapsTo Cat R ((wd (T.criticalLayerPoint lam0 hm)).discInSublevel _ (D.refinedLevel_succ_of_isCriticalLayer L wd hm).symm.le)
        ((wd (T.criticalLayerPoint lam0 hm)).discInSublevel_mapsTo _ (D.refinedLevel_succ_of_isCriticalLayer L wd hm).symm.le (s := D.refinedLevel L wd m) (by rw [D.refinedLevel_of_isCriticalLayer L wd hm]; exact (wd _).collarLevel_lt_sub_width.le)) k := by
    rw [relativeHomologySublevelIso, Iso.trans_hom, relativeSingularHomologyIsoPreimage]
    simp only [relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom]
    rw [relativeSingularHomologyMap_comp]
    · dsimp only [criticalLayerDiscHomologyMap]
      refine (relativeSingularHomologyMap_comp Cat R (i := subspaceInclusion (TopCat.of (disk lam0)) (diskBoundary lam0))
        (i' := subspaceInclusionOfSubset (X := D.topSublevel) (D.sublevelInTop_mono (D.refinedLevel_le_succ L wd m)))
        (i'' := subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic (D.refinedLevel L wd (m + 1)))) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic (D.refinedLevel L wd m))))
        (fA := D.criticalLayerDiscBoundary L wd hm m) (fX := TopCat.ofHom (D.criticalLayerDisc L wd hm)) (w := rfl) (w'' := rfl) (k := k) ..).trans ?_
      exact relativeSingularHomologyMap_congr Cat R _ _ (by apply TopCat.ext; intro u; rfl) (by apply TopCat.ext; intro u; rfl) _ _ k
    · rfl
  have : IsIso (D.criticalLayerDiscHomologyMap L wd Cat R hm (Nat.le_succ m) k ≫ (D.relativeHomologySublevelIso Cat R (D.refinedLevel_le_succ L wd m) (D.refinedLevel_le_topLevel L wd (m + 1)) k).hom) := by
    rw [heq]; exact h
  exact IsIso.of_isIso_comp_right _ (D.relativeHomologySublevelIso Cat R (D.refinedLevel_le_succ L wd m) (D.refinedLevel_le_topLevel L wd (m + 1)) k).hom

theorem isZero_layerHomology_of_isCriticalLayer_of_ne (Cat : Type*) [Category Cat] [Abelian Cat] [Limits.HasCoproducts.{0} Cat] (R : Cat) {m : ℕ} (hm : T.IsCriticalLayer lam0 m)
    (k : ℕ) (hk : k ≠ lam0) : Limits.IsZero (layerHomology (X := D.topSublevel) Cat R (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m k) := by
  have := D.isIso_discLayerHomologyMap_of_isCriticalLayer L wd Cat R hm k
  exact (ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.isZero_relativeSingularHomologyDisk_of_ne Cat R lam0 k hk).of_iso (asIso (D.criticalLayerDiscHomologyMap L wd Cat R hm (Nat.le_succ m) k)).symm

end

section

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration

variable (L : D.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.BandWidth L.value p)

abbrev integerCoefficients : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

def diskRelativeGenerator : ↑(relativeSingularHomologyDisk (ModuleCat.{0} ℤ) integerCoefficients lam0 lam0) :=
  (ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.relativeTopHomologyDiskIso (ModuleCat.{0} ℤ) integerCoefficients lam0).inv (1 : ℤ)

def criticalLayerDiscClass {m : ℕ} (hm : T.IsCriticalLayer lam0 m) : ↑(levelRelHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) (m + 1) lam0) :=
  (D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.zero_le (m + 1)) lam0) (diskRelativeGenerator (lam0 := lam0))

theorem exists_basis_layerHomology_criticalLayerDiscClass {m : ℕ} (hm : T.IsCriticalLayer lam0 m) :
    ∃ b : Module.Basis Unit ℤ ↑(layerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m lam0),
      b () = (levelToLayerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m lam0) (D.criticalLayerDiscClass L wd hm) := by
  have := D.isIso_discLayerHomologyMap_of_isCriticalLayer L wd (ModuleCat.{0} ℤ) integerCoefficients hm lam0
  let e : ↑(integerCoefficients) ≃ₗ[ℤ] ↑(layerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m lam0) :=
    ((ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.relativeTopHomologyDiskIso (ModuleCat.{0} ℤ) integerCoefficients lam0).symm ≪≫
      asIso (D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.le_succ m) lam0)).toLinearEquiv
  refine ⟨(Module.Basis.singleton Unit ℤ).map e, ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  have hmor : D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.zero_le _) lam0 ≫
      levelToLayerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m lam0 = D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.le_succ m) lam0 := by
    show (relativeSingularHomologyMap (ModuleCat.{0} ℤ) integerCoefficients _ _ _ _ _ lam0 ≫ relativeSingularHomologyMap (ModuleCat.{0} ℤ) integerCoefficients _ _ _ _ _ lam0 : relativeSingularHomologyDisk (ModuleCat.{0} ℤ) integerCoefficients lam0 lam0 ⟶ _) =
      relativeSingularHomologyMap (ModuleCat.{0} ℤ) integerCoefficients _ _ _ _ _ lam0
    refine (relativeSingularHomologyMap_comp (ModuleCat.{0} ℤ) integerCoefficients (i := subspaceInclusion (TopCat.of (disk lam0)) (diskBoundary lam0))
    (i' := ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration.bottomInclusion (X := D.topSublevel) (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) (m + 1))
    (i'' := ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration.levelInclusion (X := D.topSublevel) (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m)
    (fA := D.criticalLayerDiscBoundary L wd hm 0) (fX := TopCat.ofHom (D.criticalLayerDisc L wd hm)) (w := rfl)
    (gA := ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration.bottomInclusion (X := D.topSublevel) (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m) (gX := 𝟙 _) (w' := rfl) (w'' := rfl) (k := lam0)).trans ?_
    exact relativeSingularHomologyMap_congr _ _ _ _ (by apply TopCat.ext; intro u; rfl) (by apply TopCat.ext; intro u; rfl) _ _ lam0
  show (D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.le_succ m) lam0) (diskRelativeGenerator (lam0 := lam0)) =
    (levelToLayerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m lam0) ((D.criticalLayerDiscHomologyMap L wd (ModuleCat.{0} ℤ) integerCoefficients hm (Nat.zero_le _) lam0) diskRelativeGenerator)
  rw [← ModuleCat.comp_apply, hmor]

theorem exists_basis_levelRelHomology_criticalLayerDiscClass (N : ℕ) :
    ∃ B : Module.Basis {m : Fin N // T.IsCriticalLayer lam0 m} ℤ ↑(levelRelHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) N lam0),
      ∀ m : {m : Fin N // T.IsCriticalLayer lam0 m},
        B m = (homologyMapOfLE (ModuleCat.{0} ℤ) integerCoefficients (X := D.topSublevel) (G := D.refinedFiltration L wd) (hmono := D.refinedFiltration_subset_succ L wd) (m := (m.1 : ℕ) + 1) (N := N) (Nat.succ_le_of_lt m.1.2) lam0)
          (D.criticalLayerDiscClass L wd m.2) :=
by
  have htriv : ∀ m, ¬ T.IsCriticalLayer lam0 m → ∀ k, Limits.IsZero (layerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m k) :=
    fun m hm k => D.isZero_layerHomology_of_not_isCriticalLayer L wd (ModuleCat.{0} ℤ) integerCoefficients hm k
  have hcrit : ∀ m, T.IsCriticalLayer lam0 m → ∀ k, k ≠ lam0 → Limits.IsZero (layerHomology (X := D.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (D.refinedFiltration L wd) (D.refinedFiltration_subset_succ L wd) m k) :=
    fun m hm k hk => D.isZero_layerHomology_of_isCriticalLayer_of_ne L wd (ModuleCat.{0} ℤ) integerCoefficients hm k hk
  have hgen := fun m (hm : T.IsCriticalLayer lam0 m) => D.exists_basis_layerHomology_criticalLayerDiscClass L wd hm
  exact CellularFiltration.exists_basis_levelRelHomology_of_layers (X := D.topSublevel) (G := D.refinedFiltration L wd) (hmono := D.refinedFiltration_subset_succ L wd) integerCoefficients lam0 (T.IsCriticalLayer lam0) htriv hcrit
    (fun m hm => D.criticalLayerDiscClass L wd hm) hgen N

end

end NondegenerateHeightFunction.DescendingDiscData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
