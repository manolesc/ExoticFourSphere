import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NondegenerateHeightFunctionExistence
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorCellDeformation
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.UnitSpeedHeightFlow
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

universe u

variable {n : ℕ} (C : ManifoldTriad.{u} n)

structure NondegenerateHeightFunction where
  toFun : C.total → ℝ
  contMDiff : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ toFun
  mem_Icc : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  preimage_zero : toFun ⁻¹' {0} = range C.incomingInclusion
  preimage_one : toFun ⁻¹' {1} = range C.outgoingInclusion
  directionalDeriv_pos_of_normalCoord_pos : ∀ z ∈ range C.incomingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → 0 < directionalDeriv toFun z v
  directionalDeriv_neg_of_normalCoord_pos : ∀ z ∈ range C.outgoingInclusion, ∀ v : TangentSpace (𝓡∂ (n + 1)) z, 0 < normalCoord v → directionalDeriv toFun z v < 0
  eventually_mfderiv_ne_zero_nhdsSet_boundary :
    ∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) toFun z ≠ 0
  mem_interior_of_isCriticalPoint :
    ∀ x, IsCriticalPoint (𝓡∂ (n + 1)) toFun x → x ∈ (𝓡∂ (n + 1)).interior C.total
  hasNondegenerateCriticalPoints : HasNondegenerateCriticalPoints (𝓡 (n + 1)) (toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total))
  injOn_criticalPoints : InjOn toFun {x | IsCriticalPoint (𝓡∂ (n + 1)) toFun x}

theorem nonempty_nondegenerateHeightFunction : Nonempty C.NondegenerateHeightFunction := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11⟩ := C.exists_nondegenerate_heightFunction_injOn_critical
  exact ⟨⟨f, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩⟩

namespace NondegenerateHeightFunction

variable {C} (T : C.NondegenerateHeightFunction)

def criticalSet : Set C.total := {x | IsCriticalPoint (𝓡∂ (n + 1)) T.toFun x}

lemma criticalSet_subset_interior : T.criticalSet ⊆ (𝓡∂ (n + 1)).interior C.total :=
  fun x hx => T.mem_interior_of_isCriticalPoint x hx

lemma mfderiv_ne_zero_of_mem_boundary {z : C.total} (hz : z ∈ (𝓡∂ (n + 1)).boundary C.total) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) T.toFun z ≠ 0 :=
  T.eventually_mfderiv_ne_zero_nhdsSet_boundary.self_of_nhdsSet z hz

lemma toFun_pos_of_mem_criticalSet {p : C.total} (hp : p ∈ T.criticalSet) : 0 < T.toFun p := by
  refine lt_of_le_of_ne (T.mem_Icc p).1 fun h => ?_
  have : p ∈ range C.incomingInclusion := by rw [← T.preimage_zero]; exact h.symm
  exact T.mfderiv_ne_zero_of_mem_boundary (C.range_union_range_eq_boundary ▸ Or.inl this) hp

lemma toFun_lt_one_of_mem_criticalSet {p : C.total} (hp : p ∈ T.criticalSet) : T.toFun p < 1 := by
  refine lt_of_le_of_ne (T.mem_Icc p).2 fun h => ?_
  have : p ∈ range C.outgoingInclusion := by rw [← T.preimage_one]; exact h
  exact T.mfderiv_ne_zero_of_mem_boundary (C.range_union_range_eq_boundary ▸ Or.inr this) hp

def index (p : C.total) (hp : p ∈ T.criticalSet) : ℕ :=
  negativeIndex (secondDeriv (𝓡 (n + 1)) (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total))
    ⟨p, T.criticalSet_subset_interior hp⟩)

lemma isCriticalPoint_comp_val_iff_mem_criticalSet (x : ManifoldInterior n C.total) :
    IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x ↔ (x : C.total) ∈ T.criticalSet :=
  isCriticalPoint_comp_interior_val_iff x ((T.contMDiff _).mdifferentiableAt (by simp))

lemma toFun_eq_zero_or_eq_one_of_mem_boundary (x : C.total) (hx : x ∈ (𝓡∂ (n + 1)).boundary C.total) : T.toFun x = 0 ∨ T.toFun x = 1 := by
  rw [← C.range_union_range_eq_boundary] at hx
  rcases hx with hx | hx
  · left; have : x ∈ T.toFun ⁻¹' {0} := T.preimage_zero ▸ hx; exact this
  · right; have : x ∈ T.toFun ⁻¹' {1} := T.preimage_one ▸ hx; exact this

theorem exists_deformation_into_sublevel_of_regular {d d' : ℝ} (hd' : 0 < d') (hdd : d' < d) (hd1 : d < 1)
    (hreg : ∀ x, d' ≤ T.toFun x → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) T.toFun x ≠ 0) :
    ∃ K : C(unitInterval × C.total, C.total), (∀ x, K (0, x) = x) ∧ (∀ x, T.toFun (K (1, x)) ≤ d) ∧
      ∀ (s : unitInterval) (x : C.total), T.toFun x ≤ d → K (s, x) = x := by
  obtain ⟨g, hg⟩ : ∃ g : C.total → ℝ, ∀ x, g x = 1 - T.toFun x := ⟨_, fun _ => rfl⟩
  have hgfun : g = fun x => 1 - T.toFun x := funext hg
  have hgs : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ g := by rw [hgfun]; exact contMDiff_const.sub T.contMDiff
  have hg0 : g ⁻¹' {0} = range C.symm.incomingInclusion := by
    ext x
    show g x ∈ ({0} : Set ℝ) ↔ x ∈ range C.outgoingInclusion
    rw [mem_singleton_iff, hg, ← T.preimage_one]
    show _ ↔ T.toFun x ∈ ({1} : Set ℝ)
    rw [mem_singleton_iff, sub_eq_zero, eq_comm]
  have hg1 : g ⁻¹' {1} = range C.symm.outgoingInclusion := by
    ext x
    show g x ∈ ({1} : Set ℝ) ↔ x ∈ range C.incomingInclusion
    rw [mem_singleton_iff, hg, ← T.preimage_zero]
    show _ ↔ T.toFun x ∈ ({0} : Set ℝ)
    rw [mem_singleton_iff, sub_eq_self]
  have hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x => by
    rw [hg]
    exact ⟨by linarith only [(T.mem_Icc x).2], by linarith only [(T.mem_Icc x).1]⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 - d := ⟨_, rfl⟩
  have hbpos : 0 < b := by rw [hb]; linarith only [hd1]
  have hbb' : b < 1 - d' := by rw [hb]; linarith only [hdd]
  have hb'1 : 1 - d' ≤ 1 := by linarith only [hd']
  have hgcrit : ∀ x, g x ≤ 1 - d' → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro x hx hd
    have hfx : d' ≤ T.toFun x := by rw [hg] at hx; linarith only [hx]
    refine hreg x hfx (ContinuousLinearMap.ext fun v => ?_)
    have h1 : directionalDeriv g x v = 0 := by
      show mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x v = 0; rw [hd]; rfl
    rw [hgfun, directionalDeriv_const_sub ((T.contMDiff x).mdifferentiableAt (by simp))] at h1
    show mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) T.toFun x v = 0
    exact neg_eq_zero.1 h1
  obtain ⟨Ψ⟩ := C.symm.nonempty_sublevelProductFlow hgs hg0 hg1 hg01 hbpos hbb' hb'1 hgcrit
  obtain ⟨Kf, hKf⟩ : ∃ Kf : unitInterval × C.total → C.total, Kf = fun q =>
      if d ≤ T.toFun q.2 then Ψ.flow (Ψ.foot q.2, g q.2 + (q.1 : ℝ) * (b - g q.2)) else q.2 := ⟨_, rfl⟩
  have hgb : ∀ x, d ≤ T.toFun x → g x ≤ b := fun x hx => by rw [hg, hb]; linarith only [hx]
  have htime : ∀ (s : unitInterval) x, d ≤ T.toFun x → g x + (s : ℝ) * (b - g x) ∈ Icc 0 b := by
    intro s x hx
    have h1 := hgb x hx; have h2 := (hg01 x).1; have hs0 := s.2.1; have hs1 := s.2.2
    have h3 : (s : ℝ) * (b - g x) ≤ 1 * (b - g x) := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.2 h1)
    exact ⟨add_nonneg h2 (mul_nonneg hs0 (sub_nonneg.2 h1)), by linarith only [h3]⟩
  have hKc : Continuous Kf := by
    rw [hKf]
    refine continuous_if_le continuous_const (T.contMDiff.continuous.comp continuous_snd) ?_
      continuousOn_snd fun q hq => ?_
    · have h1 : ContinuousOn (fun q : unitInterval × C.total => Ψ.foot q.2) {q | d ≤ T.toFun q.2} :=
        Ψ.contMDiffOn_foot.continuousOn.comp continuousOn_snd fun q hq => hgb q.2 hq
      have hgc : Continuous g := hgs.continuous
      have h2 : Continuous fun q : unitInterval × C.total => g q.2 + (q.1 : ℝ) * (b - g q.2) :=
        (hgc.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.sub (hgc.comp continuous_snd)))
      refine Ψ.contMDiffOn_flow.continuousOn.comp (h1.prodMk h2.continuousOn) fun q hq =>
        ⟨Ψ.foot_mem_range _ (hgb q.2 hq), htime q.1 q.2 hq⟩
    · have hgq : g q.2 = b := by rw [hg, hb, ← hq]
      have ht : g q.2 + (q.1 : ℝ) * (b - g q.2) = g q.2 := by
        rw [hgq, sub_self, mul_zero, add_zero]
      rw [ht]
      exact Ψ.flow_foot q.2 (le_of_eq hgq)
  have hKf_pos : ∀ (s : unitInterval) (x : C.total), d ≤ T.toFun x →
      Kf (s, x) = Ψ.flow (Ψ.foot x, g x + (s : ℝ) * (b - g x)) := fun s x h => by rw [hKf]; exact if_pos h
  have hKf_neg : ∀ (s : unitInterval) (x : C.total), ¬ d ≤ T.toFun x → Kf (s, x) = x := fun s x h => by
    rw [hKf]; exact if_neg h
  refine ⟨⟨Kf, hKc⟩, fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
  · by_cases hle : d ≤ T.toFun x
    · have ht : g x + ((0 : unitInterval) : ℝ) * (b - g x) = g x := by
        rw [Set.Icc.coe_zero, zero_mul, add_zero]
      show Kf (0, x) = x
      rw [hKf_pos 0 x hle, ht]
      exact Ψ.flow_foot x (hgb x hle)
    · exact hKf_neg 0 x hle
  · show T.toFun (Kf (1, x)) ≤ d
    by_cases hle : d ≤ T.toFun x
    · have ht : g x + ((1 : unitInterval) : ℝ) * (b - g x) = b := by
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
      rw [hKf_pos 1 x hle, ht]
      have h' := Ψ.apply_flow_eq (Ψ.foot x) (Ψ.foot_mem_range x (hgb x hle)) b ⟨hbpos.le, le_rfl⟩
      rw [hg] at h'; linarith only [h', hb]
    · rw [hKf_neg 1 x hle]; exact (not_le.1 hle).le
  · show Kf (s, x) = x
    by_cases hle : d ≤ T.toFun x
    · have heq : T.toFun x = d := le_antisymm hx hle
      have hgq : g x = b := by rw [hg, hb, heq]
      have ht : g x + (s : ℝ) * (b - g x) = g x := by rw [hgq, sub_self, mul_zero, add_zero]
      rw [hKf_pos s x hle, ht]
      exact Ψ.flow_foot x (le_of_eq hgq)
    · exact hKf_neg s x hle

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
