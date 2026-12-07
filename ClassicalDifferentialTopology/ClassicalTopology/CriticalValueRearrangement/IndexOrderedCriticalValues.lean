import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RearrangementExistence
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldWithoutConnectingTrajectories
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.InversionCount

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

universe u

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

theorem exists_swap_criticalValues (ξ : C.GradientLikeInteriorVectorField T.toFun) {x y : C.total} (hx : x ∈ T.criticalSet) (hy : y ∈ T.criticalSet)
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : b₀ < 1) (hxv : T.toFun x ∈ Ioo a₀ b₀) (hyv : T.toFun y ∈ Ioo a₀ b₀)
    (hlt : T.toFun x < T.toFun y) (honly : ∀ z ∈ T.criticalSet, T.toFun z ∈ Ioo a₀ b₀ → z = x ∨ z = y)
    (hind : T.index y hy ≤ T.index x hx) (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ T' : C.NondegenerateHeightFunction, ∃ _ξ' : C.GradientLikeInteriorVectorField T'.toFun,
      T'.criticalSet = T.criticalSet ∧ (∀ z (hz : z ∈ T.criticalSet) (hz' : z ∈ T'.criticalSet), T'.index z hz' = T.index z hz) ∧
      T'.toFun y < T'.toFun x ∧ T'.toFun x ∈ Ioo (T.toFun x) (T.toFun y) ∧ T'.toFun y ∈ Ioo (T.toFun x) (T.toFun y) ∧
      (∀ z ∈ T.criticalSet, z ≠ x → z ≠ y → T'.toFun z = T.toFun z) ∧ (∀ w, T.toFun w ∉ Ioo a₀ b₀ → T'.toFun w = T.toFun w) := by
  have hxy : x ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨ξ₁, -, hK₁, hK₂⟩ :=
    T.exists_gradientLikeField_noConnectingTrajectory ξ hx hy ha₀ hb₀ hxv hyv hlt honly hind htrans
  set a := (T.toFun x + 2 * T.toFun y) / 3 with ha
  set a' := (2 * T.toFun x + T.toFun y) / 3 with ha'
  have haI : a ∈ Ioo (T.toFun x) (T.toFun y) := ⟨by rw [ha]; linarith, by rw [ha]; linarith⟩
  have ha'I : a' ∈ Ioo (T.toFun x) (T.toFun y) := ⟨by rw [ha']; linarith, by rw [ha']; linarith⟩
  have haw : a ∈ Ioo a₀ b₀ := ⟨hxv.1.trans haI.1, haI.2.trans hyv.2⟩
  have ha'w : a' ∈ Ioo a₀ b₀ := ⟨hxv.1.trans ha'I.1, ha'I.2.trans hyv.2⟩
  have haa' : a ≠ a' := by rw [ha, ha']; intro h; linarith
  obtain ⟨T', hcrit, hfx, hfy, hother, hout, -, hidx, hgl, -⟩ :=
    T.exists_rearrangement ξ₁ hx hy hxy ha₀ hb₀ hxv hyv honly hK₁ hK₂ haw ha'w haa'
  refine ⟨T', ⟨ξ₁.vectorField, ξ₁.contMDiff_vectorField, hgl⟩, hcrit, hidx, ?_, ?_, ?_, hother, hout⟩
  · rw [hfx, hfy, ha, ha']; linarith
  · rw [hfx]; exact haI
  · rw [hfy]; exact ha'I

theorem exists_reordered_index_le_of_lt (ξ : C.GradientLikeInteriorVectorField T.toFun) (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ T' : C.NondegenerateHeightFunction, ∃ _ξ' : C.GradientLikeInteriorVectorField T'.toFun,
      ∃ hcrit : T'.criticalSet = T.criticalSet,
      (∀ z (hz : z ∈ T.criticalSet), T'.index z (hcrit ▸ hz) = T.index z hz) ∧
      ∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet), T'.toFun x < T'.toFun y → T.index x hx ≤ T.index y hy := by
  classical
  set k : C.total → ℕ := fun z => if hz : z ∈ T.criticalSet then T.index z hz else 0 with hk
  have hS : T.criticalSet.Finite := T.finite_criticalSet
  suffices main : ∀ N (T' : C.NondegenerateHeightFunction) (_ξ' : C.GradientLikeInteriorVectorField T'.toFun) (hcrit : T'.criticalSet = T.criticalSet),
      (∀ z (hz : z ∈ T.criticalSet), T'.index z (hcrit ▸ hz) = k z) →
      Inversion.inversionCount hS T'.toFun k ≤ N →
      ∃ T'' : C.NondegenerateHeightFunction, ∃ _ξ'' : C.GradientLikeInteriorVectorField T''.toFun, ∃ hcrit' : T''.criticalSet = T.criticalSet,
        (∀ z (hz : z ∈ T.criticalSet), T''.index z (hcrit' ▸ hz) = k z) ∧
        ∀ x ∈ T.criticalSet, ∀ y ∈ T.criticalSet, T''.toFun x < T''.toFun y → k x ≤ k y by
    obtain ⟨T'', ξ'', hcrit', hidx, hord⟩ := main _ T ξ rfl (fun z hz => by simp [hk, hz]) le_rfl
    refine ⟨T'', ξ'', hcrit', fun z hz => by rw [hidx z hz]; simp [hk, hz], fun x hx y hy hlt => ?_⟩
    have := hord x hx y hy hlt
    simpa [hk, hx, hy] using this
  intro N
  induction N with
  | zero =>
    intro T' ξ' hcrit hidx hinv
    exact ⟨T', ξ', hcrit, hidx, fun x hx y hy hlt =>
      Inversion.le_of_inversionCount_eq_zero (Nat.le_zero.1 hinv) hx hy hlt⟩
  | succ N ih =>
    intro T' ξ' hcrit hidx hinv
    by_cases h0 : Inversion.inversionCount hS T'.toFun k = 0
    · exact ⟨T', ξ', hcrit, hidx, fun x hx y hy hlt => Inversion.le_of_inversionCount_eq_zero h0 hx hy hlt⟩
    obtain ⟨x, hx, y, hy, hxy, hkyx, hadj⟩ := Inversion.exists_adjacent_inversion h0
    have hinj : InjOn T'.toFun T.criticalSet := by rw [← hcrit]; exact T'.injOn_criticalPoints
    have h01 : ∀ z ∈ T.criticalSet, T'.toFun z ∈ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨T'.toFun_pos_of_mem_criticalSet (hcrit ▸ hz), T'.toFun_lt_one_of_mem_criticalSet (hcrit ▸ hz)⟩
    obtain ⟨a₀, b₀, ha₀, hax, hyb, hb₁, honly⟩ := Inversion.exists_isolating_interval hS hinj h01 hx hy hadj
    have hx' : x ∈ T'.criticalSet := hcrit ▸ hx
    have hy' : y ∈ T'.criticalSet := hcrit ▸ hy
    have hind : T'.index y hy' ≤ T'.index x hx' := by
      rw [hidx x hx, hidx y hy]; exact hkyx.le
    obtain ⟨T₁, ξ₁, hcrit₁, hidx₁, hyx₁, hxI, hyI, hother, -⟩ :=
      T'.exists_swap_criticalValues ξ' hx' hy' ha₀ hb₁ ⟨hax, hxy.trans hyb⟩ ⟨hax.trans hxy, hyb⟩ hxy
        (fun z hz hzI => honly z (hcrit ▸ hz) hzI) hind htrans
    have hcrit₁' : T₁.criticalSet = T.criticalSet := hcrit₁.trans hcrit
    have hidx₁' : ∀ z (hz : z ∈ T.criticalSet), T₁.index z (hcrit₁' ▸ hz) = k z := fun z hz => by
      rw [hidx₁ z (hcrit ▸ hz), hidx z hz]
    have hinj₁ : InjOn T₁.toFun T.criticalSet := by rw [← hcrit₁']; exact T₁.injOn_criticalPoints
    have hdrop := Inversion.inversionCount_swap_add_one (hS := hS) (k := k) hinj hx hy hxy hkyx hadj
      (v' := T₁.toFun) (fun z hz hzx hzy => hother z (hcrit ▸ hz) hzx hzy) hyx₁
      (fun z hz hzx hzy => ⟨fun h => ⟨h.trans hyI.1, h.trans hxI.1⟩, fun h => ⟨hxI.2.trans h, hyI.2.trans h⟩⟩)
    exact ih T₁ ξ₁ hcrit₁' hidx₁' (by omega)

theorem exists_reordered_lt_of_index_lt (ξ : C.GradientLikeInteriorVectorField T.toFun) (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ T' : C.NondegenerateHeightFunction, ∃ _ξ' : C.GradientLikeInteriorVectorField T'.toFun,
      ∃ hcrit : T'.criticalSet = T.criticalSet,
      (∀ z (hz : z ∈ T.criticalSet), T'.index z (hcrit ▸ hz) = T.index z hz) ∧
      ∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet), T.index x hx < T.index y hy → T'.toFun x < T'.toFun y := by
  obtain ⟨T', ξ', hcrit, hidx, hord⟩ := T.exists_reordered_index_le_of_lt ξ htrans
  refine ⟨T', ξ', hcrit, hidx, fun x hx y hy hlt => ?_⟩
  rcases lt_trichotomy (T'.toFun x) (T'.toFun y) with h | h | h
  · exact h
  · have : x = y := T'.injOn_criticalPoints (hcrit ▸ hx : x ∈ T'.criticalSet) (hcrit ▸ hy : y ∈ T'.criticalSet) h
    subst this; exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt.2 (hord y hy x hx h))

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
