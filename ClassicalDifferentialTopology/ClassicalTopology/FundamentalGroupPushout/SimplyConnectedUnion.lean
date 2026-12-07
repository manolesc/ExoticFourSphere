import ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupPushout.OpenCoverPushoutEquiv

noncomputable section

open Set

namespace ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion

lemma FundamentalGroup.eq_one_of_simplyConnectedSpace {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (y : Y) (g : FundamentalGroup Y y) : g = 1 :=
  Subsingleton.elim (α := Path.Homotopic.Quotient y y) _ _

theorem simplyConnectedSpace_of_isOpen_union {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hconn : IsPathConnected (U ∩ V))
    [hUs : SimplyConnectedSpace U] [hVs : SimplyConnectedSpace V] : SimplyConnectedSpace X := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hUpc : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr (by haveI := hUs; infer_instance)
  have hVpc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr (by haveI := hVs; infer_instance)
  let W : Bool → Set X := fun b => cond b U V
  have hWo : ∀ b, IsOpen (W b) := by rintro (_ | _); exacts [hV, hU]
  have hcov : ⋃ b, W b = univ := by
    rw [← hUV]; ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨(_ | _), h⟩; exacts [Or.inr h, Or.inl h]
    · rintro (h | h); exacts [⟨true, h⟩, ⟨false, h⟩]
  have hCW : ∀ b, U ∩ V ⊆ W b := by rintro (_ | _); exacts [inter_subset_right, inter_subset_left]
  have hWC : ∀ i j, i ≠ j → W i ∩ W j ⊆ U ∩ V := by
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact fun x hx => ⟨hx.2, hx.1⟩
    · exact fun x hx => hx
    · exact (h rfl).elim
  have hW : ∀ b, IsPathConnected (W b) := by rintro (_ | _); exacts [hVpc, hUpc]
  let D : OpenCoverWithCommonSet X Bool := ⟨W, U ∩ V, x₀, hWo, hcov, hCW, hWC, hconn, hW, hx₀⟩
  have hG : ∀ b (g : FundamentalGroup (W b) ⟨x₀, hCW b hx₀⟩), g = 1 := by
    rintro (_ | _) g
    · exact @FundamentalGroup.eq_one_of_simplyConnectedSpace V _ hVs _ g
    · exact @FundamentalGroup.eq_one_of_simplyConnectedSpace U _ hUs _ g
  have htriv : ∀ g : FundamentalGroup X x₀, g = 1 := by
    intro g
    obtain ⟨p, rfl⟩ := D.bijective_pushoutToFundamentalGroup.2 g
    have hof : ∀ b (g' : FundamentalGroup (W b) ⟨x₀, hCW b hx₀⟩),
        pushoutToFundamentalGroup D.openSet D.commonSet D.commonSet_subset_openSet D.basepoint D.basepoint_mem_commonSet (Monoid.PushoutI.of b g') = 1 :=
      fun b g' => by rw [hG b g', map_one, map_one]
    induction p using Monoid.PushoutI.induction_on with
    | of b g' => exact hof b g'
    | base h => rw [← Monoid.PushoutI.of_apply_eq_base _ true]; exact hof true _
    | mul x y hx hy => rw [map_mul, hx, hy, mul_one]
  have hX : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hUV]
    exact hUpc.union hVpc ⟨x₀, hx₀⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hX, fun x γ => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀ (X := X)
  have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = (1 : FundamentalGroup X x) :=
    e.injective (by rw [htriv (e _), map_one])
  exact Quotient.exact this

end ClassicalDifferentialTopology.ClassicalTopology.FundamentalGroupOfUnion
