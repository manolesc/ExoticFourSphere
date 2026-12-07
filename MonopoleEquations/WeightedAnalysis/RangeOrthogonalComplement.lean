import MonopoleEquations.WeightedAnalysis.RangeSupSpanCriterion
import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RangeComplementSpanning
open InnerProductScale

section
variable {SX SY SW SV SL : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SL] [Module ℝ SL]

def rangeOrthogonalComplement (σY : InnerProductScale SY) (D : SX →ₗ[ℝ] SY) : Submodule ℝ SY where
  carrier := {κ | ∀ x, σY.innerForm 0 (D x) κ = 0}
  add_mem' := by
    intro a b ha hb x
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [ha x, hb x]
  zero_mem' := by intro x; simp
  smul_mem' := by
    intro c a ha x
    simp only [Set.mem_ofPred_eq] at ha
    simp [ha x]

theorem mem_rangeOrthogonalComplement (σY : InnerProductScale SY) (D : SX →ₗ[ℝ] SY) (κ : SY) : κ ∈ rangeOrthogonalComplement σY D ↔ ∀ x, σY.innerForm 0 (D x) κ = 0 :=
  Iff.rfl

variable (σX : InnerProductScale SX) (σY : InnerProductScale SY) (σW : InnerProductScale SW) (σM : InnerProductScale SV)
  (T : SX →ₗ[ℝ] SW) (Ts : SW →ₗ[ℝ] SX) (pY : SW →ₗ[ℝ] SY) (pM : SW →ₗ[ℝ] SV)
  (iY : SY →ₗ[ℝ] SW) (iM : SV →ₗ[ℝ] SW) (D : SX →ₗ[ℝ] SY)

theorem exists_sub_mem_rangeOrthogonalComplement (d : SL →ₗ[ℝ] SX) (hD : ∀ v, D v = pY (T v))
    (hadj : ∀ x w, σW.innerForm 0 (T x) w = σX.innerForm 0 x (Ts w)) (hs : OrthogonalSplitting σW σY σM pY pM iY iM)
    (hc : IsCompl (LinearMap.range T) (LinearMap.ker Ts)) (hd : ∀ ξ, pY (T (d ξ)) = 0)
    (hsur : Function.Surjective fun ξ => pM (T (d ξ))) (y : SY) :
    ∃ v, y - D v ∈ rangeOrthogonalComplement σY D := by
  have hyW : iY y ∈ LinearMap.range T ⊔ LinearMap.ker Ts := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, ν, hν, hsum⟩ := Submodule.mem_sup.1 hyW
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 ha
  have hTs : Ts ν = 0 := LinearMap.mem_ker.1 hν
  have horth : ∀ x, σW.innerForm 0 (T x) ν = 0 := fun x => by rw [hadj, hTs, map_zero]
  have hTd : ∀ ξ, T (d ξ) = iM (pM (T (d ξ))) := fun ξ => by
    have := hs.incl_proj_add_incl_proj (T (d ξ)); rw [hd ξ, map_zero, zero_add] at this; exact this.symm
  have hpM : pM ν = 0 := by
    obtain ⟨ξ, hξ⟩ := hsur (pM ν)
    simp only at hξ
    apply σM.eq_zero_of_inner_self_eq_zero
    have := horth (d ξ)
    rw [hTd ξ, hs.isOrderZeroWithAdjoint_right.inner_apply_eq_inner_adjoint, hξ] at this
    exact this
  have hν' : ν = iY (pY ν) := by
    have := hs.incl_proj_add_incl_proj ν; rw [hpM, map_zero, add_zero] at this; exact this.symm
  refine ⟨v, ?_⟩
  have hy : y = D v + pY ν := by
    have := congrArg pY hsum
    rw [hs.proj_left_incl_left, map_add, ← hD] at this; exact this.symm
  rw [hy, add_sub_cancel_left, mem_rangeOrthogonalComplement]
  intro x
  rw [hD, σY.inner_symm, ← hs.isOrderZeroWithAdjoint_left.inner_apply_eq_inner_adjoint, ← hν', σW.inner_symm, horth]

theorem finiteDimensional_rangeOrthogonalComplement (hD : ∀ v, D v = pY (T v))
    (hadj : ∀ x w, σW.innerForm 0 (T x) w = σX.innerForm 0 x (Ts w)) (hs : OrthogonalSplitting σW σY σM pY pM iY iM)
    (hfin : FiniteDimensional ℝ (LinearMap.ker Ts)) : FiniteDimensional ℝ (rangeOrthogonalComplement σY D) := by
  have hmem : ∀ κ : rangeOrthogonalComplement σY D, (iY ∘ₗ (rangeOrthogonalComplement σY D).subtype) κ ∈ LinearMap.ker Ts := by
    intro κ
    rw [LinearMap.mem_ker]
    apply σX.eq_zero_of_inner_self_eq_zero
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [← hadj, σW.inner_symm, hs.isOrderZeroWithAdjoint_left.inner_apply_eq_inner_adjoint, ← hD, σY.inner_symm]
    exact κ.2 _
  refine FiniteDimensional.of_injective (LinearMap.codRestrict (LinearMap.ker Ts) _ hmem) ?_
  intro a b h
  have := congrArg (fun z : LinearMap.ker Ts => pY (z : SW)) h
  simp only [LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, hs.proj_left_incl_left] at this
  exact Subtype.ext this

theorem span_eq_top_of_forall_inner_eq_zero {α : Type} (K : Submodule ℝ SY) [FiniteDimensional ℝ K] (κ : α → K)
    (horth : ∀ y : K, (∀ a, σY.innerForm 0 (κ a : SY) (y : SY) = 0) → y = 0) :
    Submodule.span ℝ (Set.range κ) = ⊤ := by
  by_contra hne
  have hlt := Submodule.finrank_lt hne
  let B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := (σY.innerForm 0).compl₁₂ K.subtype K.subtype
  let Φ : K →ₗ[ℝ] Module.Dual ℝ (Submodule.span ℝ (Set.range κ)) :=
    (B.domRestrict (Submodule.span ℝ (Set.range κ))).flip
  have hΦ : LinearMap.ker Φ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Subspace.dual_finrank_eq]; exact hlt)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hΦ
  exact hy0 (horth y fun a => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨κ a, Submodule.subset_span ⟨a, rfl⟩⟩
    simpa [Φ, B] using this)

theorem exists_fin_span_comp_eq_top {α : Type} (K : Submodule ℝ SY) [FiniteDimensional ℝ K] (κ : α → K)
    (h : Submodule.span ℝ (Set.range κ) = ⊤) :
    ∃ (n : ℕ) (a : Fin n → α), Submodule.span ℝ (Set.range (κ ∘ a)) = ⊤ := by
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range κ)
  have : Finite t := hli.finite_of_isNoetherian
  let e := Finite.equivFin t
  have hpre : ∀ j, ∃ a, κ a = (e.symm j : K) := fun j => hts (e.symm j).2
  choose a ha using hpre
  refine ⟨Nat.card t, a, ?_⟩
  rw [eq_top_iff, ← h, ← hspan]
  apply Submodule.span_mono
  intro x hx
  refine ⟨e ⟨x, hx⟩, ?_⟩
  rw [Function.comp_apply, ha, Equiv.symm_apply_apply]

theorem exists_fin_forall_exists_add_sum_of_orthogonal (d : SL →ₗ[ℝ] SX) (hD : ∀ v, D v = pY (T v))
    (hadj : ∀ x w, σW.innerForm 0 (T x) w = σX.innerForm 0 x (Ts w)) (hs : OrthogonalSplitting σW σY σM pY pM iY iM)
    (hc : IsCompl (LinearMap.range T) (LinearMap.ker Ts)) (hfin : FiniteDimensional ℝ (LinearMap.ker Ts))
    (hd : ∀ ξ, pY (T (d ξ)) = 0) (hsur : Function.Surjective fun ξ => pM (T (d ξ)))
    (α : Type) (w : α → SY)
    (horth : ∀ y, (∀ v, σY.innerForm 0 (D v) y = 0) → (∀ a, σY.innerForm 0 (w a) y = 0) → y = 0) :
    ∃ (n : ℕ) (a : Fin n → α), ∀ y, ∃ (v : SX) (c : RealCoordinateSpace n), y = D v + ∑ j, c j • w (a j) := by
  have := finiteDimensional_rangeOrthogonalComplement σX σY σW σM T Ts pY pM iY iM D hD hadj hs hfin
  have hdec := exists_sub_mem_rangeOrthogonalComplement σX σY σW σM T Ts pY pM iY iM D d hD hadj hs hc hd hsur
  choose v hv using fun a => hdec (w a)
  set κ : α → rangeOrthogonalComplement σY D := fun a => ⟨w a - D (v a), hv a⟩ with hκ
  have htop : Submodule.span ℝ (Set.range κ) = ⊤ := by
    refine span_eq_top_of_forall_inner_eq_zero σY _ κ fun y hy => ?_
    have h0 := horth (y : SY) (fun x => y.2 x) (fun a => ?_)
    · exact Subtype.ext h0
    · have e1 := hy a
      have e2 := y.2 (v a)
      have : w a = D (v a) + (κ a : SY) := by simp [hκ]
      rw [this, map_add, LinearMap.add_apply, e1, e2, add_zero]
  obtain ⟨n, a, ha⟩ := exists_fin_span_comp_eq_top _ κ htop
  refine ⟨n, a, fun y => ?_⟩
  obtain ⟨u₀, hv0⟩ := hdec y
  have hm : (⟨y - D u₀, hv0⟩ : rangeOrthogonalComplement σY D) ∈ Submodule.span ℝ (Set.range (κ ∘ a)) := by
    rw [ha]; exact Submodule.mem_top
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
  have hc2 := congrArg Subtype.val hc'
  simp only [Submodule.coe_sum, Submodule.coe_smul, Function.comp_apply, hκ] at hc2
  refine ⟨u₀ - ∑ j, c j • v (a j), WithLp.toLp 2 c, ?_⟩
  simp only [map_sub, map_sum, map_smul]
  simp only [smul_sub, Finset.sum_sub_distrib] at hc2
  rw [sub_eq_iff_eq_add] at hc2
  rw [hc2]
  abel
end
end RangeComplementSpanning
end MonopoleEquations
