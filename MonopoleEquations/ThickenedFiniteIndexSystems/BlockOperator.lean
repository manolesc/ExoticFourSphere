import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_of_finiteDimensional_domain [Fact ApproximableIsClosedIdeal] [FiniteDimensional ℝ E] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inl ‹_›))

theorem isFiniteRankLimit_of_finiteDimensional_codomain [Fact ApproximableIsClosedIdeal] [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inr ‹_›))

theorem isFiniteRankLimit_comp_left [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_right [Fact ApproximableIsClosedIdeal] {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

theorem isFiniteRankLimit_neg [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg]; exact isFiniteRankLimit_add h (isFiniteRankLimit_neg h')

theorem isFiniteRankLimit_zero [Fact ApproximableIsClosedIdeal] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  simpa using isFiniteRankLimit_comp_right (0 : E →L[ℝ] RealCoordinateSpace 0) (isFiniteRankLimit_of_finiteDimensional_domain (0 : RealCoordinateSpace 0 →L[ℝ] F))

theorem isFiniteRankLimit_prod [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

def blockOperator {m n : ℕ} (B : E →L[ℝ] F) (K : RealCoordinateSpace m →L[ℝ] F) (P : E →L[ℝ] RealCoordinateSpace n) :
    (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n) :=
  (B ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m) + K ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace m)).prod
    (P ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m))

@[simp] theorem blockOperator_apply {m n : ℕ} (B : E →L[ℝ] F) (K : RealCoordinateSpace m →L[ℝ] F) (P : E →L[ℝ] RealCoordinateSpace n)
    (x : E) (v : RealCoordinateSpace m) : blockOperator B K P (x, v) = (B x + K v, P x) := rfl

theorem isFiniteRankLimit_blockOperator_sub_stabilization [Fact ApproximableIsClosedIdeal] {m n : ℕ} (B : E →L[ℝ] F) (K : RealCoordinateSpace m →L[ℝ] F)
    (P : E →L[ℝ] RealCoordinateSpace n) : IsFiniteRankLimit (blockOperator B K P - stabilization B m n) := by
  have e : blockOperator B K P - stabilization B m n = (K ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace m)).prod
      (P ∘L ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m)) := by
    refine ContinuousLinearMap.ext fun ⟨x, v⟩ => ?_
    simp [stabilization]
  rw [e]
  exact isFiniteRankLimit_prod (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_of_finiteDimensional_domain K)) (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_of_finiteDimensional_codomain P))

theorem blockOperator_isInvertible_of_isCompl {m n : ℕ} (B : E →L[ℝ] F) (C : Submodule ℝ F)
    (hC : IsCompl (LinearMap.range (B : E →ₗ[ℝ] F)) C) (eC : RealCoordinateSpace m ≃L[ℝ] C)
    (p : E →L[ℝ] LinearMap.ker (B : E →ₗ[ℝ] F))
    (hp : ∀ x : LinearMap.ker (B : E →ₗ[ℝ] F), p x = x)
    (eN : LinearMap.ker (B : E →ₗ[ℝ] F) ≃L[ℝ] RealCoordinateSpace n) :
    (blockOperator B (C.subtypeL ∘L (eC : RealCoordinateSpace m →L[ℝ] C)) ((eN : _ →L[ℝ] RealCoordinateSpace n) ∘L p)).IsInvertible := by
  set T := blockOperator B (C.subtypeL ∘L (eC : RealCoordinateSpace m →L[ℝ] C)) ((eN : _ →L[ℝ] RealCoordinateSpace n) ∘L p) with hT
  have hker : ∀ z, T z = 0 → z = 0 := by
    rintro ⟨x, v⟩ hz
    simp only [hT, blockOperator_apply, Prod.mk_eq_zero] at hz
    obtain ⟨h1, h2⟩ := hz
    have hc : ((eC v : C) : F) = -B x := by
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        ContinuousLinearEquiv.coe_coe] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hmem : ((eC v : C) : F) ∈ LinearMap.range (B : E →ₗ[ℝ] F) ⊓ C := by
      refine ⟨?_, (eC v).2⟩
      rw [hc]; exact Submodule.neg_mem _ ⟨x, rfl⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hv : v = 0 := by
      have : eC v = 0 := Subtype.ext hmem
      simpa using this
    have hBx : B x = 0 := by rw [hmem] at hc; exact neg_eq_zero.1 hc.symm
    have hx : x ∈ LinearMap.ker (B : E →ₗ[ℝ] F) := hBx
    have hpx : p x = 0 := by
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe] at h2
      simpa using h2
    have : (⟨x, hx⟩ : LinearMap.ker (B : E →ₗ[ℝ] F)) = 0 := by rw [← hp ⟨x, hx⟩]; exact hpx
    simp only [Prod.mk_eq_zero]
    exact ⟨congrArg Subtype.val this, hv⟩
  have hsurj : ∀ y, ∃ z, T z = y := by
    rintro ⟨y, w⟩
    have hy : y ∈ LinearMap.range (B : E →ₗ[ℝ] F) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨r, ⟨x0, rfl⟩, c, hc, hrc⟩ := Submodule.mem_sup.1 hy
    refine ⟨(x0 - (p x0 : E) + (eN.symm w : E), eC.symm ⟨c, hc⟩), ?_⟩
    have k1 : B (p x0 : E) = 0 := (p x0).2
    have k2 : B (eN.symm w : E) = 0 := (eN.symm w).2
    have k3 : p (p x0 : E) = p x0 := hp _
    have k4 : p (eN.symm w : E) = eN.symm w := hp _
    simp only [hT, blockOperator_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe, map_add, map_sub, k1, k2, k3, k4,
      ContinuousLinearEquiv.apply_symm_apply, sub_zero, add_zero, sub_self, zero_add]
    rw [← hrc]; rfl
  have hbij : Function.Bijective T :=
    ⟨(injective_iff_map_eq_zero T).2 hker, fun y => hsurj y⟩
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2), rfl⟩

end OrientationActionSignComplex
end MonopoleEquations
