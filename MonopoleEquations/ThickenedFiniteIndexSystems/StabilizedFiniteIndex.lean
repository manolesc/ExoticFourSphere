import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedMapDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizedGaugeSystem
open ContinuousLinearMap

section
variable {X Y L' Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def prodSwapInnerEquiv (Y L' H : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L']
    [NormedSpace ℝ L'] [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ((Y × L') × H) ≃L[ℝ] ((Y × H) × L') :=
  ContinuousLinearEquiv.equivOfInverse
    (((fst ℝ Y L' ∘L fst ℝ (Y × L') H).prod (snd ℝ (Y × L') H)).prod (snd ℝ Y L' ∘L fst ℝ (Y × L') H))
    (((fst ℝ Y H ∘L fst ℝ (Y × H) L').prod (snd ℝ (Y × H) L')).prod (snd ℝ Y H ∘L fst ℝ (Y × H) L'))
    (fun p => by simp) (fun p => by simp)

@[simp] theorem prodSwapInnerEquiv_apply (p : (Y × L') × H) : prodSwapInnerEquiv Y L' H p = ((p.1.1, p.2), p.1.2) := rfl

theorem isFiniteRankLimit_zero [Fact ApproximableIsClosedIdeal] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (0 : E →L[ℝ] F).range
  have h0 : (0 : E →L[ℝ] F).range = ⊥ := by
    ext y; simp
  rw [h0]; infer_instance

theorem isFiniteIndex_and_index_eq_finrank_of_surjective {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) (hP : Function.Surjective P)
    (hk : FiniteDimensional ℝ P.ker) : IsFiniteIndex P ∧ index P = Module.finrank ℝ P.ker := by
  have hr : P.range = ⊤ := LinearMap.range_eq_top.2 hP
  have hsub : Subsingleton (F ⧸ P.range) := by
    rw [hr]; infer_instance
  refine ⟨⟨hk, ?_, ?_⟩, ?_⟩
  · rw [hr]; exact isClosed_univ
  · infer_instance
  · simp [index, Module.finrank_zero_of_subsingleton]

theorem isFiniteIndex_stabilized_and_index_eq [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (T0 : X →L[ℝ] Y) (δ : X →L[ℝ] L')
    (P : Λ →L[ℝ] H) (K1 : X →L[ℝ] Y) (K2 : X →L[ℝ] H) (ev : Λ →L[ℝ] Y) (hT : IsFiniteIndex (T0.prod δ))
    (hP : Function.Surjective P) (hk : FiniteDimensional ℝ P.ker) (hK1 : IsFiniteRankLimit K1) (hK2 : IsFiniteRankLimit K2)
    (hev : IsFiniteRankLimit ev) :
    IsFiniteIndex (((T0 ∘L fst ℝ X Λ - K1 ∘L fst ℝ X Λ - ev ∘L snd ℝ X Λ).prod
      (K2 ∘L fst ℝ X Λ + P ∘L snd ℝ X Λ)).prod (δ ∘L fst ℝ X Λ)) ∧
    index (((T0 ∘L fst ℝ X Λ - K1 ∘L fst ℝ X Λ - ev ∘L snd ℝ X Λ).prod
      (K2 ∘L fst ℝ X Λ + P ∘L snd ℝ X Λ)).prod (δ ∘L fst ℝ X Λ)) =
      index (T0.prod δ) + Module.finrank ℝ P.ker := by
  have hA : IndexCalculus := Fact.out
  have hS : IndexStability := Fact.out
  have hC : ApproximableIsClosedIdeal := Fact.out
  obtain ⟨hPF, hPi⟩ := isFiniteIndex_and_index_eq_finrank_of_surjective P hP hk
  obtain ⟨hBF, hBi⟩ := (hA X (Y × L') (T0.prod δ)).2.2.2.2.2 Λ H P hT hPF
  set B := (T0.prod δ).prodMap P with hB
  have he : ((prodSwapInnerEquiv Y L' H : ((Y × L') × H) →L[ℝ] ((Y × H) × L'))).IsInvertible := ⟨prodSwapInnerEquiv Y L' H, rfl⟩
  obtain ⟨heF, hei⟩ := (hA ((Y × L') × H) ((Y × H) × L') ((prodSwapInnerEquiv Y L' H : ((Y × L') × H) →L[ℝ] ((Y × H) × L')))).1 he
  obtain ⟨hEF, hEi⟩ := (hA (X × Λ) ((Y × L') × H) B).2.2.2.2.1 ((Y × H) × L')
    (prodSwapInnerEquiv Y L' H : ((Y × L') × H) →L[ℝ] ((Y × H) × L')) hBF heF
  set Kc : X × Λ →L[ℝ] (Y × H) × L' :=
    (((-1 : ℝ) • (K1 ∘L fst ℝ X Λ + ev ∘L snd ℝ X Λ)).prod (K2 ∘L fst ℝ X Λ)).prod 0 with hKc
  have hKcC : IsFiniteRankLimit Kc := by
    have h1 : IsFiniteRankLimit (K1 ∘L fst ℝ X Λ) := (hC (X × Λ) X Y).2.2.2.2.2.1 K1 (fst ℝ X Λ) hK1
    have h2 : IsFiniteRankLimit (ev ∘L snd ℝ X Λ) := (hC (X × Λ) Λ Y).2.2.2.2.2.1 ev (snd ℝ X Λ) hev
    have h3 := (hC (X × Λ) Y Y).2.2.1 (-1) _ ((hC (X × Λ) Y Y).2.1 _ _ h1 h2)
    have h4 : IsFiniteRankLimit (K2 ∘L fst ℝ X Λ) := (hC (X × Λ) X H).2.2.2.2.2.1 K2 (fst ℝ X Λ) hK2
    have h5 := (hC (X × Λ) Y H).2.2.2.2.2.2.1 _ _ h3 h4
    exact (hC (X × Λ) (Y × H) L').2.2.2.2.2.2.1 _ _ h5 isFiniteRankLimit_zero
  have hKcK : IsCompactOperator Kc := (hC (X × Λ) ((Y × H) × L') ((Y × H) × L')).2.2.2.2.2.2.2.1 Kc hKcC
  obtain ⟨hF, hi⟩ := (hS (X × Λ) ((Y × H) × L') _ hEF).2.1 Kc hKcK
  have heq : ((T0 ∘L fst ℝ X Λ - K1 ∘L fst ℝ X Λ - ev ∘L snd ℝ X Λ).prod
      (K2 ∘L fst ℝ X Λ + P ∘L snd ℝ X Λ)).prod (δ ∘L fst ℝ X Λ) =
      (prodSwapInnerEquiv Y L' H : ((Y × L') × H) →L[ℝ] ((Y × H) × L')) ∘L B + Kc := by
    refine ContinuousLinearMap.ext fun (p : X × Λ) => ?_
    obtain ⟨v, η⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [hKc, hB] <;> abel
  rw [heq]
  refine ⟨hF, ?_⟩
  rw [hi, hEi, hei, hBi, hPi]
  ring
end

end StabilizedGaugeSystem
end MonopoleEquations
