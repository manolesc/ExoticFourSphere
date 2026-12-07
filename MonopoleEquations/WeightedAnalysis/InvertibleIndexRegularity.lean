import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeFixedEquationRegularity
open InnerProductScale

theorem isInvertible_surjective_index_eq_of_regular {E F S S' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [AddCommGroup S] [Module ℝ S]
    [AddCommGroup S'] [Module ℝ S'] (T : E →L[ℝ] F) (Ts : S →ₗ[ℝ] S') (iE : S →ₗ[ℝ] E)
    (iF : S' →ₗ[ℝ] F) (hiE : Function.Injective iE) (hiF : Function.Injective iF)
    (hd : DenseRange iF) (hc : ∀ v, T (iE v) = iF (Ts v))
    (hreg : ∀ x s, T x = iF s → ∃ v, iE v = x) (hT : IsFiniteIndex T) :
    (T.IsInvertible ↔ Function.Bijective Ts) ∧ (Function.Surjective T ↔ Function.Surjective Ts) ∧
      index T = InnerProductScale.algebraicIndex Ts := by
  let f : LinearMap.ker Ts →ₗ[ℝ] T.ker :=
    LinearMap.codRestrict _ (iE ∘ₗ (LinearMap.ker Ts).subtype) (fun v => by
      have := v.2
      rw [LinearMap.mem_ker] at this ⊢
      simp [hc, this])
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hiE (congrArg Subtype.val h)), fun ⟨x, hx⟩ => ?_⟩
    rw [LinearMap.mem_ker] at hx
    obtain ⟨v, rfl⟩ := hreg x 0 (by simpa using hx)
    refine ⟨⟨v, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    apply hiF
    rw [← hc, map_zero]
    exact hx
  let eK := LinearEquiv.ofBijective f hf
  have hle : LinearMap.range Ts ≤ (T.range).comap iF := by
    rintro _ ⟨v, rfl⟩
    exact ⟨iE v, hc v⟩
  let g := (LinearMap.range Ts).mapQ (T.range) iF hle
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H s =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨x, hx⟩ := hq
      obtain ⟨v, rfl⟩ := hreg x s hx
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨v, hiF (by rw [← hc]; exact hx)⟩
  have gsurj : Function.Surjective g := by
    have : IsClosed (T.range : Set F) := hT.isClosed_range
    have := hT.finiteDimensional_cokernel
    let W := (LinearMap.range iF).map (T.range).mkQ
    have hW : IsClosed (W : Set (F ⧸ T.range)) := W.closed_of_finiteDimensional
    have hcont : Continuous (T.range).mkQ := continuous_quot_mk
    have hall : ∀ y : F, (T.range).mkQ y ∈ W := by
      have hsub : closure (Set.range iF) ⊆ (T.range).mkQ ⁻¹' W :=
        (hW.preimage hcont).closure_subset_iff.2 (by
          rintro _ ⟨s, rfl⟩
          exact ⟨iF s, ⟨s, rfl⟩, rfl⟩)
      intro y
      exact hsub (hd y)
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hall y
      exact ⟨Submodule.Quotient.mk s, by simpa [g] using hs⟩
  let eC := LinearEquiv.ofBijective g ⟨ginj, gsurj⟩
  have hinj : Function.Injective T ↔ Function.Injective Ts := by
    rw [← LinearMap.ker_eq_bot (f := Ts), ← Submodule.subsingleton_iff_eq_bot,
      eK.toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot, LinearMap.ker_eq_bot]
    rfl
  have hsurj : Function.Surjective T ↔ Function.Surjective Ts := by
    rw [← LinearMap.range_eq_top (f := Ts), ← Submodule.Quotient.subsingleton_iff,
      eC.toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
    rfl
  refine ⟨?_, hsurj, ?_⟩
  · constructor
    · rintro ⟨A, rfl⟩
      exact ⟨hinj.1 A.injective, hsurj.1 A.surjective⟩
    · intro h
      have h1 : T.ker = ⊥ := LinearMap.ker_eq_bot.2 (hinj.2 h.1)
      have h2 : T.range = ⊤ := LinearMap.range_eq_top.2 (hsurj.2 h.2)
      exact ⟨ContinuousLinearEquiv.ofBijective T h1 h2, ContinuousLinearEquiv.coe_ofBijective T h1 h2⟩
  · unfold index InnerProductScale.algebraicIndex
    rw [eK.finrank_eq, eC.finrank_eq]

end GaugeFixedEquationRegularity
end MonopoleEquations
