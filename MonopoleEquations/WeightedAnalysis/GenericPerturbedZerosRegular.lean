import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace GaugeSystemPerturbation
open ScaledGaugeSliceSystem ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem isEquivariantPerturbation_of_subset {𝒢 : ParametrizedGaugeSystem X Y L L' G} {O O' : Set (ℝ × X)} {σ : ℝ → X → Y} (h : 𝒢.IsEquivariantPerturbation O σ)
    (hO : O' ⊆ O) : 𝒢.IsEquivariantPerturbation O' σ :=
  ⟨h.contDiffOn.mono hO, fun t x g hx => h.apply_action_eq t x g (hO hx), fun t x hx => h.isFiniteRankLimit_fderiv t x (hO hx)⟩

theorem isOpenInvariant_inter {𝒢 : ParametrizedGaugeSystem X Y L L' G} {O O' : Set (ℝ × X)} (h : 𝒢.IsOpenInvariant O) (h' : 𝒢.IsOpenInvariant O') :
    𝒢.IsOpenInvariant (O ∩ O') :=
  ⟨h.1.inter h'.1, fun t x g hx => ⟨h.2 t x g hx.1, h'.2 t x g hx.2⟩⟩

theorem mem_zeroSet_withFieldEquation_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) (F : ℝ → X → Y) (O : Set (ℝ × X)) (z : ℝ × X) :
    z ∈ (𝒢.withFieldEquation F O).zeroSet ↔ z ∈ O ∧ F z.1 z.2 = 0 := Iff.rfl

theorem exists_linearizedEquation_add_sum_of_action [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L']
    [Fact OrbitDirectionsEquivariant] {𝒢 : ParametrizedGaugeSystem X Y L L' G} (hv : 𝒢.IsAdmissible) {n : ℕ} (σ : Fin n → ℝ → X → Y)
    (heq : ∀ j t x g, σ j t (𝒢.action t g x) = 𝒢.equationAction g (σ j t x)) (t : ℝ) (x : X) (hx : (t, x) ∈ 𝒢.domain) (g : G)
    (hs : ∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = 𝒢.linearizedEquation t (𝒢.action t g x) v + ∑ j, c j • σ j t (𝒢.action t g x)) :
    ∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ j t x := by
  intro y
  obtain ⟨v, c, hvc⟩ := hs (𝒢.equationAction g y)
  have hT := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hv).2.2.2.2 t x hx).2 g |>.2
  have hDF : ∀ w, 𝒢.linearizedEquation t (𝒢.action t g x) w = 𝒢.equationAction g (𝒢.linearizedEquation t x ((𝒢.configurationAction g).symm w)) := by
    intro w
    have := congrArg (fun T : X →L[ℝ] Y × L' => (T w).1) hT
    simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using this
  refine ⟨(𝒢.configurationAction g).symm v, c, ?_⟩
  apply (𝒢.equationAction g).injective
  rw [hvc, hDF, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heq, map_smul]

end GaugeSystemPerturbation

open ScaledGaugeSliceSystem ParametrizedGaugeSystem GaugeSystemPerturbation in
theorem genericPerturbedZerosRegular_holds [Fact ExistsOrientedCompletion] [Fact AeSmallPerturbationRegular] [Fact PerturbedZeroSeqCompact] [Fact SliceCompletionGaugeFixing] [Fact SpanningSmoothIffCompleted]
    [Fact OrbitDirectionsEquivariant] [Fact PerturbationExtendsToCompletion] [Fact RegularZerosCorrespond] : GenericPerturbedZerosRegular := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hG t ht n N DN O ε hD hS
  obtain ⟨hV, hsc, G, _, 𝒢, val, R, hR, hGood, hind⟩ := (Fact.out : ExistsOrientedCompletion) SX SY SL SV SA ST 𝒮 hG
  have hJ : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJo : IsOpen (Ioo (-1 : ℝ) 2) := isOpen_Ioo
  have hext := (Fact.out : PerturbationExtendsToCompletion) SX SY SL SV SA ST 𝒮 hV _ G 𝒢 val hR hJo
  have hPert : ∀ j, 𝒢.IsEquivariantPerturbation univ (𝒮.completedPerturbation (N j)) := fun j => (hext.1 _ _ (hD.perturbation_admissible j)).1
  have hpι : ∀ j t u, 𝒮.completedPerturbation (N j) t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel 7 (N j t u) :=
    fun j => (hext.1 _ _ (hD.perturbation_admissible j)).2.1
  have hdom : 𝒢.IsOpenInvariant (𝒮.completedDomain O) := (hext.2 O hD.isInvariantOpenDomain).1
  have hΩ : 𝒢.IsOpenInvariant 𝒢.domain := ⟨hGood.isAdmissible.isOpen_domain, fun t x g h => hGood.isAdmissible.act_mem_domain t x g h⟩
  have hirr := hG.isIrreducible
  have hseq : ∀ (x : ℕ → 𝒮.configScale.CompletedLevel (7 + 1)) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n), (∀ i, (t, x i) ∈ 𝒢.domain ∩ 𝒮.completedDomain O ∧
      ‖l i‖ < ε ∧ 𝒢.fieldEquation t (x i) = ∑ j, l i j • 𝒮.completedPerturbation (N j) t (x i)) → Tendsto l atTop (𝓝 l₀) → ‖l₀‖ < ε →
      ∃ (φ : ℕ → ℕ) (g : ℕ → G) (x₀ : 𝒮.configScale.CompletedLevel (7 + 1)), StrictMono φ ∧ (t, x₀) ∈ 𝒢.domain ∩ 𝒮.completedDomain O ∧
        Tendsto (fun i => 𝒢.action t (g i) (x (φ i))) atTop (𝓝 x₀) := by
    intro x l l₀ hx hl _
    obtain ⟨φ, γ, x₀, hφ, hz, hlim⟩ := (Fact.out : PerturbedZeroSeqCompact) SX SY SL SV SA ST 𝒮 hV _ G 𝒢 val hR hJo n N DN O
      hD.perturbation_admissible hD.isInvariantOpenDomain hirr {t} ε (singleton_subset_iff.2 hJ) hD.isPerturbedZeroCompact (fun _ => t) l x t l₀
      (fun i => ⟨rfl, (hx i).2.1, (mem_zeroSet_withFieldEquation_iff _ _ _ _).2 ⟨(hx i).1, sub_eq_zero.2 (hx i).2.2⟩⟩) rfl
      tendsto_const_nhds hl
    exact ⟨φ, γ, x₀, hφ, ((mem_zeroSet_withFieldEquation_iff _ _ _ _).1 hz).1, hlim⟩
  have hspan : ∀ x, (t, x) ∈ 𝒢.domain ∩ 𝒮.completedDomain O → 𝒢.fieldEquation t x = 0 → ∀ y, ∃ (v : 𝒮.configScale.CompletedLevel (7 + 1)) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t x v + ∑ j, c j • 𝒮.completedPerturbation (N j) t x := by
    intro x hx hF0
    have hZ : (t, x) ∈ 𝒢.zeroSet := ⟨hx.1, hF0⟩
    obtain ⟨γ, u, hγ, hu0, hui⟩ :=
      ((Fact.out : SliceCompletionGaugeFixing) SX SY SL SV SA ST 𝒮 hV 7 le_rfl _ G 𝒢 val hR).2 (t, x) hZ
    have hsp := ((Fact.out : SpanningSmoothIffCompleted) SX SY SL SV SA ST 𝒮 hV _ G 𝒢 val hR hJo t hJ u hu0 hui).1 n
      (fun j => N j t u) |>.1 (hS u hu0)
    refine exists_linearizedEquation_add_sum_of_action hGood.isAdmissible (fun j => 𝒮.completedPerturbation (N j)) (fun j t x g => (hPert j).apply_action_eq t x g trivial)
      t x hx.1 γ ?_
    rw [hγ]
    simpa [hpι] using hsp
  obtain ⟨ε', hε', hae⟩ := (Fact.out : AeSmallPerturbationRegular) _ _ _ _ G 𝒢 R hGood hsc t ε n (fun j => 𝒮.completedPerturbation (N j))
    (𝒢.domain ∩ 𝒮.completedDomain O) (isOpenInvariant_inter hΩ hdom) inter_subset_left
    (fun j => isEquivariantPerturbation_of_subset (hPert j) (subset_univ _)) hD.radius_pos hseq hspan
  refine ⟨ε', hε', hae.mono fun l hl hlε => ?_⟩
  exact ((Fact.out : RegularZerosCorrespond) SX SY SL SV SA ST 𝒮 hV _ G 𝒢 val hR hJo n N DN O hD.perturbation_admissible hD.isInvariantOpenDomain hirr t hJ
    (hind t) l).1 (hl hlε)

instance instFactGenericPerturbedZerosRegular
    [Fact ExistsOrientedCompletion] [Fact AeSmallPerturbationRegular] [Fact PerturbedZeroSeqCompact] [Fact SliceCompletionGaugeFixing] [Fact SpanningSmoothIffCompleted]
    [Fact OrbitDirectionsEquivariant] [Fact PerturbationExtendsToCompletion] [Fact RegularZerosCorrespond] : Fact GenericPerturbedZerosRegular := ⟨genericPerturbedZerosRegular_holds⟩

end MonopoleEquations
