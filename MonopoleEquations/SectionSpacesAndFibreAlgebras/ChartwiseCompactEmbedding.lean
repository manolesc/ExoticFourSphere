import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ChartwiseCompactEmbedding

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ)
    (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity

theorem levelInner_self_nonneg {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) :
    0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_sq {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (u : S) :
    σ.levelNorm k u ^ 2 = σ.innerForm k u u := Real.sq_sqrt (levelInner_self_nonneg σ k u)

theorem exists_forall_ge_sum_lt {ι : Type} [Fintype ι] (g : ι → ℕ → ℕ → ℝ)
    (h : ∀ a, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, g a m n < ε) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∑ a, g a m n < ε := by
  intro ε hε
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  choose N hN using fun a => h a (ε / ((Fintype.card ι : ℝ) + 1)) (div_pos hε hc)
  refine ⟨Finset.univ.sup N, fun m hm n hn => ?_⟩
  have hle : ∀ a, N a ≤ Finset.univ.sup N := fun a => Finset.le_sup (Finset.mem_univ a)
  have h1 : ∑ a, g a m n ≤ ∑ _a : ι, ε / ((Fintype.card ι : ℝ) + 1) :=
    Finset.sum_le_sum fun a _ =>
      (hN a m ((hle a).trans hm) n ((hle a).trans hn)).le
  have h2 : ∑ _a : ι, ε / ((Fintype.card ι : ℝ) + 1) < ε := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ hc]
    nlinarith
  exact h1.trans_lt h2

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integralJetNormSq_le_jetNormSq (K : CompactShrinking 𝒜) (k : ℕ) (u : 𝒜.LocalFamily W) (a : Fin 𝒜.numCharts) :
    integralJetNormSq (K.compactPiece a) k (u a) ≤ K.jetNormSq k u :=
  Finset.single_le_sum (f := fun a => integralJetNormSq (K.compactPiece a) k (u a)) (fun _ _ => integralJetNormSq_nonneg _ _ _)
    (Finset.mem_univ a)

theorem exists_strictMono_integralJetNormSq_sub_lt [FiniteDimensional ℝ W] [Fact FlatCompactJetEmbedding] (K K' : CompactShrinking 𝒜)
    (hN : ∀ a, CompactNesting (K.compactPiece a) (K'.compactPiece a) (𝒜.chartTarget a)) (k : ℕ) (f : ℕ → 𝒜.LocalFamily W)
    (hs : ∀ n a, ContDiffOn ℝ ∞ (f n a) (𝒜.chartTarget a)) (B : ℝ)
    (hB : ∀ n a, integralJetNormSq (K'.compactPiece a) (k + 1) (f n a) ≤ B) (s : Finset (Fin 𝒜.numCharts)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a ∈ s, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      integralJetNormSq (K.compactPiece a) k (f (φ m) a - f (φ n) a) < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b s _ ih =>
    obtain ⟨φ, hφ, hc⟩ := ih
    obtain ⟨ψ, hψ, hd⟩ := (Fact.out : FlatCompactJetEmbedding) W (K.compactPiece b) (K'.compactPiece b) (𝒜.chartTarget b) k
      (fun n => f (φ n) b) B (hN b) (fun n => hs _ b) (fun n => hB _ b)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun a ha ε hε => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hd ε hε
    · obtain ⟨N, hN'⟩ := hc a ha ε hε
      exact ⟨N, fun m hm n hn =>
        hN' _ (hm.trans (hψ.le_apply)) _ (hn.trans (hψ.le_apply))⟩
end

end ChartwiseCompactEmbedding
open ChartwiseCompactEmbedding

theorem coordinateScaleCompactInjective [Fact AtlasShrinkingExists] [Fact FlatCompactJetEmbedding] [Fact FlatJetIntegralClosable] : CoordinateScaleCompactInjective := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ σ hσ
  obtain ⟨-, ⟨K⟩, hK', -⟩ := (Fact.out : AtlasShrinkingExists) X 𝒜
  obtain ⟨K', hN⟩ := hK' K
  constructor
  · intro k u C hu
    obtain ⟨C1, hC1, h1⟩ := hσ K' (k + 1)
    obtain ⟨C2, hC2, h2⟩ := hσ K k
    have hb : ∀ n a, integralJetNormSq (K'.compactPiece a) (k + 1) ((u n).1 a) ≤ C1 * C ^ 2 := fun n a => by
      have hsq : σ.innerForm (k + 1) (u n) (u n) ≤ C ^ 2 := by
        rw [← levelNorm_sq]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu n) 2
      exact (integralJetNormSq_le_jetNormSq K' (k + 1) (u n).1 a).trans
        ((h1 (u n)).2.trans (mul_le_mul_of_nonneg_left hsq hC1.le))
    obtain ⟨φ, hφ, hc⟩ := exists_strictMono_integralJetNormSq_sub_lt K K' hN k (fun n => (u n).1) (fun n a => (u n).2.1.1 a) _ hb
      Finset.univ
    refine ⟨φ, hφ, fun ε hε => ?_⟩
    obtain ⟨N, hN'⟩ := exists_forall_ge_sum_lt
      (fun a m n => integralJetNormSq (K.compactPiece a) k ((u (φ m)).1 a - (u (φ n)).1 a))
      (fun a => hc a (Finset.mem_univ a)) (ε ^ 2 / C2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h3 : σ.innerForm k (u (φ m) - u (φ n)) (u (φ m) - u (φ n)) ≤
        C2 * ∑ a, integralJetNormSq (K.compactPiece a) k ((u (φ m)).1 a - (u (φ n)).1 a) := (h2 _).1
    have h4 := hN' m hm n hn
    rw [lt_div_iff₀ hC2] at h4
    exact (Real.sqrt_lt' hε).2 (by
      show σ.innerForm k (u (φ m) - u (φ n)) (u (φ m) - u (φ n)) < ε ^ 2
      nlinarith)
  · intro k u hC h0
    have hsq0 : Tendsto (fun n => σ.innerForm k (u n) (u n)) atTop (𝓝 0) := by
      have := h0.pow 2
      simpa [levelNorm_sq] using this
    have hA : ∀ a, Tendsto (fun n => integralJetNormSq (K.compactPiece a) (k + 1) ((u n).1 a)) atTop (𝓝 0) := by
      intro a
      refine (Fact.out : FlatJetIntegralClosable) W (K.compactPiece a) (K'.compactPiece a) (𝒜.chartTarget a) k (fun n => (u n).1 a) (hN a)
        (fun n => (u n).2.1.1 a) ?_ ?_
      · intro ε hε
        obtain ⟨C1, hC1, h1⟩ := hσ K' (k + 1)
        obtain ⟨N, hN'⟩ := hC (√(ε / C1)) (Real.sqrt_pos.2 (div_pos hε hC1))
        refine ⟨N, fun m hm n hn => ?_⟩
        have h2 := hN' m hm n hn
        have h3 : σ.innerForm (k + 1) (u m - u n) (u m - u n) < ε / C1 :=
          (Real.sqrt_lt_sqrt_iff (levelInner_self_nonneg σ _ _)).1 h2 |>.trans_le le_rfl
        rw [lt_div_iff₀ hC1] at h3
        have h4 : integralJetNormSq (K'.compactPiece a) (k + 1) ((u m).1 a - (u n).1 a) ≤ K'.jetNormSq (k + 1) (u m - u n).1 :=
          integralJetNormSq_le_jetNormSq K' (k + 1) (u m - u n).1 a
        have h5 := (h1 (u m - u n)).2
        show integralJetNormSq (K'.compactPiece a) (k + 1) ((u m).1 a - (u n).1 a) < ε
        nlinarith
      · obtain ⟨C0, hC0, h1⟩ := hσ K' k
        have hz : Tendsto (fun n => C0 * σ.innerForm k (u n) (u n)) atTop (𝓝 0) := by
          simpa using hsq0.const_mul C0
        exact squeeze_zero (fun n => integralJetNormSq_nonneg _ _ _)
          (fun n => (integralJetNormSq_le_jetNormSq K' k (u n).1 a).trans (h1 (u n)).2) hz
    have hS : Tendsto (fun n => K.jetNormSq (k + 1) (u n).1) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ (fun a _ => hA a)
      simpa [CompactShrinking.jetNormSq] using this
    obtain ⟨C2, hC2, h2⟩ := hσ K (k + 1)
    have hz : Tendsto (fun n => C2 * K.jetNormSq (k + 1) (u n).1) atTop (𝓝 0) := by
      simpa using hS.const_mul C2
    have hip : Tendsto (fun n => σ.innerForm (k + 1) (u n) (u n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => levelInner_self_nonneg σ _ _) (fun n => (h2 (u n)).1) hz
    have := (Real.continuous_sqrt.tendsto 0).comp hip
    simpa [InnerProductScale.levelNorm, Function.comp_def] using this

instance instFactCoordinateScaleCompactInjective
    [Fact AtlasShrinkingExists] [Fact FlatCompactJetEmbedding] [Fact FlatJetIntegralClosable] : Fact CoordinateScaleCompactInjective := ⟨coordinateScaleCompactInjective⟩

end MonopoleEquations
