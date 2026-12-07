import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaleProduct
open InnerProductScale
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem scaleInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_add_le (σ : InnerProductScale S) (k : ℕ) (u v : S) : σ.levelNorm k (u + v) ≤ σ.levelNorm k u + σ.levelNorm k v :=
  norm_add_le (E := σ.Level k) u v

theorem prod_inner (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (u v : S × S') :
    (σ.orthogonalProd τ).innerForm k u v = σ.innerForm k u.1 v.1 + τ.innerForm k u.2 v.2 := rfl

theorem prod_levelNorm (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (u : S × S') :
    (σ.orthogonalProd τ).levelNorm k u = √(σ.innerForm k u.1 u.1 + τ.innerForm k u.2 u.2) := rfl

theorem levelNorm_fst_le_prod (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (u : S × S') :
    σ.levelNorm k u.1 ≤ (σ.orthogonalProd τ).levelNorm k u := by
  rw [prod_levelNorm]; exact Real.sqrt_le_sqrt (by linarith [scaleInner_self_nonneg τ k u.2])

theorem levelNorm_snd_le_prod (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (u : S × S') :
    τ.levelNorm k u.2 ≤ (σ.orthogonalProd τ).levelNorm k u := by
  rw [prod_levelNorm]; exact Real.sqrt_le_sqrt (by linarith [scaleInner_self_nonneg σ k u.1])

theorem prod_levelNorm_le_add (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (u : S × S') :
    (σ.orthogonalProd τ).levelNorm k u ≤ σ.levelNorm k u.1 + τ.levelNorm k u.2 := by
  rw [prod_levelNorm]
  have ha := scaleInner_self_nonneg σ k u.1
  have hb := scaleInner_self_nonneg τ k u.2
  unfold InnerProductScale.levelNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (σ.innerForm k u.1 u.1),
    Real.sqrt_nonneg (τ.innerForm k u.2 u.2)]

theorem prod_levelNorm_inl (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (s : S) :
    (σ.orthogonalProd τ).levelNorm k (s, 0) = σ.levelNorm k s := by
  rw [prod_levelNorm]; simp [InnerProductScale.levelNorm]

theorem prod_levelNorm_inr (σ : InnerProductScale S) (τ : InnerProductScale S') (k : ℕ) (s : S') :
    (σ.orthogonalProd τ).levelNorm k (0, s) = τ.levelNorm k s := by
  rw [prod_levelNorm]; simp [InnerProductScale.levelNorm]

theorem isFundamentalSeq_fst {σ : InnerProductScale S} {τ : InnerProductScale S'} {k : ℕ} {u : ℕ → S × S'}
    (h : (σ.orthogonalProd τ).IsFundamentalSeq k u) : σ.IsFundamentalSeq k (fun n => (u n).1) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun m hm n hn => lt_of_le_of_lt (by simpa using levelNorm_fst_le_prod σ τ k (u m - u n)) (hN m hm n hn)⟩

theorem isFundamentalSeq_snd {σ : InnerProductScale S} {τ : InnerProductScale S'} {k : ℕ} {u : ℕ → S × S'}
    (h : (σ.orthogonalProd τ).IsFundamentalSeq k u) : τ.IsFundamentalSeq k (fun n => (u n).2) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun m hm n hn => lt_of_le_of_lt (by simpa using levelNorm_snd_le_prod σ τ k (u m - u n)) (hN m hm n hn)⟩

theorem isFundamentalSeq_prod_of_fst_snd {σ : InnerProductScale S} {τ : InnerProductScale S'} {k : ℕ} {u : ℕ → S × S'}
    (h1 : σ.IsFundamentalSeq k (fun n => (u n).1)) (h2 : τ.IsFundamentalSeq k (fun n => (u n).2)) :
    (σ.orthogonalProd τ).IsFundamentalSeq k u := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have a := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have b := hN2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  have c := prod_levelNorm_le_add σ τ k (u m - u n)
  simp only [Prod.fst_sub, Prod.snd_sub] at c
  linarith

theorem tendsto_zero_of_nonneg_of_le {f g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero h0 hle hg

theorem tendsto_zero_add {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => f n + g n) atTop (𝓝 0) := by simpa using hf.add hg

theorem prod_hasCompactEmbedding (σ : InnerProductScale S) (τ : InnerProductScale S') (hσ : σ.HasCompactEmbedding) (hτ : τ.HasCompactEmbedding) :
    (σ.orthogonalProd τ).HasCompactEmbedding := by
  intro k u C hC
  obtain ⟨φ1, hφ1, h1⟩ := hσ k (fun n => (u n).1) C
    (fun n => (levelNorm_fst_le_prod σ τ (k + 1) (u n)).trans (hC n))
  obtain ⟨φ2, hφ2, h2⟩ := hτ k (fun n => (u (φ1 n)).2) C
    (fun n => (levelNorm_snd_le_prod σ τ (k + 1) (u (φ1 n))).trans (hC (φ1 n)))
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, isFundamentalSeq_prod_of_fst_snd ?_ h2⟩
  intro ε hε
  obtain ⟨N, hN⟩ := h1 ε hε
  exact ⟨N, fun m hm n hn => hN (φ2 m) (hm.trans (hφ2.id_le m)) (φ2 n) (hn.trans (hφ2.id_le n))⟩

theorem inj (σ : InnerProductScale S) (τ : InnerProductScale S') (hσ : σ.HasInjectiveInclusion) (hτ : τ.HasInjectiveInclusion) : (σ.orthogonalProd τ).HasInjectiveInclusion := by
  intro k u hc ht
  have a := hσ k (fun n => (u n).1) (isFundamentalSeq_fst hc)
    (tendsto_zero_of_nonneg_of_le (fun n => levelNorm_nonneg _ _ _) (fun n => levelNorm_fst_le_prod σ τ k (u n)) ht)
  have b := hτ k (fun n => (u n).2) (isFundamentalSeq_snd hc)
    (tendsto_zero_of_nonneg_of_le (fun n => levelNorm_nonneg _ _ _) (fun n => levelNorm_snd_le_prod σ τ k (u n)) ht)
  exact tendsto_zero_of_nonneg_of_le (fun n => levelNorm_nonneg _ _ _) (fun n => prod_levelNorm_le_add σ τ (k + 1) (u n)) (tendsto_zero_add a b)

theorem prod_isCompleteAllLevels (σ : InnerProductScale S) (τ : InnerProductScale S') (hσ : σ.IsCompleteAllLevels) (hτ : τ.IsCompleteAllLevels) :
    (σ.orthogonalProd τ).IsCompleteAllLevels := by
  intro u hu
  obtain ⟨s1, h1⟩ := hσ (fun n => (u n).1) (fun k => isFundamentalSeq_fst (hu k))
  obtain ⟨s2, h2⟩ := hτ (fun n => (u n).2) (fun k => isFundamentalSeq_snd (hu k))
  refine ⟨(s1, s2), fun k => ?_⟩
  refine tendsto_zero_of_nonneg_of_le (fun n => levelNorm_nonneg _ _ _) (fun n => ?_) (tendsto_zero_add (h1 k) (h2 k))
  simpa using prod_levelNorm_le_add σ τ k (u n - (s1, s2))

theorem prod_isAdmissible (σ : InnerProductScale S) (τ : InnerProductScale S') (hσ : σ.IsAdmissible) (hτ : τ.IsAdmissible) : (σ.orthogonalProd τ).IsAdmissible :=
  ⟨prod_hasCompactEmbedding σ τ hσ.hasCompactEmbedding hτ.hasCompactEmbedding, inj σ τ hσ.hasInjectiveInclusion hτ.hasInjectiveInclusion, prod_isCompleteAllLevels σ τ hσ.isCompleteAllLevels hτ.isCompleteAllLevels⟩

end ScaleProduct
end MonopoleEquations
