import MonopoleEquations.BundlePairOrientation.OrientationSign
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrientationSignProduct
variable {S S₁ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]

theorem inner_prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u v : S × S₁) :
    (σ.prod τ).innerForm k u v = σ.innerForm k u.1 v.1 + τ.innerForm k u.2 v.2 := by
  simp [InnerProductScale.prod]

theorem scaleInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u :=
  (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_fst_le (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    σ.levelNorm k u.1 ≤ (σ.prod τ).levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (scaleInner_self_nonneg τ k u.2))

theorem levelNorm_snd_le (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    τ.levelNorm k u.2 ≤ (σ.prod τ).levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (scaleInner_self_nonneg σ k u.1))

theorem levelNorm_prod_le_add (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    (σ.prod τ).levelNorm k u ≤ σ.levelNorm k u.1 + τ.levelNorm k u.2 := by
  unfold InnerProductScale.levelNorm
  rw [inner_prod]
  have ha := scaleInner_self_nonneg σ k u.1
  have hb := scaleInner_self_nonneg τ k u.2
  have hsa := Real.sqrt_nonneg (σ.innerForm k u.1 u.1)
  have hsb := Real.sqrt_nonneg (τ.innerForm k u.2 u.2)
  calc √(σ.innerForm k u.1 u.1 + τ.innerForm k u.2 u.2)
      ≤ √((√(σ.innerForm k u.1 u.1) + √(τ.innerForm k u.2 u.2)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg hsa hsb]
    _ = √(σ.innerForm k u.1 u.1) + √(τ.innerForm k u.2 u.2) := Real.sqrt_sq (add_nonneg hsa hsb)

theorem isFundamentalSeq_comp_strictMono (σ : InnerProductScale S) (k : ℕ) (u : ℕ → S) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hu : σ.IsFundamentalSeq k u) : σ.IsFundamentalSeq k (u ∘ φ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn => hN _ (hm.trans (hφ.id_le m)) _ (hn.trans (hφ.id_le n))⟩

theorem isFundamentalSeq_fst (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : ℕ → S × S₁)
    (hu : (σ.prod τ).IsFundamentalSeq k u) : σ.IsFundamentalSeq k (fun n => (u n).1) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn => lt_of_le_of_lt (levelNorm_fst_le σ τ k (u m - u n)) (hN m hm n hn)⟩

theorem isFundamentalSeq_snd (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : ℕ → S × S₁)
    (hu : (σ.prod τ).IsFundamentalSeq k u) : τ.IsFundamentalSeq k (fun n => (u n).2) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn => lt_of_le_of_lt (levelNorm_snd_le σ τ k (u m - u n)) (hN m hm n hn)⟩

theorem isFundamentalSeq_prod_of_fst_of_snd (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : ℕ → S × S₁)
    (h1 : σ.IsFundamentalSeq k (fun n => (u n).1)) (h2 : τ.IsFundamentalSeq k (fun n => (u n).2)) :
    (σ.prod τ).IsFundamentalSeq k u := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun m hm n hn => ?_⟩
  have a := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
  have b := hN2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  have c := levelNorm_prod_le_add σ τ k (u m - u n)
  simp only [Prod.fst_sub, Prod.snd_sub] at c
  linarith

theorem tendsto_levelNorm_prod_zero (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (v : ℕ → S × S₁)
    (h1 : Tendsto (fun n => σ.levelNorm k (v n).1) atTop (𝓝 0))
    (h2 : Tendsto (fun n => τ.levelNorm k (v n).2) atTop (𝓝 0)) :
    Tendsto (fun n => (σ.prod τ).levelNorm k (v n)) atTop (𝓝 0) := by
  have := h1.add h2
  rw [add_zero] at this
  exact squeeze_zero (fun n => levelNorm_nonneg _ k _) (fun n => levelNorm_prod_le_add σ τ k (v n)) this

theorem isAdmissible_prod (σ : InnerProductScale S) (τ : InnerProductScale S₁) (hσ : σ.IsAdmissible) (hτ : τ.IsAdmissible) : (σ.prod τ).IsAdmissible := by
  refine ⟨?_, ?_, ?_⟩
  · intro k u C hC
    obtain ⟨φ1, hφ1, h1⟩ := hσ.hasCompactEmbedding k (fun n => (u n).1) C
      (fun n => (levelNorm_fst_le σ τ _ (u n)).trans (hC n))
    obtain ⟨φ2, hφ2, h2⟩ := hτ.hasCompactEmbedding k (fun n => (u (φ1 n)).2) C
      (fun n => (levelNorm_snd_le σ τ _ (u (φ1 n))).trans (hC (φ1 n)))
    refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, isFundamentalSeq_prod_of_fst_of_snd σ τ k _ ?_ h2⟩
    exact isFundamentalSeq_comp_strictMono σ k _ φ2 hφ2 h1
  · intro k u hu h0
    have a := hσ.hasInjectiveInclusion k (fun n => (u n).1) (isFundamentalSeq_fst σ τ _ u hu)
      (squeeze_zero (fun n => levelNorm_nonneg _ k _) (fun n => levelNorm_fst_le σ τ k (u n)) h0)
    have b := hτ.hasInjectiveInclusion k (fun n => (u n).2) (isFundamentalSeq_snd σ τ _ u hu)
      (squeeze_zero (fun n => levelNorm_nonneg _ k _) (fun n => levelNorm_snd_le σ τ k (u n)) h0)
    exact tendsto_levelNorm_prod_zero σ τ (k + 1) u a b
  · intro u hu
    obtain ⟨s1, hs1⟩ := hσ.isCompleteAllLevels (fun n => (u n).1) (fun k => isFundamentalSeq_fst σ τ k u (hu k))
    obtain ⟨s2, hs2⟩ := hτ.isCompleteAllLevels (fun n => (u n).2) (fun k => isFundamentalSeq_snd σ τ k u (hu k))
    exact ⟨(s1, s2), fun k => tendsto_levelNorm_prod_zero σ τ k _ (hs1 k) (hs2 k)⟩

end OrientationSignProduct
end MonopoleEquations
