import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleInclusion

open InnerProductScale
variable {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) [Fact ContinuousExtensionProperties]

theorem norm_toCompletedLevel (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u

theorem denseRange_toCompletedLevel (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem levelNorm_mono {k j : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_toCompletedLevel {k j : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem opNorm_inclusion_le_one {k j : ℕ} (h : k ≤ j) : ‖σ.inclusion j k‖ ≤ 1 :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).2.1

theorem inclusion_self (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

theorem norm_inclusion_apply_le {k j : ℕ} (h : k ≤ j) (x : σ.CompletedLevel j) : ‖σ.inclusion j k x‖ ≤ ‖x‖ := by
  have := (σ.inclusion j k).le_opNorm x
  have h1 := opNorm_inclusion_le_one σ h
  nlinarith [norm_nonneg x]

theorem inclusion_comp_inclusion {k j l : ℕ} (h1 : k ≤ j) (h2 : j ≤ l) :
    σ.inclusion j k ∘L σ.inclusion l j = σ.inclusion l k := by
  have := (denseRange_toCompletedLevel σ l).equalizer (σ.inclusion j k ∘L σ.inclusion l j).continuous (σ.inclusion l k).continuous
    (by funext u; simp [inclusion_toCompletedLevel σ h1, inclusion_toCompletedLevel σ h2, inclusion_toCompletedLevel σ (h1.trans h2)])
  exact DFunLike.coe_injective this

theorem inclusion_inclusion {k j l : ℕ} (h1 : k ≤ j) (h2 : j ≤ l) (x : σ.CompletedLevel l) :
    σ.inclusion j k (σ.inclusion l j x) = σ.inclusion l k x := by
  rw [← inclusion_comp_inclusion σ h1 h2]; rfl

theorem exists_toCompletedLevel_dist_lt (k : ℕ) (x : σ.CompletedLevel k) :
    ∃ u : ℕ → S, ∀ n, dist (σ.toCompletedLevel k (u n)) x < 1 / ((n : ℝ) + 1) := by
  have := fun n : ℕ => Metric.denseRange_iff.1 (denseRange_toCompletedLevel σ k) x (1 / ((n : ℝ) + 1)) (by positivity)
  choose u hu using this
  exact ⟨u, fun n => by rw [dist_comm]; exact hu n⟩

theorem tendsto_toCompletedLevel_of_dist_lt {k : ℕ} {x : σ.CompletedLevel k} {u : ℕ → S}
    (hu : ∀ n, dist (σ.toCompletedLevel k (u n)) x < 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => σ.toCompletedLevel k (u n)) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

theorem isFundamentalSeq_of_tendsto {k : ℕ} {u : ℕ → S} {x : σ.CompletedLevel k}
    (h : Tendsto (fun n => σ.toCompletedLevel k (u n)) atTop (𝓝 x)) : σ.IsFundamentalSeq k u := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have := hN m hm n hn
  rwa [dist_eq_norm, ← map_sub, norm_toCompletedLevel] at this

theorem injective_inclusion_succ (hI : σ.HasInjectiveInclusion) (k : ℕ) : Function.Injective (σ.inclusion (k + 1) k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, hu⟩ := exists_toCompletedLevel_dist_lt σ (k + 1) x
  have ht := tendsto_toCompletedLevel_of_dist_lt σ hu
  have h0 : Tendsto (fun n => σ.levelNorm k (u n)) atTop (𝓝 0) := by
    have := ((σ.inclusion (k + 1) k).continuous.tendsto x).comp ht
    rw [hx] at this
    have := this.norm
    rw [norm_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [inclusion_toCompletedLevel σ (Nat.le_succ k), norm_toCompletedLevel]
  have h1 := hI k u (isFundamentalSeq_of_tendsto σ ht) h0
  have h2 : Tendsto (fun n => σ.toCompletedLevel (k + 1) (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact h1.congr fun n => (norm_toCompletedLevel σ _ _).symm
  exact tendsto_nhds_unique ht h2

theorem injective_inclusion (hI : σ.HasInjectiveInclusion) {j k : ℕ} (h : k ≤ j) : Function.Injective (σ.inclusion j k) := by
  induction j, h using Nat.le_induction with
  | base => rw [inclusion_self]; exact fun a b h => h
  | succ j hkj ih =>
    rw [← inclusion_comp_inclusion σ hkj (Nat.le_succ j)]
    exact ih.comp (injective_inclusion_succ σ hI j)

end NormScaleInclusion
end MonopoleEquations
