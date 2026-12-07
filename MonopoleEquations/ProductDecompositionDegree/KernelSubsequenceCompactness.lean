import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelSubsequenceCompactness

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_strictMono_tendsto_of_apply_eq_zero (T₀ : E →L[ℝ] F) (S : F →L[ℝ] E) (hS : IsFiniteRank (S ∘L T₀ - 1))
    (Tn : ℕ → E →L[ℝ] F) (hT : Tendsto Tn atTop (𝓝 T₀)) (u : ℕ → E) (M : ℝ)
    (hu : ∀ n, ‖u n‖ ≤ M) (hk : ∀ n, Tn n (u n) = 0) :
    ∃ v : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  set K₀ : E →L[ℝ] E := S ∘L T₀ - 1 with hK₀
  have key : ∀ n, u n = S ((T₀ - Tn n) (u n)) - K₀ (u n) := by
    intro n
    simp [K₀, hk n]
  have : FiniteDimensional ℝ K₀.range := hS
  let w : ℕ → K₀.range := fun n => ⟨K₀ (u n), ⟨u n, rfl⟩⟩
  have hw : ∀ n, w n ∈ Metric.closedBall (0 : K₀.range) (‖K₀‖ * M) := by
    intro n
    rw [mem_closedBall_zero_iff]
    show ‖K₀ (u n)‖ ≤ ‖K₀‖ * M
    exact (K₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hw
  refine ⟨0 - (a : E), φ, hφ, ?_⟩
  have h1 : Tendsto (fun n => S ((T₀ - Tn (φ n)) (u (φ n)))) atTop (𝓝 0) := by
    have hT' : Tendsto (fun n => ‖T₀ - Tn (φ n)‖) atTop (𝓝 0) := by
      have := (hT.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun n => T₀ - Tn (φ n)) atTop (𝓝 (T₀ - T₀)) :=
        tendsto_const_nhds.sub this
      rw [sub_self] at h2
      simpa using h2.norm
    refine squeeze_zero_norm (a := fun n => ‖S‖ * (‖T₀ - Tn (φ n)‖ * M)) (fun n => ?_) ?_
    · calc ‖S ((T₀ - Tn (φ n)) (u (φ n)))‖ ≤ ‖S‖ * ‖(T₀ - Tn (φ n)) (u (φ n))‖ := S.le_opNorm _
        _ ≤ ‖S‖ * (‖T₀ - Tn (φ n)‖ * M) := by
          gcongr
          exact ((T₀ - Tn (φ n)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))
    · simpa using (hT'.mul_const M).const_mul ‖S‖
  have h3 : Tendsto (fun n => ((w (φ n) : K₀.range) : E)) atTop (𝓝 (a : E)) :=
    (continuous_subtype_val.tendsto _).comp ha
  have h4 := h1.sub h3
  refine h4.congr (fun n => ?_)
  simp only [Function.comp]
  exact (key (φ n)).symm

theorem tendsto_clm_apply_of_tendsto {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {L : ℕ → A →L[ℝ] B} {L₀ : A →L[ℝ] B} {y : ℕ → A} {v : A}
    (hL : Tendsto L atTop (𝓝 L₀)) (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun n => L n (y n)) atTop (𝓝 (L₀ v)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := A) (F := B)).continuous.tendsto (L₀, v)).comp
    (hL.prodMk_nhds hy)

end KernelSubsequenceCompactness

open KernelSubsequenceCompactness in
theorem kernelSpheresCompact_of_finiteIndexParametrixCriterion [Fact FiniteIndexParametrixCriterion] : KernelSpheresCompact := by
  intro E _ _ _ F _ _ _ A _ K T ip c hK hT hF hip
  have hq : Continuous fun y : E => ip y y := ip.continuous.clm_apply continuous_id
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  obtain ⟨p₀, hp₀, ψ, hψ, hpl⟩ := hK.isSeqCompact (x := fun n => (z n).1) (fun n => (hz n).1)
  have hTl : Tendsto (fun n => T (z (ψ n)).1) atTop (𝓝 (T p₀)) :=
    (hT p₀ hp₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpl, Eventually.of_forall fun n => (hz (ψ n)).1⟩)
  obtain ⟨S, hS, -, -⟩ := ((Fact.out : FiniteIndexParametrixCriterion) E F (T p₀)).1 (hF p₀ hp₀)
  by_cases hc : 0 < c
  · have hx0 : ∀ n, (z n).2 ≠ 0 := fun n h => by
      have := (hz n).2.2; rw [h] at this; simp at this; linarith
    set u : ℕ → E := fun n => ‖(z n).2‖⁻¹ • (z n).2 with hu
    have hun : ∀ n, ‖u n‖ = 1 := fun n => by
      simp only [u]; exact norm_smul_inv_norm (hx0 n)
    have huk : ∀ n, T (z (ψ n)).1 ((u ∘ ψ) n) = 0 := fun n => by
      simp [u, (hz (ψ n)).2.1]
    obtain ⟨v, φ, hφ, hv⟩ := exists_strictMono_tendsto_of_apply_eq_zero (T p₀) S hS (fun n => T (z (ψ n)).1) hTl (u ∘ ψ) 1
      (fun n => (hun _).le) huk
    have hvn : ‖v‖ = 1 := by
      have h := hv.norm
      have e : (fun n => ‖((u ∘ ψ) ∘ φ) n‖) = fun _ => (1 : ℝ) := funext fun n => hun _
      rw [e] at h
      exact (tendsto_nhds_unique tendsto_const_nhds h).symm
    have hv0 : v ≠ 0 := fun h => by simp [h] at hvn
    have hipv := hip v hv0
    have hq' : Tendsto (fun n => ip (u (ψ (φ n))) (u (ψ (φ n)))) atTop (𝓝 (ip v v)) :=
      (hq.tendsto v).comp hv
    set s : ℝ := Real.sqrt (c / ip v v) with hs
    have hr : ∀ n, ‖(z n).2‖ = Real.sqrt (c / ip (u n) (u n)) := by
      intro n
      have hn : 0 < ‖(z n).2‖ := norm_pos_iff.2 (hx0 n)
      have e1 : ip (u n) (u n) = ‖(z n).2‖⁻¹ ^ 2 * c := by
        simp only [u, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, (hz n).2.2]; ring
      rw [e1, show c / (‖(z n).2‖⁻¹ ^ 2 * c) = ‖(z n).2‖ ^ 2 by field_simp, Real.sqrt_sq hn.le]
    have hxe : ∀ n, (z n).2 = ‖(z n).2‖ • u n := fun n => by
      simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx0 n))]
    have hxl : Tendsto (fun n => (z (ψ (φ n))).2) atTop (𝓝 (s • v)) := by
      have h1 : Tendsto (fun n => Real.sqrt (c / ip (u (ψ (φ n))) (u (ψ (φ n))))) atTop (𝓝 s) :=
        (tendsto_const_nhds.div hq' hipv.ne').sqrt
      refine (h1.smul hv).congr (fun n => ?_)
      simp only [Function.comp]
      rw [← hr, ← hxe]
    refine ⟨(p₀, s • v), ⟨hp₀, ?_, ?_⟩, ψ ∘ φ, hψ.comp hφ, ?_⟩
    · have h := tendsto_clm_apply_of_tendsto (hTl.comp hφ.tendsto_atTop) hxl
      have e : (fun n => ((fun n => T (z (ψ n)).1) ∘ φ) n ((z (ψ (φ n))).2)) = fun _ => (0 : F) :=
        funext fun n => (hz _).2.1
      rw [e] at h
      exact (tendsto_nhds_unique tendsto_const_nhds h).symm
    · have h := (hq.tendsto _).comp hxl
      have e : ((fun y : E => ip y y) ∘ fun n => (z (ψ (φ n))).2) = fun _ => c :=
        funext fun n => (hz _).2.2
      rw [e] at h
      exact (tendsto_nhds_unique tendsto_const_nhds h).symm
    · exact (Prod.tendsto_iff _ _).2 ⟨hpl.comp hφ.tendsto_atTop, hxl⟩
  · have hx0 : ∀ n, (z n).2 = 0 := fun n => by
      by_contra h
      have := hip _ h; rw [(hz n).2.2] at this; exact hc this
    have hc0 : c = 0 := by
      have := (hz 0).2.2; rw [hx0 0] at this; simpa using this.symm
    refine ⟨(p₀, 0), ⟨hp₀, by simp, by simp [hc0]⟩, ψ, hψ, (Prod.tendsto_iff _ _).2 ⟨hpl, ?_⟩⟩
    simp only [Function.comp, hx0]
    exact tendsto_const_nhds

instance instFactKernelSpheresCompact [Fact FiniteIndexParametrixCriterion] : Fact KernelSpheresCompact := ⟨kernelSpheresCompact_of_finiteIndexParametrixCriterion⟩

end MonopoleEquations
