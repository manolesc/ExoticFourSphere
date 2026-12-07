import MonopoleEquations.GaugeRepresentations.WindingClassUniqueness
import MonopoleEquations.GaugeRepresentations.OrbitSliceDefinitions
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BasePointOrbitDistance
open PlanarFieldEquations QuaternionStarNorm

theorem quaternionExpJ_eq_cos_add_sin (α : ℝ) : quaternionExpJ α = Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ]

theorem continuous_quaternionExpJ : Continuous quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • (1 : ℍ) + Real.sin α • quaternionMk 0 0 1 0 := funext quaternionExpJ_eq_cos_add_sin
  rw [this]; fun_prop

def IsSliceNormalForm (δ : ℝ) (v : ℝ → MatterSpace) (θ : ℝ) (L : GaugeAmbientAlgebra 2 2) : Prop :=
  L ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction L (v θ) - basePointSpinor ∈ bifundamentalDoubletFirstRep.slice basePointSpinor ∧ ‖bifundamentalDoubletFirstRep.groupAction L (v θ) - basePointSpinor‖ < δ

theorem groupAction_star_groupAction_of_mem_unitary {L : GaugeAmbientAlgebra 2 2} (hL : L ∈ unitary (GaugeAmbientAlgebra 2 2)) (x : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star L) (bifundamentalDoubletFirstRep.groupAction L x) = x := by
  have := congrArg (fun T => T x) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hL); simpa using this

theorem groupAction_star_mul_star_eq_one_of_isSliceNormalForm {δ : ℝ} (hsl : bifundamentalDoubletFirstRep.IsSliceOfRadius basePointSpinor δ) {v : ℝ → MatterSpace} {θ : ℝ} {L L' : GaugeAmbientAlgebra 2 2}
    (h : IsSliceNormalForm δ v θ L) (h' : IsSliceNormalForm δ v θ L') : bifundamentalDoubletFirstRep.groupAction (star (L' * star L)) = 1 := by
  have hc : L' * star L ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ h'.1 (Unitary.star_mem h.1)
  have key : bifundamentalDoubletFirstRep.groupAction (L' * star L) (basePointSpinor + (bifundamentalDoubletFirstRep.groupAction L (v θ) - basePointSpinor)) =
      basePointSpinor + (bifundamentalDoubletFirstRep.groupAction L' (v θ) - basePointSpinor) := by
    rw [add_sub_cancel, add_sub_cancel, groupAction_mul_apply, groupAction_star_groupAction_of_mem_unitary h.1]
  have := (hsl.eq_and_groupAction_eq_one_of_mem_slice _ hc _ h.2.1 _ h'.2.1 h.2.2 h'.2.2 key).2
  rw [← mul_one (bifundamentalDoubletFirstRep.groupAction (star _)), ← this, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, Unitary.star_mul_self_of_mem hc, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
  exact this.symm

theorem hasWindingClass_one_or_neg_one {δ R : ℝ} {Φ : ℂ → MatterSpace} (hsl : bifundamentalDoubletFirstRep.IsSliceOfRadius basePointSpinor δ) (hδ : δ ≤ 1 / 16)
    (hΦ : ContinuousOn Φ {u | ‖u‖ = R}) (hR : 0 < R)
    (hn : ∀ θ : ℝ, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖Φ (R * Complex.exp (θ * Complex.I)) -
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)‖ < δ) :
    HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ := by
  set v : ℝ → MatterSpace := fun θ => bifundamentalDoubletFirstRep.quaternionMul (star (quaternionExpJ (-θ / 4))) (Φ (R * Complex.exp (θ * Complex.I))) with hvdef
  have hcirc : Continuous fun θ : ℝ => (R : ℂ) * Complex.exp (θ * Complex.I) := by fun_prop
  have hv : Continuous v := by
    have h1 : Continuous fun θ : ℝ => Φ (R * Complex.exp (θ * Complex.I)) :=
      hΦ.comp_continuous hcirc fun θ => by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hR]
    have h2 : Continuous fun θ : ℝ => bifundamentalDoubletFirstRep.quaternionMul (star (quaternionExpJ (-θ / 4))) :=
      bifundamentalDoubletFirstRep.quaternionMul.continuous.comp (continuous_star.comp (continuous_quaternionExpJ.comp (by fun_prop)))
    exact h2.clm_apply h1
  have hdist : ∀ θ, Metric.infDist (v θ) (bifundamentalDoubletFirstRep.orbit basePointSpinor) < δ := by
    intro θ
    obtain ⟨g, hg, hlt⟩ := hn θ
    rw [norm_sub_quaternionMul_eq_of_norm_eq_one (norm_quaternionExpJ _)] at hlt
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem ⟨g, hg, rfl⟩) (by rw [dist_eq_norm]; exact hlt)
  choose W γ hW using fun s => hsl.exists_smooth_gauge_into_slice (v s) (hdist s)
  have nfγ : ∀ s θ, v θ ∈ W s → IsSliceNormalForm δ v θ (γ s (v θ)) := fun s θ h => (hW s).2.2.2 _ h
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨ρ, hρ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (fun s => (hW s).1.preimage hv) (fun θ _ => Set.mem_iUnion.2 ⟨θ, (hW θ).2.1⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ρ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set h := 2 * Real.pi / N with hh
  have hh0 : 0 < h := by positivity
  have hNh : (N : ℝ) * h = 2 * Real.pi := by rw [hh]; field_simp
  have hhρ : h < ρ := by
    rw [div_lt_iff₀ hρ] at hN
    rw [hh, div_lt_iff₀ hN0]; linarith
  have step : ∀ k : ℕ, k ≤ N → ∃ L : ℝ → GaugeAmbientAlgebra 2 2, Continuous L ∧
      ∀ θ ∈ Set.Icc 0 (k * h), IsSliceNormalForm δ v θ (L θ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => γ 0 (v 0), continuous_const, fun θ hθ => ?_⟩
      have : θ = 0 := by simpa using hθ
      subst this; exact nfγ 0 0 (hW 0).2.1
    | succ k ih =>
      intro hk
      obtain ⟨L, hLc, hL⟩ := ih (by omega)
      set t := (k : ℝ) * h with htdef
      have ht0 : 0 ≤ t := by positivity
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have htπ : t + h ≤ 2 * Real.pi := by rw [← hNh, htdef]; nlinarith
      obtain ⟨s, hs⟩ := hleb t ⟨ht0, by linarith⟩
      have hin : ∀ θ ∈ Set.Icc t (t + h), v θ ∈ W s := fun θ hθ => hs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
      have hnf_t := hL t ⟨ht0, le_rfl⟩
      have hnf_s := nfγ s t (hin t ⟨le_rfl, by linarith⟩)
      have hcs := groupAction_star_mul_star_eq_one_of_isSliceNormalForm hsl hnf_t hnf_s
      have hcu : star (γ s (v t) * star (L t)) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
        Unitary.star_mem (Submonoid.mul_mem _ hnf_s.1 (Unitary.star_mem hnf_t.1))
      let cl : ℝ → ℝ := fun θ => max t (min θ (t + h))
      have hcl : ∀ θ, cl θ ∈ Set.Icc t (t + h) :=
        fun θ => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
      have hloc : Continuous fun θ => star (γ s (v t) * star (L t)) * γ s (v (cl θ)) := by
        have h1 : ContinuousOn (fun θ => γ s (v θ)) (Set.Icc t (t + h)) :=
          (hW s).2.2.1.continuousOn.comp hv.continuousOn (fun θ hθ => hin θ hθ)
        exact continuous_const.mul (h1.comp_continuous (by fun_prop) hcl)
      refine ⟨fun θ => if θ ≤ t then L θ else star (γ s (v t) * star (L t)) * γ s (v (cl θ)), ?_, ?_⟩
      · refine Continuous.if_le hLc hloc continuous_id continuous_const fun θ hθ => ?_
        have hθ' : θ = t := hθ
        have : cl θ = t := by simp only [cl, hθ']; exact max_eq_left (min_le_left _ _)
        show L θ = _
        rw [this, hθ', star_mul, star_star, mul_assoc, Unitary.star_mul_self_of_mem hnf_s.1, mul_one]
      · intro θ hθ
        have hθ' : θ ≤ t + h := by
          have := hθ.2; push_cast at this; linarith
        by_cases hle : θ ≤ t
        · simp only [hle, if_true]; exact hL θ ⟨hθ.1, hle⟩
        · simp only [hle, if_false]
          have hlt : t < θ := lt_of_not_ge hle
          have hclθ : cl θ = θ := by
            simp only [cl]; rw [min_eq_left hθ', max_eq_right hlt.le]
          rw [hclθ]
          have hb := nfγ s θ (hin θ ⟨hlt.le, hθ'⟩)
          refine ⟨Submonoid.mul_mem _ hcu hb.1, ?_⟩
          rw [groupAction_mul_apply, hcs]; exact hb.2
  obtain ⟨L, hLc, hL⟩ := step N le_rfl
  rw [hNh] at hL
  let cl : ℝ → ℝ := fun θ => max 0 (min θ (2 * Real.pi))
  have hcl : ∀ θ, cl θ ∈ Set.Icc 0 (2 * Real.pi) :=
    fun θ => ⟨le_max_left _ _, max_le hπ.le (min_le_right _ _)⟩
  have hcl' : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), cl θ = θ := fun θ hθ => by
    simp only [cl]; rw [min_eq_left hθ.2, max_eq_right hθ.1]
  let g : ℝ → GaugeAmbientAlgebra 2 2 := fun θ => star (L (cl θ))
  have hgc : Continuous g := (hLc.comp (by fun_prop)).star
  have hgu : ∀ θ, g θ ∈ unitary (GaugeAmbientAlgebra 2 2) := fun θ => Unitary.star_mem (hL _ (hcl θ)).1
  have hcls : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ‖Φ (R * Complex.exp (θ * Complex.I)) -
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)‖ < δ := by
    intro θ hθ
    obtain ⟨hu, -, hlt⟩ := hL θ hθ
    simp only [g, hcl' θ hθ]
    rw [norm_sub_quaternionMul_eq_of_norm_eq_one (norm_quaternionExpJ _), ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hu, map_sub, ← groupAction_mul_apply,
      Unitary.mul_star_self_of_mem hu, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
    exact hlt
  obtain ⟨s, hs, hsn⟩ := exists_sign_norm_monodromy_sub_le hgu hcls
  have hw : ‖(g (2 * Real.pi)).1 1 * imaginaryUnits 1 - s • (g 0).1 1‖ < 1 := by linarith
  rcases hs with rfl | rfl
  · exact Or.inl ⟨g, hgc, hgu, hcls, hw⟩
  · exact Or.inr ⟨g, hgc, hgu, hcls, hw⟩

end BasePointOrbitDistance
end MonopoleEquations
