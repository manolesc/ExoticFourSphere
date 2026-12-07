import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierCommutatorSmoothness
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
variable [Fact MollifierConvolutionEstimates] {ρ : RealFourSpace → ℝ} {K : Set RealFourSpace}

lemma commutatorBoundAtLevel_succ (hρ : IsMollifierProfile ρ) (hK : IsCompact K) {k : ℕ} (ih : CommutatorBoundAtLevel W W' ρ K k) :
    CommutatorBoundAtLevel W W' ρ K (k + 1) := by
  intro a b ha has hb hbs
  obtain ⟨C1, hC1, h1⟩ := ih a b ha has hb hbs
  have := fun m : Fin 4 => ih (coordDeriv m a) (coordDeriv m b) (contDiff_coordDeriv ha m) (hasCompactSupport_coordDeriv has m)
    (contDiff_coordDeriv hb m) (hasCompactSupport_coordDeriv hbs m)
  choose C2 hC2 h2 using this
  refine ⟨C1 + 4 * ∑ m, (2 * C1 + 2 * C2 m),
    add_nonneg hC1 (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => by linarith [hC2 m])),
    fun n f hf hs => ?_⟩
  set F := integralJetNormSq K (k + 1) f with hF
  have hg := contDiff_and_hasCompactSupport_mollifierCommutator hρ hK n ha hb hf hs
  set g := mollifierCommutator ρ n a b f with hgdef
  have hpt : ∀ x, jetNormSq (k + 1) g x ≤ jetNormSq k g x + 4 * ∑ m, jetNormSq k (coordDeriv m g) x := fun x => by
    have e := jetNormSq_succ_le hg.1 k x
    rw [← jetNormSq_zero] at e
    linarith [jetNormSq_mono (Nat.zero_le k) g x]
  have hint : ∀ m, Integrable (jetNormSq k (coordDeriv m g)) := fun m =>
    integrable_jetNormSq (contDiff_coordDeriv hg.1 m) (hasCompactSupport_coordDeriv hg.2 m) k
  have hsumI : Integrable (fun x => ∑ m, jetNormSq k (coordDeriv m g) x) :=
    integrable_finsetSum _ fun m _ => hint m
  have hI : ∫ x, jetNormSq (k + 1) g x ≤ ∫ x, (jetNormSq k g x + 4 * ∑ m, jetNormSq k (coordDeriv m g) x) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _)
      ((integrable_jetNormSq hg.1 hg.2 k).add (hsumI.const_mul 4)) (ae_of_all _ hpt)
  rw [integral_add (integrable_jetNormSq hg.1 hg.2 k) (hsumI.const_mul 4), integral_const_mul,
    integral_finsetSum _ fun m _ => hint m] at hI
  have hm : ∀ m, integralJetNormSq Set.univ k (coordDeriv m g) ≤ (2 * C1 + 2 * C2 m) * F := fun m => by
    have hdf : ContDiff ℝ ∞ (coordDeriv m f) := contDiff_coordDeriv hf m
    have hdfs : tsupport (coordDeriv m f) ⊆ K := (tsupport_coordDeriv_subset f m).trans hs
    have q1 := contDiff_and_hasCompactSupport_mollifierCommutator hρ hK n ha hb hdf hdfs
    have q2 := contDiff_and_hasCompactSupport_mollifierCommutator hρ hK n (contDiff_coordDeriv ha m) (contDiff_coordDeriv hb m) hf hs
    rw [hgdef, coordDeriv_mollifierCommutator hρ hK n ha hb hf hs m]
    have e2 := h1 n (coordDeriv m f) hdf hdfs
    have e3 := h2 m n f hf hs
    have e4 : integralJetNormSq K k (coordDeriv m f) ≤ F := integralJetNormSq_coordDeriv_le hK hf m k
    have e5 : integralJetNormSq K k f ≤ F := integralJetNormSq_mono hK hf (Nat.le_succ k)
    have hC2m := hC2 m
    calc _ ≤ 2 * integralJetNormSq Set.univ k (mollifierCommutator ρ n a b (coordDeriv m f)) + 2 * integralJetNormSq Set.univ k (mollifierCommutator ρ n (coordDeriv m a) (coordDeriv m b) f) :=
          integralJetNormSq_add_le q1.1 q2.1 q1.2 q2.2 k
      _ ≤ 2 * (C1 * integralJetNormSq K k (coordDeriv m f)) + 2 * (C2 m * integralJetNormSq K k f) := by gcongr
      _ ≤ 2 * (C1 * F) + 2 * (C2 m * F) := by gcongr
      _ = _ := by ring
  have h0 : integralJetNormSq Set.univ k g ≤ C1 * F :=
    (h1 n f hf hs).trans (mul_le_mul_of_nonneg_left (integralJetNormSq_mono hK hf (Nat.le_succ k)) hC1)
  rw [integralJetNormSq_univ] at h0 ⊢
  simp only [integralJetNormSq_univ] at hm
  calc _ ≤ _ := hI
    _ ≤ C1 * F + 4 * ∑ m, (2 * C1 + 2 * C2 m) * F := by gcongr with m _; exact hm m
    _ = _ := by rw [← Finset.sum_mul]; ring

end
end FirstOrderMollifierCommutator
end MonopoleEquations
