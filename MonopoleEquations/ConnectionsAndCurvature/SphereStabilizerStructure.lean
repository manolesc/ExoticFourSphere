import MonopoleEquations.ConnectionsAndCurvature.ReducibleConnectionParallelSections
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ReducibleConnectionCharge
variable {r s : ℕ}

def factorQuaternionRe (f : Fin r) : GaugeAmbientAlgebra r s →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun g => (g.1 f).re
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }
def factorComplexRe (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun g => (g.2 b).re
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }
def factorComplexIm (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun g => (g.2 b).im
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }
theorem factorQuaternionRe_apply (f : Fin r) (g : GaugeAmbientAlgebra r s) : factorQuaternionRe f g = (g.1 f).re := rfl
theorem factorComplexRe_apply (b : Fin s) (g : GaugeAmbientAlgebra r s) : factorComplexRe b g = (g.2 b).re := rfl
theorem factorComplexIm_apply (b : Fin s) (g : GaugeAmbientAlgebra r s) : factorComplexIm b g = (g.2 b).im := rfl

theorem re_fst_unitary_conj {k : GaugeAmbientAlgebra r s} (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) (h : GaugeAmbientAlgebra r s) (f : Fin r) :
    ((k * h * star k).1 f).re = (h.1 f).re := by
  have h1 : star (k.1 f) * k.1 f = 1 := by
    have := congrArg (fun p : GaugeAmbientAlgebra r s => p.1 f) (Unitary.star_mul_self_of_mem hk)
    simpa using this
  simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_star, Pi.star_apply]
  rw [mul_assoc, re_mul_comm, mul_assoc, h1, mul_one]

theorem snd_unitary_conj {k : GaugeAmbientAlgebra r s} (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) (h : GaugeAmbientAlgebra r s) (b : Fin s) :
    (k * h * star k).2 b = h.2 b := by
  have h1 : k.2 b * star (k.2 b) = 1 := by
    have := congrArg (fun p : GaugeAmbientAlgebra r s => p.2 b) (Unitary.mul_star_self_of_mem hk)
    simpa using this
  simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_star, Pi.star_apply]
  rw [mul_comm (k.2 b), mul_assoc, h1, mul_one]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_const_of_gaugeTransform_eq_self [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact ParallelSectionProperties]
    [Fact ClutchedBundleHasRoundMetric] (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X))
    (hA : M.IsConnection A) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hg : B.IsGaugeTransformation g)
    (hfix : ∀ a, ∀ x ∈ 𝒜.chartTarget a, gaugeTransform (M.frame a) (g a) (A a) x = A a x)
    (hlev : ∀ f : Fin r, M.topologicalCharge (.inl f) A ≠ 0) :
    ∃ z ∈ unitary (GaugeAmbientAlgebra r s), (∀ f, z.1 f = 1 ∨ z.1 f = -1) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, g a x = z := by
  obtain ⟨T⟩ := id hT
  haveI : ConnectedSpace X := ((Fact.out (p := ClutchedBundleHasRoundMetric)) P T (fun _ => 1) hP
    ⟨contDiffOn_const, fun _ _ => one_mem _⟩).2.2.1
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (g a) x := fun a x hx =>
    (M.frame_isSmoothOn a).differentiableAt (hg.smooth a) hx
  have hu : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ᶠ y in 𝓝 x, g a y ∈ unitary (GaugeAmbientAlgebra r s) := fun a x hx =>
    Filter.eventually_of_mem ((M.frame_isSmoothOn a).isOpen.mem_nhds hx) (hg.mem_unitary a)
  have hdg : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (M.frame a).directionalDeriv i (g a) x =
      g a x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A a x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A a x i) * g a x := fun a x hx i =>
    directionalDeriv_eq_of_gaugeTransform_eq (hd a x hx) (hu a x hx) (hfix a x hx) i
  have hconj : ∀ a b, ∀ x ∈ 𝒜.overlap a b,
      g a x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * g b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) := by
    intro a b x hx
    have hk : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
    calc g a x = g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) := by
          rw [mul_assoc, Unitary.mul_star_self_of_mem hk, mul_one]
      _ = _ := by rw [hg.mul_gaugePart_eq a b x hx]
  have hηs : B.adjointCocycle.IsSmoothSection (fun a x => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g a x)) :=
    ⟨fun a => InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn (hg.smooth a), fun a b x hx => by
      simp only [LiftedPrincipalBundle.adjointCocycle]; rw [hconj a b x hx, ofGaugeAlgebra_mul_mul_star]⟩
  have hηp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (fun y => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g a y)) x = 0 :=
    fun a x hx => PiLp.ext fun i => covariantDerivAlong_ofGaugeAlgebra_eq_zero (hd a x hx) (hu a x hx) (hfix a x hx) i
  have hpar := parallelSection_inl_eq_zero_and_inr_const M hP hT hA _ hηs hηp
  have hreal : ∀ f a, ∀ x ∈ 𝒜.chartTarget a, (g a x).1 f = (((g a x).1 f).re : ℍ) := fun f a x hx =>
    eq_re_of_imCoords_eq_zero fun m => by
      have := hpar.1 f (hlev f) a x hx m
      simpa [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl] using this
  have hvT : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hcT : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hparallel := (Fact.out (p := ParallelSectionProperties)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 hvT hcT
  have const : ∀ L : GaugeAmbientAlgebra r s →L[ℝ] ℝ,
      (∀ a b, ∀ x ∈ 𝒜.overlap a b, L (g a x) = L (g b (𝒜.transition a b x))) →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, L ((M.frame a).directionalDeriv i (g a) x) = 0) →
      ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, L (g a x) = c := fun L h1 h2 =>
    hparallel.1 (fun a x => L (g a x)) h1 (fun a => L.contDiff.comp_contDiffOn (hg.smooth a))
      (fun a x hx i => by
        show (M.frame a).directionalDeriv i (fun y => L (g a y)) x = 0
        rw [Frame.directionalDeriv_continuousLinearMap _ (hd a x hx)]; exact h2 a x hx i)
  have hQ : ∀ f : Fin r, ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, factorQuaternionRe f (g a x) = c := fun f =>
    const (factorQuaternionRe f) (fun a b x hx => by
        rw [factorQuaternionRe_apply, factorQuaternionRe_apply, hconj a b x hx, re_fst_unitary_conj (show SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) from snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx))])
      (fun a x hx i => by
        rw [hdg a x hx i, factorQuaternionRe_apply]
        simp only [Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, Quaternion.re_sub]
        rw [re_mul_comm, sub_self])
  have hC : ∀ b : Fin s, (∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, factorComplexRe b (g a x) = c) ∧
      ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, factorComplexIm b (g a x) = c := fun b =>
    ⟨const (factorComplexRe b) (fun a b' x hx => by
        rw [factorComplexRe_apply, factorComplexRe_apply, hconj a b' x hx, snd_unitary_conj (show SpinGaugeMonoid.gaugePart (B.liftedTransition a b') x ∈ unitary (GaugeAmbientAlgebra r s) from snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b' x hx))])
      (fun a x hx i => by
        rw [hdg a x hx i, factorComplexRe_apply]
        simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply, mul_comm, sub_self,
          Complex.zero_re]),
    const (factorComplexIm b) (fun a b' x hx => by
        rw [factorComplexIm_apply, factorComplexIm_apply, hconj a b' x hx, snd_unitary_conj (show SpinGaugeMonoid.gaugePart (B.liftedTransition a b') x ∈ unitary (GaugeAmbientAlgebra r s) from snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b' x hx))])
      (fun a x hx i => by
        rw [hdg a x hx i, factorComplexIm_apply]
        simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply, mul_comm, sub_self,
          Complex.zero_im])⟩
  choose cq hcq using hQ
  choose hre him using hC
  choose cr hcr using hre
  choose ci hci using him
  obtain ⟨a0, ha0⟩ := 𝒜.exists_mem_chart_source ((T.chart 0).symm 0)
  have hx0 : 𝒜.chart a0 ((T.chart 0).symm 0) ∈ 𝒜.chartTarget a0 := (𝒜.chart a0).map_source ha0
  set x0 := 𝒜.chart a0 ((T.chart 0).symm 0)
  refine ⟨g a0 x0, hg.mem_unitary a0 x0 hx0, fun f => ?_, fun a x hx => ?_⟩
  · have hn := ((mem_unitary_iff _).1 (hg.mem_unitary a0 x0 hx0)).1 f
    rw [hreal f a0 x0 hx0] at hn ⊢
    rw [Quaternion.norm_coe, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).1 hn with h | h
    · left; rw [h, Quaternion.coe_one]
    · right; rw [h, Quaternion.coe_neg, Quaternion.coe_one]
  · refine Prod.ext (funext fun f => ?_) (funext fun b => ?_)
    · rw [hreal f a x hx, hreal f a0 x0 hx0]
      congr 1
      exact (hcq f a x hx).trans (hcq f a0 x0 hx0).symm
    · exact Complex.ext ((hcr b a x hx).trans (hcr b a0 x0 hx0).symm)
        ((hci b a x hx).trans (hci b a0 x0 hx0).symm)

end
end ReducibleConnectionCharge

theorem sphereStabilizerStructure [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasMetricConnectionCalculus] [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities]
    [Fact ParallelSectionProperties] [Fact ClutchedBundleHasRoundMetric] : SphereStabilizerStructure := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M A hP hT hA
  exact ⟨fun b => ReducibleConnectionCharge.topologicalCharge_inr_eq_zero M hP hT hA b,
    fun ξ hξ hpar => ReducibleConnectionCharge.parallelSection_inl_eq_zero_and_inr_const M hP hT hA ξ hξ hpar,
    fun g hg hfix hlev => ReducibleConnectionCharge.exists_const_of_gaugeTransform_eq_self M hP hT hA g hg hfix hlev⟩

instance instFactSphereStabilizerStructure
    [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities]
    [Fact ParallelSectionProperties] [Fact ClutchedBundleHasRoundMetric] : Fact SphereStabilizerStructure := ⟨sphereStabilizerStructure⟩

end MonopoleEquations
