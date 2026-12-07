import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped ENNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace LogCuspIntegral

theorem measurePreserving_of_volume_preimage_pi {Y : Type} [MeasureSpace Y] (f : Y → (Fin 4 → ℝ)) (hf : Measurable f)
    (h : ∀ s : Fin 4 → Set ℝ, (∀ i, MeasurableSet (s i)) →
      volume (f ⁻¹' Set.univ.pi s) = volume (s 0) * volume (s 1) * (volume (s 2) * volume (s 3))) :
    MeasurePreserving f volume volume := by
  refine ⟨hf, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), h s hs, Fin.prod_univ_four]
  ring

theorem volume_re_mem_and_im_mem (a b : Set ℝ) (ha : MeasurableSet a) (hb : MeasurableSet b) :
    volume {z : ℂ | z.re ∈ a ∧ z.im ∈ b} = volume a * volume b := by
  have e : {z : ℂ | z.re ∈ a ∧ z.im ∈ b} = Complex.measurableEquivRealProd ⁻¹' (a ×ˢ b) := by
    ext z; simp
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage (ha.prod hb).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

def complexPairCoords (z : ℂ × ℂ) : Fin 4 → ℝ := ![z.1.re, z.1.im, z.2.re, z.2.im]

theorem measurePreserving_complexPairCoords : MeasurePreserving complexPairCoords volume volume := by
  refine measurePreserving_of_volume_preimage_pi complexPairCoords (by unfold complexPairCoords; fun_prop) fun s hs => ?_
  have e : complexPairCoords ⁻¹' Set.univ.pi s = {z : ℂ | z.re ∈ s 0 ∧ z.im ∈ s 1} ×ˢ {z : ℂ | z.re ∈ s 2 ∧ z.im ∈ s 3} := by
    ext z; simp [complexPairCoords, Fin.forall_fin_succ, and_assoc]
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, volume_re_mem_and_im_mem _ _ (hs 0) (hs 1), volume_re_mem_and_im_mem _ _ (hs 2) (hs 3)]

def ofToricCoords (p : (ℝ × ℝ) × (ℝ × ℝ)) : Fin 4 → ℝ := ![p.1.1, p.2.1, p.1.2, p.2.2]

theorem measurePreserving_ofToricCoords : MeasurePreserving ofToricCoords volume volume := by
  refine measurePreserving_of_volume_preimage_pi ofToricCoords (by unfold ofToricCoords; fun_prop) fun s hs => ?_
  have e : ofToricCoords ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 2) ×ˢ (s 1 ×ˢ s 3) := by
    ext p; simp [ofToricCoords, Fin.forall_fin_succ]; tauto
  simp only [e, Measure.volume_eq_prod, Measure.prod_prod]
  ring

theorem measurePreserving_of_leftInverse {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {f : A → B} {g : B → A} (hf : MeasurePreserving f μ ν) (hg : Measurable g) (hgf : ∀ x, g (f x) = x) :
    MeasurePreserving g ν μ := by
  refine ⟨hg, ?_⟩
  rw [← hf.map_eq, Measure.map_map hg hf.measurable]
  have : g ∘ f = id := funext hgf
  rw [this, Measure.map_id]

theorem measurePreserving_complexPairToRealFourSpace : MeasurePreserving complexPairToRealFourSpace volume volume :=
  (PiLp.volume_preserving_toLp (Fin 4)).comp measurePreserving_complexPairCoords

theorem measurable_complex_mk {A : Type} [MeasurableSpace A] {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (⟨f a, g a⟩ : ℂ) := by
  have : (fun a => (⟨f a, g a⟩ : ℂ)) = Complex.measurableEquivRealProd.symm ∘ fun a => (f a, g a) := by
    funext a; apply Complex.ext <;> simp
  rw [this]
  exact Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)

theorem measurable_realFourSpaceToComplexPair : Measurable realFourSpaceToComplexPair := by
  unfold realFourSpaceToComplexPair
  exact (measurable_complex_mk (by fun_prop) (by fun_prop)).prodMk (measurable_complex_mk (by fun_prop) (by fun_prop))

theorem measurePreserving_realFourSpaceToComplexPair : MeasurePreserving realFourSpaceToComplexPair volume volume :=
  measurePreserving_of_leftInverse measurePreserving_complexPairToRealFourSpace measurable_realFourSpaceToComplexPair fun z => by
    ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

def toricCoords (x : RealFourSpace) : (ℝ × ℝ) × (ℝ × ℝ) := ((x 0, x 2), (x 1, x 3))

theorem measurePreserving_toricCoords : MeasurePreserving toricCoords volume volume :=
  measurePreserving_of_leftInverse ((PiLp.volume_preserving_toLp (Fin 4)).comp measurePreserving_ofToricCoords) (by unfold toricCoords; fun_prop) fun p => by
    simp [toricCoords, ofToricCoords]

end LogCuspIntegral
end MonopoleEquations
