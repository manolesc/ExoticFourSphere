import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformedComponentBounds
open PlanarFieldEquations

abbrev CoordinateComponents : Type := GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace

theorem natCast_le_coe_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem inSlice_mono {a b : ℝ} (h : a ≤ b) {v : MatterSpace} (hv : InSlice a v) : InSlice b v := ⟨hv.1.trans h, hv.2⟩

theorem isSmoothPositiveOn_mono {m : WarpedMetric} {U U' : Set ℂ} (hm : m.IsSmoothPositiveOn U) (ho : IsOpen U') (hs : U' ⊆ U) :
    m.IsSmoothPositiveOn U' :=
  ⟨ho, hm.contDiffOn_logConformalFactor.mono hs, hm.contDiffOn_firstFiberWarp.mono hs, hm.contDiffOn_secondFiberWarp.mono hs, fun z hz => hm.fiberWarps_pos z (hs hz)⟩

theorem isSmoothUnitaryGauge_mono {U U' : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : IsSmoothUnitaryGauge U g) (hs : U' ⊆ U) : IsSmoothUnitaryGauge U' g :=
  ⟨h.contDiffOn.mono hs, fun z hz => h.mem_unitary z (hs hz)⟩

theorem contDiffOn_coordComponents {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (coordComponents m c) U := by
  have hL : ∀ (L : FieldSpace →L[ℝ] GaugeAlgebra), ContDiffOn ℝ ∞ (fun x => L (c x)) U :=
    fun L => L.contDiff.comp_contDiffOn hc
  have he : ContDiffOn ℝ ∞ (fun x => Real.exp (m.logConformalFactor x)) U := Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor
  refine ((he.smul (hL (piLpProj GaugeAlgebra 0 ∘L orthogonalSumFst _ _))).prodMk ((he.smul (hL (piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst _ _))).prodMk
    ((hL (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst _ _)).prodMk ((hL (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst _ _)).prodMk
    ((orthogonalSumSnd _ _ : FieldSpace →L[ℝ] MatterSpace).contDiff.comp_contDiffOn hc))))).congr ?_
  intro x _
  simp [PlanarFieldEquations.coordComponents, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, spinorField, orthogonalSumFst, orthogonalSumSnd]

theorem coordComponents_congr (m : WarpedMetric) {c c' : ℂ → FieldSpace} {x : ℂ} (h : c x = c' x) : coordComponents m c x = coordComponents m c' x := by
  simp [PlanarFieldEquations.coordComponents, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, spinorField, h]

theorem gaugeAction_congr (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) {c c' : ℂ → FieldSpace} {x : ℂ} (h : c x = c' x) :
    planarGaugeAction m g c x = planarGaugeAction m g c' x := by
  have hp : planeComplexCoord (complexEmbedding x) = x := Complex.ext (by simp [planeComplexCoord, complexEmbedding]) (by simp [planeComplexCoord, complexEmbedding])
  simp only [planarGaugeAction, gaugeTransform, liftedPotential, hp, h]

theorem adjointAction_apply (g : GaugeAmbientAlgebra 2 2) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

def signCentralElements : Set (GaugeAmbientAlgebra 2 2) := {g | ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![e₁, e₁]}

theorem signCentralElements_finite : signCentralElements.Finite := by
  have : signCentralElements ⊆ (fun p : ℝ × ℝ => (centralElement ![p.1, p.2] ![(p.1 : ℂ), p.1] : GaugeAmbientAlgebra 2 2)) ''
      (({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ)) := by
    rintro g ⟨e₁, e₂, h₁, h₂, rfl⟩
    refine ⟨(e₁, e₂), ⟨?_, ?_⟩, rfl⟩
    · rcases h₁ with h | h <;> simp [h]
    · rcases h₂ with h | h <;> simp [h]
  exact (((Set.toFinite _).prod (Set.toFinite _)).image _).subset this

theorem mul_comm_of_mem_signCentralElements {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ signCentralElements) (a : GaugeAmbientAlgebra 2 2) : γ * a = a * γ := by
  obtain ⟨e₁, e₂, -, -, rfl⟩ := hγ
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [centralElement, Prod.fst_mul, Pi.mul_apply]; exact Quaternion.coe_commutes _ _
  · simp only [centralElement, Prod.snd_mul, Pi.mul_apply]; exact mul_comm _ _

theorem adjointAction_eq_self_of_mem_signCentralElements {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ signCentralElements) (hu : γ ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    InfinitesimalGaugeAlgebra.adjointAction γ ξ = ξ := by
  rw [adjointAction_apply, mul_comm_of_mem_signCentralElements hγ, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one, ofGaugeAlgebra_toGaugeAlgebra]

theorem norm_groupAction_of_mem_unitary (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.groupAction u v‖ = ‖v‖ := by
  have h := hV.inner_groupAction_left u v (bifundamentalDoubletFirstRep.groupAction u v)
  have e : bifundamentalDoubletFirstRep.groupAction (star u) (bifundamentalDoubletFirstRep.groupAction u v) = v := by
    rw [show bifundamentalDoubletFirstRep.groupAction (star u) (bifundamentalDoubletFirstRep.groupAction u v) = (bifundamentalDoubletFirstRep.groupAction (star u) * bifundamentalDoubletFirstRep.groupAction u) v from rfl, ← hV.groupAction_mul, Unitary.star_mul_self_of_mem hu, hV.groupAction_one]
    rfl
  rw [e] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, h]

theorem norm_le_one_of_mem_unitary {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖u‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary hu).le

def algebraConversionNormBound : ℝ := max (‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAlgebra)‖ * ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖) 1

theorem norm_adjointAction_le {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : ‖InfinitesimalGaugeAlgebra.adjointAction u ξ‖ ≤ algebraConversionNormBound * ‖ξ‖ := by
  rw [adjointAction_apply]
  have h1 := norm_le_one_of_mem_unitary hu
  have h2 : ‖star u‖ ≤ 1 := by rw [norm_star]; exact h1
  calc ‖InfinitesimalGaugeAlgebra.ofGaugeAlgebra (u * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star u)‖ ≤ ‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAlgebra)‖ * ‖u * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAlgebra)‖ * (‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * ‖ξ‖) := by
        gcongr
        calc ‖u * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star u‖ ≤ ‖u‖ * ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ‖ * ‖star u‖ :=
              (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
          _ ≤ 1 * ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ‖ * 1 := by gcongr
          _ ≤ _ := by simpa using ContinuousLinearMap.le_opNorm _ _
    _ ≤ algebraConversionNormBound * ‖ξ‖ := by rw [← mul_assoc]; gcongr; exact le_max_left _ _

def constantGaugeAction (u : GaugeAmbientAlgebra 2 2) : CoordinateComponents →L[ℝ] CoordinateComponents :=
  (InfinitesimalGaugeAlgebra.adjointAction u).prodMap ((InfinitesimalGaugeAlgebra.adjointAction u).prodMap ((InfinitesimalGaugeAlgebra.adjointAction u).prodMap ((InfinitesimalGaugeAlgebra.adjointAction u).prodMap (bifundamentalDoubletFirstRep.groupAction u))))

theorem norm_constantGaugeAction_le (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {u : GaugeAmbientAlgebra 2 2} (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖constantGaugeAction u‖ ≤ algebraConversionNormBound := by
  have hb : 1 ≤ algebraConversionNormBound := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y => ?_
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hy2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have hy3 : ‖y.2.2.1‖ ≤ ‖y‖ := (norm_fst_le _).trans ((norm_snd_le y.2).trans (norm_snd_le y))
  have hy4 : ‖y.2.2.2.1‖ ≤ ‖y‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le y.2).trans (norm_snd_le y)))
  have hy5 : ‖y.2.2.2.2‖ ≤ ‖y‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le y.2).trans (norm_snd_le y)))
  have hn : 0 ≤ ‖y‖ := norm_nonneg _
  show ‖(InfinitesimalGaugeAlgebra.adjointAction u y.1, InfinitesimalGaugeAlgebra.adjointAction u y.2.1, InfinitesimalGaugeAlgebra.adjointAction u y.2.2.1, InfinitesimalGaugeAlgebra.adjointAction u y.2.2.2.1, bifundamentalDoubletFirstRep.groupAction u y.2.2.2.2)‖ ≤ _
  simp only [norm_prod_le_iff]
  refine ⟨(norm_adjointAction_le hu _).trans (by gcongr), (norm_adjointAction_le hu _).trans (by gcongr),
    (norm_adjointAction_le hu _).trans (by gcongr), (norm_adjointAction_le hu _).trans (by gcongr), ?_⟩
  rw [norm_groupAction_of_mem_unitary hV hu]; nlinarith

theorem coordComponents_gaugeAction_const (hGF : GaugeActionCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {u : GaugeAmbientAlgebra 2 2}
    (hu : u ∈ unitary (GaugeAmbientAlgebra 2 2)) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) {x : ℂ} (hx : x ∈ U) :
    coordComponents m (planarGaugeAction m (fun _ => u) c) x = constantGaugeAction u (coordComponents m c x) := by
  obtain ⟨-, -, -, hz⟩ := hGF m U hm (fun _ => u) ⟨contDiffOn_const, fun _ _ => hu⟩ c hc
  obtain ⟨hAt, hAh, h1, h3, hph, -⟩ := hz x hx
  simp [PlanarFieldEquations.coordComponents, hAt, hAh, h1, h3, hph, constantGaugeAction, derivAlongReal, derivAlongImag]

theorem norm_iteratedFDeriv_le_of_eventuallyEq_comp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) {f : ℂ → A} {F : ℂ → B} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z)
    (hF : F =ᶠ[𝓝 z] fun x => L (f x)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i F z‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i f z‖ := by
  rw [(hF.iteratedFDeriv ℝ i).eq_of_nhds]
  exact L.norm_iteratedFDeriv_comp_left hf (natCast_le_coe_top i)

end GaugeTransformedComponentBounds
end MonopoleEquations
