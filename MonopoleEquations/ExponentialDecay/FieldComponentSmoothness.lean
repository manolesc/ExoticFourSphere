import MonopoleEquations.ExponentialDecay.IteratedDerivBoundsFromRealDeriv
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

def starL : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := fun a => star a
    map_add' := fun a b => star_add a b
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem contDiff_star : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra 2 2 => star a) := starL.contDiff

theorem contDiff_adjointAction_star : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra 2 2 × GaugeAlgebra => InfinitesimalGaugeAlgebra.adjointAction (star p.1) p.2) := by
  have : (fun p : GaugeAmbientAlgebra 2 2 × GaugeAlgebra => InfinitesimalGaugeAlgebra.adjointAction (star p.1) p.2) =
      fun p => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (star p.1 * InfinitesimalGaugeAlgebra.toGaugeAlgebra p.2 * p.1) := by
    ext1 p; simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]
  rw [this]
  exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp
    (((contDiff_star.comp contDiff_fst).mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp contDiff_snd)).mul contDiff_fst)

theorem contDiff_groupAction_star (h : BifundamentalDoubletFirstRepIsQuaternionicUnitary) : ContDiff ℝ ∞ (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace => bifundamentalDoubletFirstRep.groupAction (star p.1) p.2) :=
  (h.contDiff_groupAction.comp (contDiff_star.comp contDiff_fst)).clm_apply contDiff_snd

def connectionComponentL (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := (PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i).comp (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace)
def spinorComponentL : FieldSpace →L[ℝ] MatterSpace := WithLp.sndL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace

theorem contDiffOn_firstFiberPotential {c : ℂ → FieldSpace} {V : Set ℂ} (hc : ContDiffOn ℝ ∞ c V) : ContDiffOn ℝ ∞ (firstFiberPotential c) V :=
  (connectionComponentL 1).contDiff.comp_contDiffOn hc
theorem contDiffOn_secondFiberPotential {c : ℂ → FieldSpace} {V : Set ℂ} (hc : ContDiffOn ℝ ∞ c V) : ContDiffOn ℝ ∞ (secondFiberPotential c) V :=
  (connectionComponentL 3).contDiff.comp_contDiffOn hc
theorem contDiffOn_spinorField {c : ℂ → FieldSpace} {V : Set ℂ} (hc : ContDiffOn ℝ ∞ c V) : ContDiffOn ℝ ∞ (spinorField c) V :=
  spinorComponentL.contDiff.comp_contDiffOn hc
theorem contDiffOn_potentialRe {m : WarpedMetric} {c : ℂ → FieldSpace} {V : Set ℂ} (hσ : ContDiffOn ℝ ∞ m.logConformalFactor V) (hc : ContDiffOn ℝ ∞ c V) :
    ContDiffOn ℝ ∞ (potentialRe m c) V :=
  (Real.contDiff_exp.comp_contDiffOn hσ).smul ((connectionComponentL 0).contDiff.comp_contDiffOn hc)
theorem contDiffOn_potentialIm {m : WarpedMetric} {c : ℂ → FieldSpace} {V : Set ℂ} (hσ : ContDiffOn ℝ ∞ m.logConformalFactor V) (hc : ContDiffOn ℝ ∞ c V) :
    ContDiffOn ℝ ∞ (potentialIm m c) V :=
  (Real.contDiff_exp.comp_contDiffOn hσ).smul ((connectionComponentL 2).contDiff.comp_contDiffOn hc)

def coordComponents (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace := (potentialRe m c z, potentialIm m c z, firstFiberPotential c z, secondFiberPotential c z, spinorField c z)

theorem contDiffOn_coordComponents {m : WarpedMetric} {c : ℂ → FieldSpace} {V : Set ℂ} (hσ : ContDiffOn ℝ ∞ m.logConformalFactor V) (hc : ContDiffOn ℝ ∞ c V) :
    ContDiffOn ℝ ∞ (coordComponents m c) V :=
  (contDiffOn_potentialRe hσ hc).prodMk ((contDiffOn_potentialIm hσ hc).prodMk ((contDiffOn_firstFiberPotential hc).prodMk ((contDiffOn_secondFiberPotential hc).prodMk (contDiffOn_spinorField hc))))

theorem iteratedFDerivBoundedOn_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {S : Set ℂ} {j j' : ℕ}
    {K K' : ℝ} (h : IteratedFDerivBoundedOn j K f S) (hj : j' ≤ j) (hK : K ≤ K') : IteratedFDerivBoundedOn j' K' f S :=
  fun i hi x hx => (h i (hi.trans hj) x hx).trans hK

theorem iteratedFDerivBoundedOn_singleton_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hfg : ∀ z ∈ U, f z = g z) {x : ℂ} (hx : x ∈ U) {j : ℕ} {K : ℝ} (h : IteratedFDerivBoundedOn j K g {x}) :
    IteratedFDerivBoundedOn j K f {x} := by
  intro i hi y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rw [iteratedFDeriv_congr_of_isOpen hU hfg hx i]
  exact h i hi y rfl

theorem iteratedFDerivBoundedOn_clm_comp_of_norm_le_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {S : Set ℂ} (hS : S ⊆ U) {j : ℕ} {K : ℝ} (h : IteratedFDerivBoundedOn j K f S) : IteratedFDerivBoundedOn j K (fun z => L (f z)) S := by
  intro i hi x hx
  refine (iteratedFDerivNorm_comp_clm_le L hU hf (hS hx) i).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h i hi x hx)

theorem norm_fst_le_one {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ‖ContinuousLinearMap.fst ℝ A B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v
theorem norm_snd_le_one {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ‖ContinuousLinearMap.snd ℝ A B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
theorem norm_comp_le_one {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (L₁ : B →L[ℝ] D) (L₂ : A →L[ℝ] B) (h₁ : ‖L₁‖ ≤ 1)
    (h₂ : ‖L₂‖ ≤ 1) : ‖L₁.comp L₂‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg L₁, norm_nonneg L₂])

theorem iteratedFDerivBoundedOn_components_of_coordComponents {m : WarpedMetric} {c : ℂ → FieldSpace} {U : Set ℂ} (hU : IsOpen U) (hσ : ContDiffOn ℝ ∞ m.logConformalFactor U)
    (hc : ContDiffOn ℝ ∞ c U) {S : Set ℂ} (hS : S ⊆ U) {j : ℕ} {K : ℝ} (h : IteratedFDerivBoundedOn j K (coordComponents m c) S) :
    IteratedFDerivBoundedOn j K (potentialRe m c) S ∧ IteratedFDerivBoundedOn j K (potentialIm m c) S ∧ IteratedFDerivBoundedOn j K (firstFiberPotential c) S ∧ IteratedFDerivBoundedOn j K (secondFiberPotential c) S ∧ IteratedFDerivBoundedOn j K (spinorField c) S := by
  have ht := contDiffOn_coordComponents hσ hc
  have f1 := norm_fst_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace)
  have s1 := norm_snd_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace)
  have f2 := norm_fst_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × GaugeAlgebra × MatterSpace)
  have s2 := norm_snd_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × GaugeAlgebra × MatterSpace)
  have f3 := norm_fst_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × MatterSpace)
  have s3 := norm_snd_le_one (A := GaugeAlgebra) (B := GaugeAlgebra × MatterSpace)
  have f4 := norm_fst_le_one (A := GaugeAlgebra) (B := MatterSpace)
  have s4 := norm_snd_le_one (A := GaugeAlgebra) (B := MatterSpace)
  refine ⟨iteratedFDerivBoundedOn_clm_comp_of_norm_le_one _ f1 hU ht hS h, iteratedFDerivBoundedOn_clm_comp_of_norm_le_one _ (norm_comp_le_one _ _ f2 s1) hU ht hS h,
    iteratedFDerivBoundedOn_clm_comp_of_norm_le_one _ (norm_comp_le_one _ _ f3 (norm_comp_le_one _ _ s2 s1)) hU ht hS h,
    iteratedFDerivBoundedOn_clm_comp_of_norm_le_one _ (norm_comp_le_one _ _ f4 (norm_comp_le_one _ _ s3 (norm_comp_le_one _ _ s2 s1))) hU ht hS h,
    iteratedFDerivBoundedOn_clm_comp_of_norm_le_one _ (norm_comp_le_one _ _ s4 (norm_comp_le_one _ _ s3 (norm_comp_le_one _ _ s2 s1))) hU ht hS h⟩

theorem fiberPotentials_spinorField_eq_star_gaugeAction [hF : Fact GaugeActionCoordFormulas] (m : WarpedMetric) (U : Set ℂ) (hm : m.IsSmoothPositiveOn U) (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge U g)
    (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c U) (z : ℂ) (hz : z ∈ U) :
    firstFiberPotential c z = InfinitesimalGaugeAlgebra.adjointAction (star (g z)) (firstFiberPotential (planarGaugeAction m g c) z) ∧ secondFiberPotential c z = InfinitesimalGaugeAlgebra.adjointAction (star (g z)) (secondFiberPotential (planarGaugeAction m g c) z) ∧
    spinorField c z = bifundamentalDoubletFirstRep.groupAction (star (g z)) (spinorField (planarGaugeAction m g c) z) := by
  have GF : GaugeActionCoordFormulas := hF.out
  set g' : ℂ → GaugeAmbientAlgebra 2 2 := fun z => star (g z) with hg'def
  have hg' : IsSmoothUnitaryGauge U g' := ⟨contDiff_star.comp_contDiffOn hg.contDiffOn, fun z hz => Unitary.star_mem (hg.mem_unitary z hz)⟩
  have h1 : IsSmoothUnitaryGauge U (1 : ℂ → GaugeAmbientAlgebra 2 2) := ⟨contDiffOn_const, fun z _ => one_mem _⟩
  have hgg : IsSmoothUnitaryGauge U (g' * g) := ⟨hg'.contDiffOn.mul hg.contDiffOn, fun z hz => mul_mem (hg'.mem_unitary z hz) (hg.mem_unitary z hz)⟩
  have e1 : (g' * g) z = 1 := by
    simp only [Pi.mul_apply, hg'def]
    exact Unitary.star_mul_self_of_mem (hg.mem_unitary z hz)
  have A := GF m U hm g' hg' c hc
  have B := GF m U hm g' hg' (planarGaugeAction m g c) (GF m U hm g hg c hc).1
  have Cc := GF m U hm (g' * g) hgg c hc
  have D := GF m U hm 1 h1 c hc
  have hcomp : planarGaugeAction m (g' * g) c z = planarGaugeAction m g' (planarGaugeAction m g c) z := A.2.1 g hg z hz
  have hone : planarGaugeAction m 1 c z = c z := D.2.2.1 z hz
  refine ⟨?_, ?_, ?_⟩
  · calc firstFiberPotential c z = firstFiberPotential (planarGaugeAction m 1 c) z := by simp only [firstFiberPotential, hone]
      _ = InfinitesimalGaugeAlgebra.adjointAction ((1 : ℂ → GaugeAmbientAlgebra 2 2) z) (firstFiberPotential c z) := (D.2.2.2 z hz).2.2.1
      _ = InfinitesimalGaugeAlgebra.adjointAction ((g' * g) z) (firstFiberPotential c z) := by rw [e1]; rfl
      _ = firstFiberPotential (planarGaugeAction m (g' * g) c) z := (Cc.2.2.2 z hz).2.2.1.symm
      _ = firstFiberPotential (planarGaugeAction m g' (planarGaugeAction m g c)) z := by simp only [firstFiberPotential, hcomp]
      _ = InfinitesimalGaugeAlgebra.adjointAction (g' z) (firstFiberPotential (planarGaugeAction m g c) z) := (B.2.2.2 z hz).2.2.1
  · calc secondFiberPotential c z = secondFiberPotential (planarGaugeAction m 1 c) z := by simp only [secondFiberPotential, hone]
      _ = InfinitesimalGaugeAlgebra.adjointAction ((1 : ℂ → GaugeAmbientAlgebra 2 2) z) (secondFiberPotential c z) := (D.2.2.2 z hz).2.2.2.1
      _ = InfinitesimalGaugeAlgebra.adjointAction ((g' * g) z) (secondFiberPotential c z) := by rw [e1]; rfl
      _ = secondFiberPotential (planarGaugeAction m (g' * g) c) z := (Cc.2.2.2 z hz).2.2.2.1.symm
      _ = secondFiberPotential (planarGaugeAction m g' (planarGaugeAction m g c)) z := by simp only [secondFiberPotential, hcomp]
      _ = InfinitesimalGaugeAlgebra.adjointAction (g' z) (secondFiberPotential (planarGaugeAction m g c) z) := (B.2.2.2 z hz).2.2.2.1
  · calc spinorField c z = spinorField (planarGaugeAction m 1 c) z := by simp only [spinorField, hone]
      _ = bifundamentalDoubletFirstRep.groupAction ((1 : ℂ → GaugeAmbientAlgebra 2 2) z) (spinorField c z) := (D.2.2.2 z hz).2.2.2.2.1
      _ = bifundamentalDoubletFirstRep.groupAction ((g' * g) z) (spinorField c z) := by rw [e1]; rfl
      _ = spinorField (planarGaugeAction m (g' * g) c) z := (Cc.2.2.2 z hz).2.2.2.2.1.symm
      _ = spinorField (planarGaugeAction m g' (planarGaugeAction m g c)) z := by simp only [spinorField, hcomp]
      _ = bifundamentalDoubletFirstRep.groupAction (g' z) (spinorField (planarGaugeAction m g c) z) := (B.2.2.2 z hz).2.2.2.2.1

end UniformIteratedDerivBounds
end MonopoleEquations
