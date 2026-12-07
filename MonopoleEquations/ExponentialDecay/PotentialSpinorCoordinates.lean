import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.PotentialSpinorCoordinates
open PlanarFieldEquations

abbrev PotentialSpinorSpace : Type := OrthogonalSum (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace
abbrev MetricCoefficientTuple : Type := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev CoefficientSpace : Type := MetricCoefficientTuple × BoundedPolynomialMap

def mkPotentialSpinor (x y : GaugeAlgebra) (v : MatterSpace) : PotentialSpinorSpace := WithLp.toLp 2 (WithLp.toLp 2 (x, y), v)
@[simp] theorem mkPotentialSpinor_fst_fst (x y : GaugeAlgebra) (v : MatterSpace) : (mkPotentialSpinor x y v).fst.fst = x := rfl
@[simp] theorem mkPotentialSpinor_fst_snd (x y : GaugeAlgebra) (v : MatterSpace) : (mkPotentialSpinor x y v).fst.snd = y := rfl
@[simp] theorem mkPotentialSpinor_snd (x y : GaugeAlgebra) (v : MatterSpace) : (mkPotentialSpinor x y v).snd = v := rfl
theorem mkPotentialSpinor_eta (u : PotentialSpinorSpace) : mkPotentialSpinor u.fst.fst u.fst.snd u.snd = u := rfl
theorem mkPotentialSpinor_add (x y x' y' : GaugeAlgebra) (v v' : MatterSpace) : mkPotentialSpinor x y v + mkPotentialSpinor x' y' v' = mkPotentialSpinor (x + x') (y + y') (v + v') := rfl
theorem mkPotentialSpinor_smul (r : ℝ) (x y : GaugeAlgebra) (v : MatterSpace) : r • mkPotentialSpinor x y v = mkPotentialSpinor (r • x) (r • y) (r • v) := rfl
theorem mkPotentialSpinor_neg (x y : GaugeAlgebra) (v : MatterSpace) : -mkPotentialSpinor x y v = mkPotentialSpinor (-x) (-y) (-v) := rfl

def potentialSpinorField (c : ℂ → FieldSpace) (z : ℂ) : PotentialSpinorSpace := mkPotentialSpinor (firstFiberPotential c z) (secondFiberPotential c z) (spinorField c z)
def metricCoefficients (m : WarpedMetric) (z : ℂ) : MetricCoefficientTuple :=
  (Real.exp (m.logConformalFactor z), derivAlongReal m.logConformalFactor z, derivAlongImag m.logConformalFactor z, derivAlongReal (logFirstFiberWarp m) z, derivAlongImag (logFirstFiberWarp m) z, derivAlongReal (logSecondFiberWarp m) z, derivAlongImag (logSecondFiberWarp m) z)
def coefficientField (m : WarpedMetric) (e : ℂ → BoundedPolynomialMap) (z : ℂ) : CoefficientSpace := (metricCoefficients m z, e z)

def lowerOrderCurvatureTerm (t : GaugeFactor 2 2 → ℝ) (p : CoefficientSpace × PotentialSpinorSpace) : GaugeAlgebra :=
  (p.1.1.1 ^ 2) • (scaledPolarizedMomentMap t p.2.snd p.2.snd 1 - InfinitesimalGaugeAlgebra.bracket p.2.fst.snd p.2.fst.fst + (p.1.2.eval p.2.snd).fst 1)

def lowerOrderSystemTerm (t : GaugeFactor 2 2 → ℝ) (p : CoefficientSpace × PotentialSpinorSpace) : PotentialSpinorSpace :=
  mkPotentialSpinor (p.1.1.1 • ((p.1.2.eval p.2.snd).fst 0 + scaledPolarizedMomentMap t p.2.snd p.2.snd 0) - p.1.1.2.2.2.1 • p.2.fst.fst -
        p.1.1.2.2.2.2.2.2 • p.2.fst.snd)
    (p.1.1.1 • ((p.1.2.eval p.2.snd).fst 2 + scaledPolarizedMomentMap t p.2.snd p.2.snd 2) - p.1.1.2.2.2.2.2.1 • p.2.fst.snd +
        p.1.1.2.2.2.2.1 • p.2.fst.fst)
    (p.1.1.1 • (p.1.2.eval p.2.snd).snd - (1 / 2 : ℝ) • ((p.1.1.2.1 + p.1.1.2.2.2.1 + p.1.1.2.2.2.2.2.1) • p.2.snd -
        (p.1.1.2.2.1 + p.1.1.2.2.2.2.1 + p.1.1.2.2.2.2.2.2) • imaginaryUnitAction 1 p.2.snd) +
      p.1.1.1 • (imaginaryUnitAction 0 (infinitesimalRepresentation p.2.fst.fst p.2.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation p.2.fst.snd p.2.snd)))

def projFirstPotential : PotentialSpinorSpace →L[ℝ] GaugeAlgebra := orthogonalSumFst GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace
def projSecondPotential : PotentialSpinorSpace →L[ℝ] GaugeAlgebra := orthogonalSumSnd GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace
def projSpinor : PotentialSpinorSpace →L[ℝ] MatterSpace := orthogonalSumSnd (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace
def prodPotentialSpinorCLM {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f g : X →L[ℝ] GaugeAlgebra) (h : X →L[ℝ] MatterSpace) :
    X →L[ℝ] PotentialSpinorSpace := orthogonalSumProd (orthogonalSumProd f g) h
@[simp] theorem prodPotentialSpinorCLM_apply {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f g : X →L[ℝ] GaugeAlgebra)
    (h : X →L[ℝ] MatterSpace) (x : X) : prodPotentialSpinorCLM f g h x = mkPotentialSpinor (f x) (g x) (h x) := rfl
@[simp] theorem projFirstPotential_apply (u : PotentialSpinorSpace) : projFirstPotential u = u.fst.fst := rfl
@[simp] theorem projSecondPotential_apply (u : PotentialSpinorSpace) : projSecondPotential u = u.fst.snd := rfl
@[simp] theorem projSpinor_apply (u : PotentialSpinorSpace) : projSpinor u = u.snd := rfl
def complexStructure : PotentialSpinorSpace →L[ℝ] PotentialSpinorSpace := prodPotentialSpinorCLM (-projSecondPotential) projFirstPotential (imaginaryUnitAction 1 ∘L projSpinor)
@[simp] theorem complexStructure_apply (u : PotentialSpinorSpace) : complexStructure u = mkPotentialSpinor (-u.fst.snd) u.fst.fst (imaginaryUnitAction 1 u.snd) := rfl
def injFirstPotential : GaugeAlgebra →L[ℝ] PotentialSpinorSpace := prodPotentialSpinorCLM (ContinuousLinearMap.id ℝ GaugeAlgebra) 0 0
def injSecondPotential : GaugeAlgebra →L[ℝ] PotentialSpinorSpace := prodPotentialSpinorCLM 0 (ContinuousLinearMap.id ℝ GaugeAlgebra) 0
def injSpinor : MatterSpace →L[ℝ] PotentialSpinorSpace := prodPotentialSpinorCLM 0 0 (ContinuousLinearMap.id ℝ MatterSpace)
@[simp] theorem injFirstPotential_apply (x : GaugeAlgebra) : injFirstPotential x = mkPotentialSpinor x 0 0 := rfl
@[simp] theorem injSecondPotential_apply (x : GaugeAlgebra) : injSecondPotential x = mkPotentialSpinor 0 x 0 := rfl
@[simp] theorem injSpinor_apply (x : MatterSpace) : injSpinor x = mkPotentialSpinor 0 0 x := rfl
def blockBilinear {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (I : W →L[ℝ] PotentialSpinorSpace) (P : PotentialSpinorSpace →L[ℝ] W') (Bm : GaugeAlgebra →L[ℝ] W' →L[ℝ] W) : GaugeAlgebra →L[ℝ] PotentialSpinorSpace →L[ℝ] PotentialSpinorSpace :=
  ContinuousLinearMap.compL ℝ PotentialSpinorSpace W PotentialSpinorSpace I ∘L (ContinuousLinearMap.compL ℝ PotentialSpinorSpace W' W).flip P ∘L Bm
@[simp] theorem blockBilinear_apply {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] (I : W →L[ℝ] PotentialSpinorSpace) (P : PotentialSpinorSpace →L[ℝ] W') (Bm : GaugeAlgebra →L[ℝ] W' →L[ℝ] W) (a : GaugeAlgebra) (u : PotentialSpinorSpace) :
    blockBilinear I P Bm a u = I (Bm a (P u)) := rfl
def firstCouplingBilinear : GaugeAlgebra →L[ℝ] PotentialSpinorSpace →L[ℝ] PotentialSpinorSpace := -(blockBilinear injFirstPotential projFirstPotential InfinitesimalGaugeAlgebra.bracket + blockBilinear injSecondPotential projSecondPotential InfinitesimalGaugeAlgebra.bracket + blockBilinear injSpinor projSpinor infinitesimalRepresentation)
def secondCouplingBilinear : GaugeAlgebra →L[ℝ] PotentialSpinorSpace →L[ℝ] PotentialSpinorSpace :=
  -blockBilinear injFirstPotential projSecondPotential InfinitesimalGaugeAlgebra.bracket + blockBilinear injSecondPotential projFirstPotential InfinitesimalGaugeAlgebra.bracket + blockBilinear injSpinor projSpinor (ContinuousLinearMap.compL ℝ MatterSpace MatterSpace MatterSpace (imaginaryUnitAction 1) ∘L infinitesimalRepresentation)
theorem firstCouplingBilinear_apply (a : GaugeAlgebra) (u : PotentialSpinorSpace) :
    firstCouplingBilinear a u = mkPotentialSpinor (-InfinitesimalGaugeAlgebra.bracket a u.fst.fst) (-InfinitesimalGaugeAlgebra.bracket a u.fst.snd) (-infinitesimalRepresentation a u.snd) := by
  simp only [firstCouplingBilinear, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, blockBilinear_apply, injFirstPotential_apply,
    injSecondPotential_apply, injSpinor_apply, projFirstPotential_apply, projSecondPotential_apply, projSpinor_apply, mkPotentialSpinor_add, mkPotentialSpinor_neg]
  simp
theorem secondCouplingBilinear_apply (b : GaugeAlgebra) (u : PotentialSpinorSpace) :
    secondCouplingBilinear b u = mkPotentialSpinor (-InfinitesimalGaugeAlgebra.bracket b u.fst.snd) (InfinitesimalGaugeAlgebra.bracket b u.fst.fst) (imaginaryUnitAction 1 (infinitesimalRepresentation b u.snd)) := by
  simp only [secondCouplingBilinear, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, blockBilinear_apply, injFirstPotential_apply,
    injSecondPotential_apply, injSpinor_apply, projFirstPotential_apply, projSecondPotential_apply, projSpinor_apply, mkPotentialSpinor_add, mkPotentialSpinor_neg,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.compL_apply]
  simp

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep

theorem imaginaryUnitAction_one_apply_apply (v : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 v) = -v := by
  have e : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by ext <;> simp [imaginaryUnits]
  have : imaginaryUnitAction 1 (imaginaryUnitAction 1 v) = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1 * imaginaryUnits 1) v := by simp [imaginaryUnitAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]
  rw [this, e, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
theorem inner_imaginaryUnitAction_left (k : Fin 3) (v w : MatterSpace) : ⟪imaginaryUnitAction k v, w⟫ = -⟪v, imaginaryUnitAction k w⟫ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg k v w
theorem inner_potentialSpinor_eq (u w : PotentialSpinorSpace) : ⟪u, w⟫ = ⟪u.fst.fst, w.fst.fst⟫ + ⟪u.fst.snd, w.fst.snd⟫ + ⟪u.snd, w.snd⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl

theorem isOrthogonalComplexStructure_complexStructure : IsOrthogonalComplexStructure complexStructure := by
  refine ⟨fun u => ?_, fun u w => ?_⟩
  · rw [complexStructure_apply, complexStructure_apply]; simp only [mkPotentialSpinor_fst_fst, mkPotentialSpinor_fst_snd, mkPotentialSpinor_snd, imaginaryUnitAction_one_apply_apply]
    rw [← mkPotentialSpinor_neg, mkPotentialSpinor_eta]
  · rw [inner_potentialSpinor_eq, inner_potentialSpinor_eq]; simp only [complexStructure_apply, mkPotentialSpinor_fst_fst, mkPotentialSpinor_fst_snd, mkPotentialSpinor_snd, inner_imaginaryUnitAction_left]
    simp only [inner_neg_left, inner_neg_right]; ring

instance instFiniteDimensionalContinuousMultilinearMapMatterSpace (d : ℕ) : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace) := by
  have : FiniteDimensional ℝ (MultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace) := Module.Finite.multilinearMap
  exact Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ)
    (M₁ := fun _ : Fin d => MatterSpace) (M₂ := EquationSpace)) ContinuousMultilinearMap.toMultilinearMap_injective
instance instFiniteDimensionalRealPolynomialSpace : FiniteDimensional ℝ BoundedPolynomialMap := by
  unfold BoundedPolynomialMap; infer_instance

section
variable (hev : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2))
include hev
theorem contDiff_eval : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.2.eval p.2.snd) :=
  hev.comp ((contDiff_snd.comp contDiff_fst).prodMk ((orthogonalSumSnd (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace).contDiff.comp contDiff_snd))
omit hev in
theorem contDiff_bilinear_apply {X Y Z' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (B : X →L[ℝ] Y →L[ℝ] Z') {f : CoefficientSpace × PotentialSpinorSpace → X} {g : CoefficientSpace × PotentialSpinorSpace → Y}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun p => B (f p) (g p)) :=
  (B.contDiff.comp hf).clm_apply hg
omit hev in
theorem contDiff_clm_apply {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f : CoefficientSpace × PotentialSpinorSpace → X} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun p => L (f p)) :=
  L.contDiff.comp hf
def gaugeComponentProj (k : Fin 3) : EquationSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 3 => GaugeAlgebra) k ∘L orthogonalSumFst (SelfDualTensor GaugeAlgebra) MatterSpace
omit hev in
@[simp] theorem gaugeComponentProj_apply (k : Fin 3) (w : EquationSpace) : gaugeComponentProj k w = w.fst k := rfl
def matterProj : EquationSpace →L[ℝ] MatterSpace := orthogonalSumSnd (SelfDualTensor GaugeAlgebra) MatterSpace
omit hev in
theorem contDiff_snd_fst_fst : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.2.fst.fst) := projFirstPotential.contDiff.comp contDiff_snd
omit hev in
theorem contDiff_snd_fst_snd : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.2.fst.snd) := projSecondPotential.contDiff.comp contDiff_snd
omit hev in
theorem contDiff_snd_snd : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.2.snd) := projSpinor.contDiff.comp contDiff_snd
omit hev in
theorem mkPotentialSpinor_eq (x y : GaugeAlgebra) (v : MatterSpace) : mkPotentialSpinor x y v = injFirstPotential x + injSecondPotential y + injSpinor v := by
  simp only [injFirstPotential_apply, injSecondPotential_apply, injSpinor_apply, mkPotentialSpinor_add]; simp
omit hev in
theorem contDiff_mkPotentialSpinor {f g : CoefficientSpace × PotentialSpinorSpace → GaugeAlgebra} {h : CoefficientSpace × PotentialSpinorSpace → MatterSpace} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (fun p => mkPotentialSpinor (f p) (g p) (h p)) := by
  simp only [mkPotentialSpinor_eq]
  exact ((contDiff_clm_apply injFirstPotential hf).add (contDiff_clm_apply injSecondPotential hg)).add (contDiff_clm_apply injSpinor hh)
theorem contDiff_lowerOrderCurvatureTerm (t : GaugeFactor 2 2 → ℝ) : ContDiff ℝ ∞ (lowerOrderCurvatureTerm t) := by
  have h1 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1) := by fun_prop
  have h2 := contDiff_clm_apply (InfinitesimalGaugeAlgebra.couplingScale t) (contDiff_bilinear_apply (bifundamentalDoubletFirstRep.polarizedMomentMap 1) contDiff_snd_snd contDiff_snd_snd)
  have h3 := contDiff_bilinear_apply InfinitesimalGaugeAlgebra.bracket contDiff_snd_fst_snd contDiff_snd_fst_fst
  have h4 := contDiff_clm_apply (gaugeComponentProj 1) (contDiff_eval hev)
  exact (h1.pow 2).smul ((h2.sub h3).add h4)
theorem contDiff_lowerOrderSystemTerm (t : GaugeFactor 2 2 → ℝ) : ContDiff ℝ ∞ (lowerOrderSystemTerm t) := by
  have t0 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have t1 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have t2 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.2.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have t3 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.2.2.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have hproj : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.2.2.2.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have t5 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.2.2.2.2.1) := by
    set_option maxHeartbeats 400000 in fun_prop
  have t6 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.2.2.2.2.2.2) := by
    set_option maxHeartbeats 400000 in fun_prop
  have tm : ∀ k, ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => scaledPolarizedMomentMap t p.2.snd p.2.snd k) := fun k =>
    contDiff_clm_apply (InfinitesimalGaugeAlgebra.couplingScale t) (contDiff_bilinear_apply (bifundamentalDoubletFirstRep.polarizedMomentMap k) contDiff_snd_snd contDiff_snd_snd)
  have ev := contDiff_eval hev
  have A1 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1 • ((p.1.2.eval p.2.snd).fst 0 + scaledPolarizedMomentMap t p.2.snd p.2.snd 0) -
      p.1.1.2.2.2.1 • p.2.fst.fst - p.1.1.2.2.2.2.2.2 • p.2.fst.snd) :=
    ((t0.smul ((contDiff_clm_apply (gaugeComponentProj 0) ev).add (tm 0))).sub (t3.smul contDiff_snd_fst_fst)).sub (t6.smul contDiff_snd_fst_snd)
  have D1 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => (p.1.1.2.1 + p.1.1.2.2.2.1 + p.1.1.2.2.2.2.2.1) • p.2.snd) :=
    ((t1.add t3).add t5).smul contDiff_snd_snd
  have D2 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => (p.1.1.2.2.1 + p.1.1.2.2.2.2.1 + p.1.1.2.2.2.2.2.2) • imaginaryUnitAction 1 p.2.snd) :=
    ((t2.add hproj).add t6).smul (contDiff_clm_apply (imaginaryUnitAction 1) contDiff_snd_snd)
  have D3 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1 • (imaginaryUnitAction 0 (infinitesimalRepresentation p.2.fst.fst p.2.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation p.2.fst.snd p.2.snd))) :=
    t0.smul ((contDiff_clm_apply (imaginaryUnitAction 0) (contDiff_bilinear_apply infinitesimalRepresentation contDiff_snd_fst_fst contDiff_snd_snd)).add (contDiff_clm_apply (imaginaryUnitAction 2) (contDiff_bilinear_apply infinitesimalRepresentation contDiff_snd_fst_snd contDiff_snd_snd)))
  have D4 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1 • (p.1.2.eval p.2.snd).snd) := t0.smul (contDiff_clm_apply matterProj ev)
  have D5 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => (1 / 2 : ℝ) • ((p.1.1.2.1 + p.1.1.2.2.2.1 + p.1.1.2.2.2.2.2.1) • p.2.snd -
        (p.1.1.2.2.1 + p.1.1.2.2.2.2.1 + p.1.1.2.2.2.2.2.2) • imaginaryUnitAction 1 p.2.snd)) := (D1.sub D2).const_smul _
  have A2 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1 • ((p.1.2.eval p.2.snd).fst 2 + scaledPolarizedMomentMap t p.2.snd p.2.snd 2) -
      p.1.1.2.2.2.2.2.1 • p.2.fst.snd + p.1.1.2.2.2.2.1 • p.2.fst.fst) :=
    ((t0.smul ((contDiff_clm_apply (gaugeComponentProj 2) ev).add (tm 2))).sub (t5.smul contDiff_snd_fst_snd)).add (hproj.smul contDiff_snd_fst_fst)
  have A3 : ContDiff ℝ ∞ (fun p : CoefficientSpace × PotentialSpinorSpace => p.1.1.1 • (p.1.2.eval p.2.snd).snd - (1 / 2 : ℝ) •
      ((p.1.1.2.1 + p.1.1.2.2.2.1 + p.1.1.2.2.2.2.2.1) • p.2.snd -
        (p.1.1.2.2.1 + p.1.1.2.2.2.2.1 + p.1.1.2.2.2.2.2.2) • imaginaryUnitAction 1 p.2.snd) +
      p.1.1.1 • (imaginaryUnitAction 0 (infinitesimalRepresentation p.2.fst.fst p.2.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation p.2.fst.snd p.2.snd))) := (D4.sub D5).add D3
  unfold lowerOrderSystemTerm
  exact contDiff_mkPotentialSpinor A1 A2 A3

end

end MonopoleEquations.PotentialSpinorCoordinates
