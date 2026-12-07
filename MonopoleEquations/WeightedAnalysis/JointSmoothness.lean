import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace FieldEquationSmoothness

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

def JointlySmooth (β : ℝ → ℂ → A) : Prop := ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (univ ×ˢ originComplement)

theorem isOpen_univ_prod_puncturedPlane : IsOpen (univ ×ˢ originComplement : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_puncturedPlane
theorem mk_mem_univ_prod_puncturedPlane {t : ℝ} {w : ℂ} (hw : w ∈ originComplement) : ((t, w) : ℝ × ℂ) ∈ (univ ×ˢ originComplement : Set (ℝ × ℂ)) :=
  ⟨mem_univ _, hw⟩

theorem JointlySmooth.congr_on_domain {β β' : ℝ → ℂ → A} (hβ : JointlySmooth β) (h : ∀ t, ∀ z ∈ originComplement, β' t z = β t z) : JointlySmooth β' :=
  ContDiffOn.congr hβ fun q hq => h q.1 q.2 hq.2
theorem JointlySmooth.add {β β' : ℝ → ℂ → A} (h : JointlySmooth β) (h' : JointlySmooth β') : JointlySmooth (fun t z => β t z + β' t z) :=
  ContDiffOn.add h h'
theorem JointlySmooth.sub {β β' : ℝ → ℂ → A} (h : JointlySmooth β) (h' : JointlySmooth β') : JointlySmooth (fun t z => β t z - β' t z) :=
  ContDiffOn.sub h h'
theorem JointlySmooth.neg {β : ℝ → ℂ → A} (h : JointlySmooth β) : JointlySmooth (fun t z => -β t z) := ContDiffOn.neg h
theorem JointlySmooth.smul {a : ℝ → ℂ → ℝ} {β : ℝ → ℂ → A} (ha : JointlySmooth a) (h : JointlySmooth β) : JointlySmooth (fun t z => a t z • β t z) :=
  ContDiffOn.smul ha h
theorem JointlySmooth.mul {a b : ℝ → ℂ → ℝ} (ha : JointlySmooth a) (hb : JointlySmooth b) : JointlySmooth (fun t z => a t z * b t z) :=
  ContDiffOn.mul ha hb
theorem JointlySmooth.continuousLinearMap_apply (L : A →L[ℝ] A') {β : ℝ → ℂ → A} (h : JointlySmooth β) : JointlySmooth (fun t z => L (β t z)) :=
  L.contDiff.comp_contDiffOn h
theorem JointlySmooth.bilinear_apply (L : A →L[ℝ] A' →L[ℝ] A'') {β : ℝ → ℂ → A} {β' : ℝ → ℂ → A'} (h : JointlySmooth β) (h' : JointlySmooth β') :
    JointlySmooth (fun t z => L (β t z) (β' t z)) := (L.contDiff.comp_contDiffOn h).clm_apply h'
theorem JointlySmooth.const (c : A) : JointlySmooth (fun _ _ => c) := contDiffOn_const
theorem JointlySmooth.of_contDiffOn_puncturedPlane {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) : JointlySmooth (fun _ z => f z) :=
  hf.comp contDiff_snd.contDiffOn fun _ hq => hq.2
theorem JointlySmooth.of_contDiff_time {g : ℝ → A} (hg : ContDiff ℝ ∞ g) : JointlySmooth (fun t _ => g t) := (hg.comp contDiff_fst).contDiffOn
theorem JointlySmooth.exp {a : ℝ → ℂ → ℝ} (ha : JointlySmooth a) : JointlySmooth (fun t z => Real.exp (a t z)) :=
  Real.contDiff_exp.comp_contDiffOn ha
theorem JointlySmooth.log {a : ℝ → ℂ → ℝ} (ha : JointlySmooth a) (hp : ∀ t, ∀ z ∈ originComplement, 0 < a t z) : JointlySmooth (fun t z => Real.log (a t z)) :=
  ContDiffOn.log ha fun q hq => (hp q.1 q.2 hq.2).ne'

theorem JointlySmooth.hasFDerivAt {β : ℝ → ℂ → A} (hβ : JointlySmooth β) {t : ℝ} {w : ℂ} (hw : w ∈ originComplement) :
    HasFDerivAt (fun q : ℝ × ℂ => β q.1 q.2) (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) (t, w)) (t, w) :=
  ((hβ.contDiffAt (isOpen_univ_prod_puncturedPlane.mem_nhds (mk_mem_univ_prod_puncturedPlane hw))).differentiableAt (by simp)).hasFDerivAt
theorem JointlySmooth.fderiv_eq_comp_inr {β : ℝ → ℂ → A} (hβ : JointlySmooth β) (t : ℝ) {w : ℂ} (hw : w ∈ originComplement) :
    fderiv ℝ (β t) w =
      (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
  ((hβ.hasFDerivAt hw).comp w (hasFDerivAt_prodMk_right t w)).fderiv
theorem JointlySmooth.spatialFderiv {β : ℝ → ℂ → A} (hβ : JointlySmooth β) : JointlySmooth (fun t z => fderiv ℝ (β t) z) := by
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (fderiv ℝ (fun q : ℝ × ℂ => β q.1 q.2) q).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)) (univ ×ˢ originComplement) :=
    (hβ.fderiv_of_isOpen isOpen_univ_prod_puncturedPlane (by simp)).clm_comp contDiffOn_const
  exact h.congr fun q hq => hβ.fderiv_eq_comp_inr q.1 hq.2
theorem JointlySmooth.spatialFderiv_apply {β : ℝ → ℂ → A} (hβ : JointlySmooth β) (v : ℂ) : JointlySmooth (fun t z => fderiv ℝ (β t) z v) :=
  ContDiffOn.clm_apply hβ.spatialFderiv contDiffOn_const

theorem ne_zero_of_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : z ≠ 0 := hz
theorem contDiffOn_div_norm_sq {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (fun z : ℂ => f z / ‖z‖ ^ 2) originComplement :=
  hf.contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero_of_mem_puncturedPlane hx))
theorem contDiff_torusVector : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => torusVector y) := by
  unfold torusVector; fun_prop
theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

end FieldEquationSmoothness
end MonopoleEquations
