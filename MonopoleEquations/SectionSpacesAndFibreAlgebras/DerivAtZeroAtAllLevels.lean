import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations.WordValueDeriv
open InnerProductScale
variable {SX S S' S'' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S''] [Module ℝ S'']

def HasDerivAtZeroAtAllLevels (σ : InnerProductScale S) (c : ℝ → S) (c' : S) : Prop :=
  ∀ k, HasDerivAt (fun s => σ.toCompletedLevel k (c s)) (σ.toCompletedLevel k c') 0

theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem HasDerivAtZeroAtAllLevels.unique (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {c : ℝ → S} {a b : S} (ha : HasDerivAtZeroAtAllLevels σ c a) (hb : HasDerivAtZeroAtAllLevels σ c b) :
    a = b := (hE S σ S σ 0 0).2.2.2.1 ((ha 0).unique (hb 0))

theorem HasDerivAtZeroAtAllLevels.const (σ : InnerProductScale S) (u : S) : HasDerivAtZeroAtAllLevels σ (fun _ => u) 0 := fun k => by
  simpa using hasDerivAt_const (0 : ℝ) (σ.toCompletedLevel k u)

theorem HasDerivAtZeroAtAllLevels.const_add_smul (σ : InnerProductScale S) (u v : S) : HasDerivAtZeroAtAllLevels σ (fun s => u + s • v) v := fun k => by
  have := ((hasDerivAt_id (0 : ℝ)).smul_const (σ.toCompletedLevel k v)).const_add (σ.toCompletedLevel k u)
  simpa using this

theorem HasDerivAtZeroAtAllLevels.add {σ : InnerProductScale S} {c d : ℝ → S} {a b : S} (ha : HasDerivAtZeroAtAllLevels σ c a) (hb : HasDerivAtZeroAtAllLevels σ d b) :
    HasDerivAtZeroAtAllLevels σ (fun s => c s + d s) (a + b) := fun k => by
  simp only [map_add]
  exact (ha k).add (hb k)

theorem HasDerivAtZeroAtAllLevels.const_smul {σ : InnerProductScale S} {c : ℝ → S} {a : S} (m : ℝ) (ha : HasDerivAtZeroAtAllLevels σ c a) :
    HasDerivAtZeroAtAllLevels σ (fun s => m • c s) (m • a) := fun k => by
  simp only [map_smul]
  exact (ha k).const_smul m

theorem HasDerivAtZeroAtAllLevels.linearMap_apply (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    (hP : ∀ k, ∃ j, σ.IsBoundedLinear σ' j k P) {c : ℝ → S} {a : S} (ha : HasDerivAtZeroAtAllLevels σ c a) :
    HasDerivAtZeroAtAllLevels σ' (fun s => P (c s)) (P a) := fun k => by
  obtain ⟨j, hj⟩ := hP k
  have h := (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P hj
  have := (σ.continuousExtension σ' j k P).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ha j)
  simpa only [Function.comp_def, h] using this

theorem HasDerivAtZeroAtAllLevels.bilinear_apply (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hQ : σ.IsTameBilinear σ' σ'' Q) {c : ℝ → S} {a : S} {d : ℝ → S'} {b : S'}
    (ha : HasDerivAtZeroAtAllLevels σ c a) (hb : HasDerivAtZeroAtAllLevels σ' d b) :
    HasDerivAtZeroAtAllLevels σ'' (fun s => Q (c s) (d s)) (Q a (d 0) + Q (c 0) b) := fun k => by
  have hj := (hQ (k + 7) k (by omega) (by omega)).1
  have h := ((hE S σ S' σ' (k + 7) k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hj
  have h1 := (σ.bilinearExtension σ' σ'' (k + 7) k k Q).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ha (k + 7))
  have := h1.clm_apply (hb k)
  simpa only [Function.comp_def, h, map_add] using this

theorem exists_hasDerivAtZeroAtAllLevels_of_extendsSmoothly (hE : ContinuousExtensionProperties) (hI : InclusionProperties) {σX : InnerProductScale SX} {σ : InnerProductScale S} (hi : σ.HasInjectiveInclusion) (hc : σ.IsCompleteAllLevels)
    {F : ℝ → SX → S} (hF : σX.ExtendsSmoothly σ F) (t : ℝ) (u v : SX) :
    ∃ F', HasDerivAtZeroAtAllLevels σ (fun s => F t (u + s • v)) F' := by
  have h1 : ∀ k, ∃ D, HasDerivAt (fun s : ℝ => σ.toCompletedLevel k (F t (u + s • v))) D 0 := fun k => by
    obtain ⟨f, hf, hf'⟩ := hF (k + 8) (by omega)
    have l := HasDerivAtZeroAtAllLevels.const_add_smul σX u v (k + 8)
    have hd : DifferentiableAt ℝ (fun s : ℝ => f t (σX.toCompletedLevel (k + 8) (u + s • v))) 0 :=
      ((hf.differentiable (by simp)) _).comp (0 : ℝ)
        ((differentiableAt_const t).prodMk l.differentiableAt)
    have := (σ.inclusion (k + 8) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt
    refine ⟨_, by simpa only [Function.comp_def, hf', inclusion_toCompletedLevel hE σ (Nat.le_add_right k 8)] using this⟩
  choose D hD using h1
  have h2 : ∀ k, σ.inclusion k 0 (D k) = D 0 := fun k => by
    have := (σ.inclusion k 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD k)
    simp only [Function.comp_def, inclusion_toCompletedLevel hE σ (Nat.zero_le k)] at this
    exact this.unique (hD 0)
  obtain ⟨F', hF'⟩ := (hI S σ).2.2.1 hi hc 0 (D 0) fun m _ => ⟨D m, h2 m⟩
  refine ⟨F', fun k => ?_⟩
  have : σ.toCompletedLevel k F' = D k := (hI S σ).1 hi k 0 (Nat.zero_le k) (by
    rw [inclusion_toCompletedLevel hE σ (Nat.zero_le k), hF', h2])
  rw [this]; exact hD k

theorem HasDerivAtZeroAtAllLevels.eval_apply (hE : ContinuousExtensionProperties) {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {D : AffineFirstOrderOperator SX S S'}
    (hD : D.IsAdmissible σX σ σ') (t : ℝ) (u v : SX) {c : ℝ → S} {a : S} (ha : HasDerivAtZeroAtAllLevels σ c a) :
    HasDerivAtZeroAtAllLevels σ' (fun s => D.eval t (u + s • v) (c s)) (D.eval t u a + D.coupling v (c 0)) := by
  have h1 := HasDerivAtZeroAtAllLevels.linearMap_apply hE (fun k => ⟨k + 1, (hD.1 k).1 t⟩) ha
  have h2 := HasDerivAtZeroAtAllLevels.bilinear_apply hE hD.2 (HasDerivAtZeroAtAllLevels.const_add_smul σX u v) ha
  have h3 := h1.add h2
  simp only [zero_smul, add_zero] at h3
  have e : D.eval t u a + D.coupling v (c 0) = D.baseOperator t a + (D.coupling v (c 0) + D.coupling u a) := by
    simp only [AffineFirstOrderOperator.eval, LinearMap.add_apply]; abel
  rw [e]
  exact h3

theorem smul_add_eval_eval_eq_sub_of_deriv (hE : ContinuousExtensionProperties) {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {Dp : AffineFirstOrderOperator SX S S'}
    {Dm : AffineFirstOrderOperator SX S' S} (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) (m t : ℝ) (u v : SX)
    {c f : ℝ → S} {a b : S} (ha : HasDerivAtZeroAtAllLevels σ c a) (hb : HasDerivAtZeroAtAllLevels σ f b)
    (h : ∀ s, m • c s + Dm.eval t (u + s • v) (Dp.eval t (u + s • v) (c s)) = f s) :
    m • a + Dm.eval t u (Dp.eval t u a) =
      b - (Dm.eval t u (Dp.coupling v (c 0)) + Dm.coupling v (Dp.eval t u (c 0))) := by
  have h1 := (ha.const_smul m).add (HasDerivAtZeroAtAllLevels.eval_apply hE hm t u v (HasDerivAtZeroAtAllLevels.eval_apply hE hp t u v ha))
  simp only [h] at h1
  have h2 := HasDerivAtZeroAtAllLevels.unique hE h1 hb
  simp only [zero_smul, add_zero, map_add] at h2
  rw [← h2]; abel

end MonopoleEquations.WordValueDeriv
