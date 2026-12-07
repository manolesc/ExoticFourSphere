import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformCovariantJetBounds

section
variable {ι : Type} {l : Filter ι} {V : ι → Set RealFourSpace} {W W' W'' : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [Fact UniformContDiffBoundClosure]

theorem uniformContDiffBound_congr {k : ℕ} {f g : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f)
    (he : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).1 k f g h he

theorem uniformContDiffBound_mono {k k' : ℕ} {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) (hk : k' ≤ k)
    (ho : ∀ᶠ n in l, IsOpen (V n)) : UniformContDiffBound l V k' f :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.1 k k' V f h hk
    (ho.mono fun _ hn => ⟨hn, subset_rfl⟩)

theorem uniformContDiffBound_add {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x + g n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.1 k f g hf hg

theorem uniformContDiffBound_clm_apply {k : ℕ} (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} (h : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => L (f n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W' l V).2.2.2.1 k L f h

theorem uniformContDiffBound_bilinear_apply {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : ι → RealFourSpace → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => B (f n x) (g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' l V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {k : ℕ} {f : ι → RealFourSpace → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_sum {k : ℕ} {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
    (ho : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) :
    UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.2.2.2.2.2.1 k κ S f ho h

theorem uniformContDiffBound_sub {k : ℕ} {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x - g n x := by
  have h := uniformContDiffBound_add hf (uniformContDiffBound_clm_apply (-ContinuousLinearMap.id ℝ W) hg)
  simpa [sub_eq_add_neg] using h
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (he : e.IsSmoothOn U) (i : Fin 4)
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem contDiffOn_covariantDerivAlong (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) {v : RealFourSpace → W}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i v) U :=
  (contDiffOn_directionalDeriv he i hv).add ((contDiffOn_pi.1 hΓ i).clm_apply hv)

theorem iteratedCovariantDerivAlong_covariantDerivAlong (i : Fin 4) (u : RealFourSpace → W) :
    ∀ I : List (Fin 4), iteratedCovariantDerivAlong e Γ I (covariantDerivAlong e Γ i u) = iteratedCovariantDerivAlong e Γ (I ++ [i]) u
  | [] => rfl
  | j :: I => by
    show covariantDerivAlong e Γ j (iteratedCovariantDerivAlong e Γ I (covariantDerivAlong e Γ i u)) = covariantDerivAlong e Γ j (iteratedCovariantDerivAlong e Γ (I ++ [i]) u)
    rw [iteratedCovariantDerivAlong_covariantDerivAlong i u I]

theorem differentiableAt_of_isSmoothOn (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) : DifferentiableAt ℝ e x :=
  (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem fderiv_basisVector_apply {x : RealFourSpace} (hd : DifferentiableAt ℝ e x) (i : Fin 4) (v : RealFourSpace) :
    fderiv ℝ (e.basisVector i) x v = fderiv ℝ e x v (EuclideanSpace.single i 1) := by
  have : e.basisVector i = fun y => e y (EuclideanSpace.single i 1) := rfl
  rw [this, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem structureCoeff_eq_coframe_fderiv (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (i j m : Fin 4) :
    e.structureCoeff i j m x = e.coframe x (fderiv ℝ e x (e x (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) -
      fderiv ℝ e x (e x (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)) m := by
  simp only [Frame.structureCoeff, VectorField.lieBracket, fderiv_basisVector_apply (differentiableAt_of_isSmoothOn he hx)]
  rfl

def coordSmulRight (i : Fin 4) : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  ContinuousLinearMap.smulRightL ℝ RealFourSpace W ∘L
    ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ (EuclideanSpace.proj i)

theorem fderiv_eq_sum_coordSmulRight (he : e.IsSmoothOn U) {u : RealFourSpace → W} {x : RealFourSpace} (hx : x ∈ U) :
    fderiv ℝ u x = ∑ i, coordSmulRight i (e.coframe x) (covariantDerivAlong e Γ i u x - Γ x i (u x)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : e x (e.coframe x v) = v := (he.isInvertible x hx).self_apply_inverse v
  have h2 : e.coframe x v = ∑ i, (e.coframe x v) i • EuclideanSpace.single i (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (e.coframe x v)).symm
  calc fderiv ℝ u x v = fderiv ℝ u x (e x (∑ i, (e.coframe x v) i • EuclideanSpace.single i (1 : ℝ))) := by
        rw [← h2, h1]
    _ = _ := by simp [map_sum, map_smul, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, coordSmulRight]
end

section
variable {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {e : ι → Frame} [Fact UniformContDiffBoundClosure]

theorem eventually_isSmoothOn (hF : UniformlyBoundedFrames l U e) : ∀ᶠ n in l, (e n).IsSmoothOn (U n) := by
  obtain ⟨K, hK⟩ := hF 0
  exact hK.mono fun n h => h.1

theorem eventually_isOpen_of_uniformlyBoundedFrames (hF : UniformlyBoundedFrames l U e) : ∀ᶠ n in l, IsOpen (U n) :=
  (eventually_isSmoothOn hF).mono fun _ h => h.isOpen

theorem uniformContDiffBound_frame (hF : UniformlyBoundedFrames l U e) (k : ℕ) : UniformContDiffBound l U k e := by
  obtain ⟨K, hK⟩ := hF k
  exact ⟨K, hK.mono fun n h => ⟨h.1.isOpen, h.1.contDiffOn, fun j hj y hy => (h.2 y hy).2 j hj⟩⟩

def boundedInvertibleSet (K : ℝ) : Set (RealFourSpace →L[ℝ] RealFourSpace) :=
  Prod.fst '' {p : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace) | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ K ∧
    p.1 ∘L p.2 = ContinuousLinearMap.id ℝ RealFourSpace ∧ p.2 ∘L p.1 = ContinuousLinearMap.id ℝ RealFourSpace}

theorem isCompact_boundedInvertibleSet (K : ℝ) : IsCompact (boundedInvertibleSet K) := by
  apply IsCompact.image _ continuous_fst
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).inter
      ((isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.clm_comp continuous_fst) continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace))) (r := K)).subset ?_
    intro p hp
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hp.1 hp.2.1

theorem boundedInvertibleSet_subset_range_coe (K : ℝ) : boundedInvertibleSet K ⊆ range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := by
  rintro _ ⟨p, ⟨-, -, h1, h2⟩, rfl⟩
  refine ⟨ContinuousLinearEquiv.equivOfInverse p.1 p.2 (fun v => ?_) (fun v => ?_), rfl⟩
  · exact DFunLike.congr_fun h2 v
  · exact DFunLike.congr_fun h1 v

theorem contDiffOn_inverse_range_coe : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (RealFourSpace →L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)
    (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) := by
  rintro _ ⟨M, rfl⟩
  exact (contDiffAt_map_inverse M).contDiffWithinAt

theorem uniformContDiffBound_coframe [Fact UniformContDiffBoundComp] (hF : UniformlyBoundedFrames l U e) (k : ℕ) : UniformContDiffBound l U k fun n => (e n).coframe := by
  obtain ⟨K, hK⟩ := hF 0
  exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) l U k e).2.1
    (range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace)) (boundedInvertibleSet K) ContinuousLinearMap.inverse
    ContinuousLinearEquiv.isOpen (isCompact_boundedInvertibleSet K) (boundedInvertibleSet_subset_range_coe K) contDiffOn_inverse_range_coe (uniformContDiffBound_frame hF k)
    (hK.mono fun n h x hx => ⟨(e n x, (e n).coframe x),
      ⟨by simpa [norm_iteratedFDeriv_zero] using (h.2 x hx).2 0 (le_refl _), (h.2 x hx).1,
        (h.1.isInvertible x hx).self_comp_inverse, (h.1.isInvertible x hx).inverse_comp_self⟩, rfl⟩)

theorem uniformContDiffBound_structureCoeff [Fact UniformContDiffBoundComp] (hF : UniformlyBoundedFrames l U e) (k : ℕ) (i j m : Fin 4) :
    UniformContDiffBound l U k fun n => (e n).structureCoeff i j m := by
  have hd : UniformContDiffBound l U k fun n => fderiv ℝ (e n) := (uniformContDiffBound_succ_iff.1 (uniformContDiffBound_frame hF (k + 1))).2
  have hG : ∀ a b : Fin 4, UniformContDiffBound l U k fun n x =>
      ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single b (1 : ℝ))
        ((ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] RealFourSpace)) (fderiv ℝ (e n) x)
          (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single a (1 : ℝ)) (e n x))) :=
    fun a b => uniformContDiffBound_clm_apply _ (uniformContDiffBound_bilinear_apply _ hd (uniformContDiffBound_clm_apply _ (uniformContDiffBound_frame hF k)))
  have h := uniformContDiffBound_clm_apply (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ)
    (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) (uniformContDiffBound_coframe hF k) (uniformContDiffBound_sub (hG i j) (hG j i)))
  exact uniformContDiffBound_congr h ((eventually_isSmoothOn hF).mono fun n hn x hx => by simp [structureCoeff_eq_coframe_fderiv hn hx])
end

section
variable {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {l : Filter ι}
  {U : ι → Set RealFourSpace} {e : ι → Frame} [Fact UniformContDiffBoundClosure]

def UniformIteratedCovariantBound (l : Filter ι) (U : ι → Set RealFourSpace) (e : ι → Frame) (Γ : ι → Connection W) (s : ι → RealFourSpace → W)
    (k : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in l, ContDiffOn ℝ ∞ (s n) (U n) ∧ ∀ I : List (Fin 4), I.length ≤ k →
    ∀ x ∈ U n, ‖iteratedCovariantDerivAlong (e n) (Γ n) I (s n) x‖ ≤ C

theorem uniformContDiffBound_zero_of_uniformIteratedCovariantBound (hF : UniformlyBoundedFrames l U e) {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {k : ℕ}
    (h : UniformIteratedCovariantBound l U e Γ s k) : UniformContDiffBound l U 0 s := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, (hC.and (eventually_isOpen_of_uniformlyBoundedFrames hF)).mono fun n ⟨h, ho⟩ => ⟨ho, h.1, fun j hj y hy => by
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero]; exact h.2 [] (by simp) y hy⟩⟩

theorem uniformIteratedCovariantBound_covariantDerivAlong (hF : UniformlyBoundedFrames l U e) {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {k m : ℕ}
    (hΓ : UniformContDiffBound l U m Γ) (h : UniformIteratedCovariantBound l U e Γ s (k + 1)) (i : Fin 4) :
    UniformIteratedCovariantBound l U e Γ (fun n => covariantDerivAlong (e n) (Γ n) i (s n)) k := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨CΓ, hCΓ⟩ := hΓ
  refine ⟨C, ((hC.and hCΓ).and (eventually_isSmoothOn hF)).mono fun n ⟨⟨h, hg⟩, he⟩ =>
    ⟨contDiffOn_covariantDerivAlong he hg.2.1 i h.1, fun I hI x hx => ?_⟩⟩
  rw [iteratedCovariantDerivAlong_covariantDerivAlong]
  exact h.2 _ (by simp; omega) x hx

theorem uniformIteratedCovariantBound_of_succ {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {k : ℕ} (h : UniformIteratedCovariantBound l U e Γ s (k + 1)) :
    UniformIteratedCovariantBound l U e Γ s k := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n h => ⟨h.1, fun I hI => h.2 I (by omega)⟩⟩

theorem uniformContDiffBound_succ_of_covariantDerivAlong [Fact UniformContDiffBoundComp] (hF : UniformlyBoundedFrames l U e) {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {m : ℕ}
    (hΓ : UniformContDiffBound l U m Γ) (hs : UniformContDiffBound l U m s) (hc : ∀ i, UniformContDiffBound l U m fun n => covariantDerivAlong (e n) (Γ n) i (s n)) :
    UniformContDiffBound l U (m + 1) s := by
  refine uniformContDiffBound_succ_iff.2 ⟨uniformContDiffBound_mono hs (Nat.zero_le _) (eventually_isOpen_of_uniformlyBoundedFrames hF), ?_⟩
  have hg : ∀ i : Fin 4, UniformContDiffBound l U m fun n x => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => W →L[ℝ] W) i (Γ n x) (s n x) := fun i =>
    uniformContDiffBound_bilinear_apply (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => W →L[ℝ] W) i) hΓ hs
  have hd : ∀ i : Fin 4, UniformContDiffBound l U m fun n x => covariantDerivAlong (e n) (Γ n) i (s n) x -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => W →L[ℝ] W) i (Γ n x) (s n x) :=
    fun i => uniformContDiffBound_sub (hc i) (hg i)
  have ht := fun i : Fin 4 => uniformContDiffBound_bilinear_apply (coordSmulRight (W := W) i) (uniformContDiffBound_coframe hF m) (hd i)
  have h := uniformContDiffBound_sum Finset.univ (eventually_isOpen_of_uniformlyBoundedFrames hF) fun i _ => ht i
  exact uniformContDiffBound_congr h ((eventually_isSmoothOn hF).mono fun n hn x hx => fderiv_eq_sum_coordSmulRight (Γ := Γ n) hn hx)

theorem uniformContDiffBound_succ_of_uniformIteratedCovariantBound [Fact UniformContDiffBoundComp] (hF : UniformlyBoundedFrames l U e) : ∀ (k : ℕ) (Γ : ι → Connection W) (s : ι → RealFourSpace → W),
    UniformContDiffBound l U k Γ → UniformIteratedCovariantBound l U e Γ s (k + 1) → UniformContDiffBound l U (k + 1) s
  | 0, Γ, s, hΓ, h => uniformContDiffBound_succ_of_covariantDerivAlong hF hΓ (uniformContDiffBound_zero_of_uniformIteratedCovariantBound hF h) fun i => uniformContDiffBound_zero_of_uniformIteratedCovariantBound hF (uniformIteratedCovariantBound_covariantDerivAlong hF hΓ h i)
  | k + 1, Γ, s, hΓ, h => by
    have hΓk : UniformContDiffBound l U k Γ := uniformContDiffBound_mono hΓ (by omega) (eventually_isOpen_of_uniformlyBoundedFrames hF)
    exact uniformContDiffBound_succ_of_covariantDerivAlong hF hΓ (uniformContDiffBound_succ_of_uniformIteratedCovariantBound hF k Γ s hΓk (uniformIteratedCovariantBound_of_succ h))
      fun i => uniformContDiffBound_succ_of_uniformIteratedCovariantBound hF k Γ _ hΓk (uniformIteratedCovariantBound_covariantDerivAlong hF hΓ h i)

theorem uniformContDiffBound_covariantDerivAlong (hF : UniformlyBoundedFrames l U e) {k : ℕ} {Γ : ι → Connection W} {u : ι → RealFourSpace → W}
    (hΓ : UniformContDiffBound l U k Γ) (hu : UniformContDiffBound l U (k + 1) u) (i : Fin 4) :
    UniformContDiffBound l U k fun n => covariantDerivAlong (e n) (Γ n) i (u n) := by
  have h := uniformContDiffBound_add (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] W)) (uniformContDiffBound_succ_iff.1 hu).2
      (uniformContDiffBound_clm_apply (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))) (uniformContDiffBound_frame hF k)))
    (uniformContDiffBound_bilinear_apply (ContinuousLinearMap.proj i) hΓ (uniformContDiffBound_mono hu (by omega) (eventually_isOpen_of_uniformlyBoundedFrames hF)))
  exact uniformContDiffBound_congr h (Eventually.of_forall fun n x _ => by simp [covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector])

theorem uniformContDiffBound_iteratedCovariantDerivAlong (hF : UniformlyBoundedFrames l U e) : ∀ (k : ℕ) (I : List (Fin 4)) (Γ : ι → Connection W)
    (s : ι → RealFourSpace → W), UniformContDiffBound l U (k + I.length) Γ → UniformContDiffBound l U (k + I.length) s →
    UniformContDiffBound l U k fun n => iteratedCovariantDerivAlong (e n) (Γ n) I (s n)
  | k, [], Γ, s, _, hs => by simpa [iteratedCovariantDerivAlong] using hs
  | k, i :: I, Γ, s, hΓ, hs => by
    have e1 : k + (i :: I).length = (k + 1) + I.length := by simp; omega
    rw [e1] at hΓ hs
    exact uniformContDiffBound_covariantDerivAlong hF (uniformContDiffBound_mono hΓ (by omega) (eventually_isOpen_of_uniformlyBoundedFrames hF)) (uniformContDiffBound_iteratedCovariantDerivAlong hF (k + 1) I Γ s hΓ hs) i
end
end UniformCovariantJetBounds

open UniformCovariantJetBounds in
theorem covariantCoordinateBounds [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : CovariantCoordinateBounds := by
  intro ι W _ _ l U e hF
  exact ⟨fun k => ⟨uniformContDiffBound_frame hF k, uniformContDiffBound_coframe hF k, fun i j m => uniformContDiffBound_structureCoeff hF k i j m⟩,
    fun k Γ s hΓ hb => uniformContDiffBound_succ_of_uniformIteratedCovariantBound hF k Γ s hΓ hb, fun k I Γ s hΓ hs => uniformContDiffBound_iteratedCovariantDerivAlong hF k I Γ s hΓ hs⟩

instance instFactCovariantCoordinateBounds [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact CovariantCoordinateBounds :=
  ⟨covariantCoordinateBounds⟩

end MonopoleEquations
