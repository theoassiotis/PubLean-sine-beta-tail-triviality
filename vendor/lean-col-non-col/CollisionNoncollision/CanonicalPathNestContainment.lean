module

public import CollisionNoncollision.CanonicalRationalPath
public import CollisionNoncollision.RationalSkeletonCompactContainment

/-! Closed-nest containment and continuity along reconstructed canonical paths. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

def PathNestContained (F : ℕ → Set Configuration) (ω : Path) : Prop :=
  ∀ m : ℕ, ∃ j : ℕ, ∀ t : Time, t ≤ m → ω.val t ∈ Sum.inl '' F j

theorem pathNestContained_iff_rational {F : ℕ → Set Configuration}
    (hF : ∀ j, IsClosed (F j)) (ω : Path) : PathNestContained F ω ↔
      ∀ m : ℕ, ∃ j : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω.val (rationalNNReal q) ∈ Sum.inl '' F j := by
  constructor
  · intro h m
    obtain ⟨j, hj⟩ := h m
    refine ⟨j, fun q hq => hj (rationalNNReal q) ?_⟩
    have he : (rationalNNReal q : ℝ) = (q : ℝ) := by rfl
    exact_mod_cast (he ▸ hq)
  · intro h m
    obtain ⟨j, hj⟩ := h (m + 1)
    refine ⟨j, fun t ht => ?_⟩
    have htm : t < ((m + 1 : ℕ) : Time) := lt_of_le_of_lt ht (by exact_mod_cast Nat.lt_succ_self m)
    have hSeq : Tendsto (fun n => rationalNNReal (rationalTimeApproximation t n)) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_rationalTimeApproximation t,
        Eventually.of_forall fun n => (lt_rationalTimeApproximation t n).le⟩
    have hPath := Filter.Tendsto.comp (ω.property.1 t) hSeq
    have hClosed : IsClosed (Sum.inl '' F j : Set State) := isClosedMap_inl _ (hF j)
    apply hClosed.mem_of_tendsto hPath
    filter_upwards [(tendsto_rationalTimeApproximation t).eventually (eventually_lt_nhds htm)] with n hn
    apply hj (rationalTimeApproximation t n)
    have he : (rationalNNReal (rationalTimeApproximation t n) : ℝ) =
        ((rationalTimeApproximation t n : ℚ≥0) : ℝ) := by rfl
    have hh : (rationalNNReal (rationalTimeApproximation t n) : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hn.le
    rwa [he] at hh

theorem measurableSet_pathNestContained {F : ℕ → Set Configuration} (hF : ∀ j, IsClosed (F j)) :
    MeasurableSet {ω : Path | PathNestContained F ω} := by
  have he : {ω : Path | PathNestContained F ω} = ⋂ m : ℕ, ⋃ j : ℕ, ⋂ q : ℚ≥0,
      {ω : Path | (q : ℝ) ≤ m → ω.val (rationalNNReal q) ∈ Sum.inl '' F j} := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, pathNestContained_iff_rational hF ω]
  rw [he]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ≤ m
  · simp only [hq, true_implies]
    exact measurable_pathEval _ ((hF j).measurableSet.inl_image (β := Unit))
  · simp only [hq, false_implies, ofPred_true]
    exact MeasurableSet.univ

theorem canonicalRationalPathKernel_ae_nestContained {G F : ℕ → Set Configuration}
    (hG : ∀ n, IsCompact (G n)) (hF : ∀ n, IsClosed (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration)) (θ : Configuration)
    (hGood : ∀ᵐ ω ∂L θ, CanonicalRationalPathGood G ω)
    (hContain : ∀ᵐ ω ∂L θ, ∀ m : ℕ, ∃ j : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F j) :
    ∀ᵐ ω ∂canonicalRationalPathKernel hG L θ, PathNestContained F ω := by
  rw [canonicalRationalPathKernel, Kernel.map_apply _ (measurable_canonicalRationalPath hG)]
  apply (ae_map_iff (measurable_canonicalRationalPath hG).aemeasurable (measurableSet_pathNestContained hF)).mpr
  filter_upwards [hGood, hContain] with ω hω hc
  apply (pathNestContained_iff_rational hF _).mpr
  intro m
  obtain ⟨j, hj⟩ := hc m
  refine ⟨j, fun q hq => ?_⟩
  rw [canonicalRationalPath_eval hG hω q]
  exact ⟨ω q, hj q hq, rfl⟩

theorem PathNestContained.forall_ne_cemetery {F : ℕ → Set Configuration} {ω : Path}
    (hω : PathNestContained F ω) : ∀ t : Time, ω.val t ≠ cemetery := by
  intro t
  obtain ⟨m, hm⟩ := exists_nat_ge t
  obtain ⟨j, hj⟩ := hω m
  obtain ⟨η, _, he⟩ := hj t hm
  rw [← he]
  exact Sum.inl_ne_inr

theorem PathNestContained.continuous_onState_comp {F : ℕ → Set Configuration} {ω : Path}
    (hω : PathNestContained F ω) {f : Configuration → ℝ} (hf : ∀ j, ContinuousOn f (F j)) :
    Continuous (fun t : Time => onState f (ω.val t)) := by
  let empty := SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0
  let val : State → Configuration := Sum.elim id (fun _ => empty)
  have hVal : Continuous val := continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩
  have hPath : Continuous ω.val := by
    have hh := ω.property.2.1
    have he : {t : Time | ω.val t ≠ cemetery} = univ := by ext t; simp [hω.forall_ne_cemetery t]
    rw [he] at hh
    exact continuousOn_univ.mp hh
  have hComp : Continuous (fun t : Time => val (ω.val t)) := hVal.comp hPath
  have hEq : (fun t : Time => onState f (ω.val t)) = fun t : Time => f (val (ω.val t)) := by
    funext t
    cases he : ω.val t with
    | inl η => rfl
    | inr u => cases u; exact (hω.forall_ne_cemetery t he).elim
  rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨j, hj⟩ := hω m
  have hMaps : MapsTo (fun s : Time => val (ω.val s)) (Iic (m : Time)) (F j) := by
    intro s hs
    obtain ⟨η, hη, he⟩ := hj s hs
    simpa [← he, val] using hη
  exact ((hf j).comp hComp.continuousOn hMaps).continuousAt (Iic_mem_nhds hm)

theorem canonicalRationalPathKernel_ae_continuous_onState_comp {G F : ℕ → Set Configuration}
    (hG : ∀ n, IsCompact (G n)) (hF : ∀ n, IsClosed (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration)) (θ : Configuration)
    (hGood : ∀ᵐ ω ∂L θ, CanonicalRationalPathGood G ω)
    (hContain : ∀ᵐ ω ∂L θ, ∀ m : ℕ, ∃ j : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F j)
    {f : Configuration → ℝ} (hf : ∀ j, ContinuousOn f (F j)) :
    ∀ᵐ ω ∂canonicalRationalPathKernel hG L θ,
      Continuous (fun t : Time => onState f (ω.val t)) :=
  (canonicalRationalPathKernel_ae_nestContained hG hF L θ hGood hContain).mono
    (fun _ hω => hω.continuous_onState_comp hf)

theorem canonicalRationalPathKernel_quasiEverywhere_ae_nestContained
    {μ : Law} (hcl : Closable μ) {G F : ℕ → Set Configuration}
    (hG : ∀ n, IsCompact (G n)) (hF : ∀ n, IsClosed (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration))
    (hGood : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ, CanonicalRationalPathGood G ω))
    (hContain : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ,
      ∀ m : ℕ, ∃ j : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F j)) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂canonicalRationalPathKernel hG L θ, PathNestContained F ω) :=
  (QuasiEverywhere.and hcl hGood hContain).mono fun θ hθ =>
    canonicalRationalPathKernel_ae_nestContained hG hF L θ hθ.1 hθ.2

theorem canonicalRationalPathKernel_quasiEverywhere_ae_continuous_onState_comp
    {μ : Law} (hcl : Closable μ) {G F : ℕ → Set Configuration}
    (hG : ∀ n, IsCompact (G n)) (hF : ∀ n, IsClosed (F n))
    (L : Kernel Configuration (ℚ≥0 → Configuration))
    (hGood : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ, CanonicalRationalPathGood G ω))
    (hContain : QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ,
      ∀ m : ℕ, ∃ j : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F j))
    {f : Configuration → ℝ} (hf : ∀ j, ContinuousOn f (F j)) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂canonicalRationalPathKernel hG L θ,
      Continuous (fun t : Time => onState f (ω.val t))) :=
  (canonicalRationalPathKernel_quasiEverywhere_ae_nestContained hcl hG hF L hGood hContain).mono
    (fun _ hθ => hθ.mono fun _ hω => hω.continuous_onState_comp hf)

end
end CollisionNoncollision
end
