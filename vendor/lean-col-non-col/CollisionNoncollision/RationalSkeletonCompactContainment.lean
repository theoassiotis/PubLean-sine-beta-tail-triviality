module

public import CollisionNoncollision.RationalSkeletonSupermartingaleForm

/-! Compact containment of the actual rational form skeleton. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem quasiEverywhere_rationalSkeleton_containment_of_potentials
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hN : MeasurableSet N)
    (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    (F : ℕ → Set Configuration) (hClosed : ∀ n, IsClosed (F n))
    (e : ℕ → Configuration → ℝ) (hem : ∀ n, Measurable (e n))
    (he01 : ∀ n θ, e n θ ∈ Icc (0 : ℝ) 1)
    (heone : ∀ n, QuasiEverywhere μ (fun θ => θ ∉ F n → e n θ = 1))
    (hpoint : QuasiEverywhere μ (fun θ => Tendsto (fun n => e n θ) atTop (𝓝 0)))
    (hEx : ∀ n (q : ℚ≥0), QuasiEverywhere μ (fun θ => Real.exp (-(q : ℝ)) *
      (∫ η, e n η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e n θ)) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
      ∀ m : ℕ, ∃ n : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F n) := by
  let B (n : ℕ) := {η : Configuration | η ∉ F n ∧ e n η ≠ 1}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (hClosed n).measurableSet.compl.inter (measurableSet_eq_fun (hem n) measurable_const).compl
  have hBcap (n : ℕ) : capacity μ (B n) = 0 := by
    have he : {η | ¬ (η ∉ F n → e n η = 1)} = B n := by ext η; simp [B, not_imp]
    have hh := heone n
    change capacity μ {η | ¬ (η ∉ F n → e n η = 1)} = 0 at hh
    rwa [he] at hh
  let M := ⋃ n, B n
  have hAvoid := quasiEverywhere_rationalSkeleton_ae_avoid_capacity_null hcl hNcap K hCK h0 hGood
    (MeasurableSet.iUnion hB) (capacity_iUnion_eq_zero hcl B hBcap)
  have hSM (n : ℕ) := quasiEverywhere_discounted_rationalSkeleton_supermartingale hcl hN hNcap
    K hCK h0 hGood 1 (hem n) (he01 n) (fun q => by simpa only [neg_mul, one_mul] using hEx n q)
  refine (QuasiEverywhere.and hcl hpoint
    (QuasiEverywhere.and hcl hAvoid (QuasiEverywhere.forall_countable hcl hSM))).mono ?_
  intro θ ⟨hθPoint, hθAvoid, hθSM⟩
  let L := rationalMarkovKernel K hCK θ
  have hAdmissible : ∀ᵐ ω ∂L, ∀ n (q : ℚ≥0), ω q ∉ F n → e n (ω q) = 1 := by
    filter_upwards [hθAvoid] with ω hω n q hq
    by_contra hh
    exact hω q (mem_iUnion.mpr ⟨n, hq, hh⟩)
  apply ae_all_iff.mpr
  intro m
  let E (n : ℕ) := {ω : ℚ≥0 → Configuration | ∃ q : ℚ≥0, (q : ℝ) ≤ m ∧ ω q ∉ F n}
  let D := ⋂ n, E n
  let c := Real.exp (-(m : ℝ))
  have hc : 0 < c := Real.exp_pos _
  have hBound (n : ℕ) : ENNReal.ofReal c * L D ≤ ENNReal.ofReal (e n θ) := by
    let Y := discountedSkeletonObservable 1 (e n)
    let H := {ω : ℚ≥0 → Configuration | ∃ q : ℚ≥0, c ≤ Y q ω}
    have hSub : E n ≤ᵐ[L] H := hAdmissible.mono fun ω hω hE => by
      obtain ⟨q, hq, hqF⟩ := hE
      refine ⟨q, ?_⟩
      change c ≤ Real.exp (-(1 : ℝ) * (q : ℝ)) * e n (ω q)
      rw [hω n q hqF, mul_one, neg_mul, one_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg hq)
    have hMax := rational_supermartingale_maximal (hθSM n)
      (fun q => Eventually.of_forall fun ω => mul_nonneg (Real.exp_pos _).le (he01 n (ω q)).1) hc
    have hInit : (∫ ω, Y 0 ω ∂L) = e n θ := by
      have hh : Y 0 =ᵐ[L] fun _ => e n θ := (rationalMarkovKernel_starts K hCK h0 θ).mono
        (fun ω hω => by simp [Y, discountedSkeletonObservable, hω])
      rw [integral_congr_ae hh, integral_const]
      simp
    rw [hInit] at hMax
    exact (mul_le_mul' le_rfl (measure_mono (iInter_subset E n))).trans
      ((mul_le_mul' le_rfl (measure_mono_ae hSub)).trans hMax)
  have hZero : ENNReal.ofReal c * L D = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.tendsto_ofReal hθPoint
    simp only [ENNReal.ofReal_zero] at ht
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hBound)
  have hD : L D = 0 := (mul_eq_zero.mp hZero).resolve_left (ENNReal.ofReal_pos.mpr hc).ne'
  apply ae_iff.mpr
  have he : {ω : ℚ≥0 → Configuration | ¬ ∃ n : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F n} = D := by
    ext ω
    simp only [D, E, mem_iInter, mem_ofPred_eq, not_exists, not_forall, exists_prop]
  rwa [he]

/-- The exact rational CK skeleton of a closable form remains in some
compact member of an actual form subnest on every bounded rational horizon,
with full path-law probability for quasi every initial configuration. -/
theorem exists_compact_nest_rationalSkeleton_containment
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hN : MeasurableSet N)
    (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ (∀ n, IsCompact (F n)) ∧
      QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
        ∀ m : ℕ, ∃ n : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F n) := by
  obtain ⟨F, e, hF, hComp, he, _, hPoint, hEx⟩ := exists_compact_containment_equilibrium_sequence hcl
  refine ⟨F, hF, hComp, quasiEverywhere_rationalSkeleton_containment_of_potentials hcl hN hNcap K hCK h0 hGood
    F (fun n => hF.2.1 n) e (fun n => (he n).1) (fun n => (he n).2.2.2.1)
    (fun n => (he n).2.2.2.2.2.1) hPoint ?_⟩
  intro n q
  have hcoe : (rationalNNReal q : ℝ) = (q : ℝ) := by rfl
  simpa only [hcoe] using hEx n (rationalNNReal q)

/-- Compact containment for an arbitrary supplied actual form nest, retaining
its original indices after selecting a fast equilibrium subsequence. -/
theorem quasiEverywhere_rationalSkeleton_containment_of_compactNest
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hN : MeasurableSet N)
    (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    (F : ℕ → Set Configuration) (hF : IsNest μ F) (_hCompact : ∀ n, IsCompact (F n)) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
      ∀ m : ℕ, ∃ n : ℕ, ∀ q : ℚ≥0, (q : ℝ) ≤ m → ω q ∈ F n) := by
  obtain ⟨e, ns, he, _, _, hPoint, hEx⟩ := exists_nest_equilibrium_sequence_qe_subsequence hcl hF
  have hContain := quasiEverywhere_rationalSkeleton_containment_of_potentials hcl hN hNcap K hCK h0 hGood
    (fun n => F (ns n)) (fun n => hF.2.1 (ns n)) (fun n => e (ns n))
    (fun n => (he (ns n)).1) (fun n => (he (ns n)).2.2.2.1)
    (fun n => (he (ns n)).2.2.2.2.2.1) hPoint (fun n q => by
      have hcoe : (rationalNNReal q : ℝ) = (q : ℝ) := by rfl
      simpa only [hcoe] using hEx (ns n) (rationalNNReal q))
  exact hContain.mono fun θ hθ => hθ.mono fun ω hω m => by
    obtain ⟨n, hn⟩ := hω m
    exact ⟨ns n, hn⟩

end
end CollisionNoncollision
end
