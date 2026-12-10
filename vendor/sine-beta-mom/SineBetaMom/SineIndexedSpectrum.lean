module

public import SineBetaMom.FiniteLabelRestoration
import Mathlib.Order.Filter.AtTopBot.Archimedean

public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- The reciprocal-square comparison of the coupled operator spectra
implies convergence at every fixed index with a nonzero limit. -/
theorem tendsto_index_of_reciprocalSquareComparison {I : Type*} {v : ℕ → I → ℝ} {w : I → ℝ}
    (hSummable : ∀ᶠ N in atTop, Summable (fun i => ((v N i)⁻¹ - (w i)⁻¹)^2))
    (hComparison : Tendsto (fun N => ∑' i, ((v N i)⁻¹ - (w i)⁻¹)^2) atTop (𝓝 0))
    (k : I) (hNonzero : w k ≠ 0) : Tendsto (fun N => v N k) atTop (𝓝 (w k)) := by
  have hSquare : Tendsto (fun N => ((v N k)⁻¹ - (w k)⁻¹)^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (hSummable.mono fun _ hN =>
      hN.le_tsum k fun _ _ => sq_nonneg _) hComparison
  have hReciprocal : Tendsto (fun N => (v N k)⁻¹) atTop (𝓝 ((w k)⁻¹)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hSquare
  simpa only [inv_inv] using hReciprocal.inv₀ (inv_ne_zero hNonzero)

private theorem eventually_mem_Ioo_iff_of_tendsto {v : ℕ → ℝ} {x R : ℝ}
    (h : Tendsto v atTop (𝓝 x)) (hL : x ≠ -R) (hR : x ≠ R) :
    ∀ᶠ n in atTop, v n ∈ Ioo (-R) R ↔ x ∈ Ioo (-R) R := by
  by_cases hx : x ∈ Ioo (-R) R
  · filter_upwards [h (isOpen_Ioo.mem_nhds hx)] with n hn
    exact iff_of_true hn hx
  · have hx' : x < -R ∨ R < x := by
      by_contra! h'
      exact hx ⟨lt_of_le_of_ne h'.1 hL.symm, lt_of_le_of_ne h'.2 hR⟩
    rcases hx' with hx' | hx'
    · filter_upwards [h (Iio_mem_nhds hx')] with n hn
      exact iff_of_false (fun hw => hn.not_ge hw.1.le) hx
    · filter_upwards [h (Ioi_mem_nhds hx')] with n hn
      exact iff_of_false (fun hw => hn.not_ge hw.2.le) hx

private theorem index_mem_Icc_of_mem_window {limitSpec : ℤ → ℝ} {R : ℝ} {a b k : ℤ}
    (hlimitSpec : Monotone limitSpec) (ha : limitSpec a < -R) (hb : R < limitSpec b)
    (hk : limitSpec k ∈ Ioo (-R) R) : k ∈ Icc a b := by
  refine ⟨le_of_not_gt (fun h => ?_), le_of_not_gt (fun h => ?_)⟩
  · exact (hk.1.trans_le (hlimitSpec h.le)).not_gt ha
  · exact ((hlimitSpec h.le).trans_lt hk.2).not_gt hb

/-- Indexed spectral convergence is eventually exact on any fixed window
whose endpoints miss the limiting spectrum. Only finitely many interior
indices and two exterior witnesses enter the argument. -/
theorem indexedSpectra_eventually_window {limitSpec : ℤ → ℝ} {finiteSpec : ℕ → ℤ → ℝ}
    (hlimitSpec : Monotone limitSpec) (hfiniteSpec : ∀ N, 0 < N → Monotone (finiteSpec N))
    (hLower : ∀ x : ℝ, ∃ k : ℤ, limitSpec k < x) (hUpper : ∀ x : ℝ, ∃ k : ℤ, x < limitSpec k)
    (hConv : ∀ k : ℤ, Tendsto (fun N => finiteSpec N k) atTop (𝓝 (limitSpec k)))
    {R : ℝ} (hL : -R ∉ Set.range limitSpec) (hR : R ∉ Set.range limitSpec) :
    {k | limitSpec k ∈ Ioo (-R) R}.Finite ∧
      ∀ᶠ N in atTop, ∀ k : ℤ, finiteSpec N k ∈ Ioo (-R) R ↔ limitSpec k ∈ Ioo (-R) R := by
  obtain ⟨a, ha⟩ := hLower (-R)
  obtain ⟨b, hb⟩ := hUpper R
  refine ⟨(finite_Icc a b).subset (fun k hk => index_mem_Icc_of_mem_window hlimitSpec ha hb hk), ?_⟩
  have hCore : ∀ᶠ N in atTop, ∀ k ∈ Icc a b, finiteSpec N k ∈ Ioo (-R) R ↔ limitSpec k ∈ Ioo (-R) R :=
    (eventually_all_finite (finite_Icc a b)).2 fun k _ =>
      eventually_mem_Ioo_iff_of_tendsto (hConv k)
        (fun h => hL ⟨k, h⟩) (fun h => hR ⟨k, h⟩)
  filter_upwards [hCore, hConv a (Iio_mem_nhds ha), hConv b (Ioi_mem_nhds hb),
    eventually_gt_atTop (0 : ℕ)] with N hCoreN haN hbN hN k
  by_cases hk : k ∈ Icc a b
  · exact hCoreN k hk
  · exact iff_of_false (fun h => hk (index_mem_Icc_of_mem_window (hfiniteSpec N hN) haN hbN h))
      (fun h => hk (index_mem_Icc_of_mem_window hlimitSpec ha hb h))

/-- The exact set cut at the principal chart converts stable indexed windows
to matching of finite angle labels. -/
theorem indexedSpectra_windowMatch {limitSpec : ℤ → ℝ} {finiteSpec : ℕ → ℤ → ℝ}
    {angles : (N : ℕ) → Angles N}
    (hlimitSpec : StrictMono limitSpec) (hfiniteSpec : ∀ N, 0 < N → StrictMono (finiteSpec N))
    (hLower : ∀ x : ℝ, ∃ k : ℤ, limitSpec k < x) (hUpper : ∀ x : ℝ, ∃ k : ℤ, x < limitSpec k)
    (hConv : ∀ k : ℤ, Tendsto (fun N => finiteSpec N k) atTop (𝓝 (limitSpec k)))
    (hAngles : ∀ N, 0 < N → Function.Injective (angles N))
    (hChart : ∀ N : ℕ, 0 < N → Set.range (fun i => (N : ℝ) * angles N i) =
      Set.range (finiteSpec N) ∩ spatialInterval N)
    {R : ℝ} (hL : -R ∉ Set.range limitSpec) (hR : R ∉ Set.range limitSpec) :
    ∃ (q L : ℕ) (points : Fin q ↪ ℝ) (labels : (n : ℕ) → Fin q ↪ Fin (n + L)),
      Set.range points = Set.range limitSpec ∩ Ioo (-R) R ∧
      (∀ n, Set.range (labels n) =
        {i | ((n + L : ℕ) : ℝ) * angles (n + L) i ∈ Ioo (-R) R}) ∧
      (∀ i : Fin q, Tendsto
        (fun n : ℕ => ((n + L : ℕ) : ℝ) * angles (n + L) (labels n i))
        atTop (𝓝 (points i))) := by
  obtain ⟨hFinite, hStable⟩ := indexedSpectra_eventually_window hlimitSpec.monotone
    (fun N hN => (hfiniteSpec N hN).monotone) hLower hUpper hConv hL hR
  have hLarge : ∀ᶠ N : ℕ in atTop, R < Real.pi * (N : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (R / Real.pi)] with N hN
    simpa only [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp hN
  obtain ⟨L, hL'⟩ := eventually_atTop.mp
    (hStable.and (hLarge.and (eventually_gt_atTop (0 : ℕ))))
  let K := {k : ℤ | limitSpec k ∈ Ioo (-R) R}
  let _ : Fintype K := hFinite.fintype
  let q := Fintype.card K
  let e : Fin q ≃ K := (Fintype.equivFin K).symm
  let points : Fin q ↪ ℝ := ⟨fun i => limitSpec (e i), hlimitSpec.injective.comp (Subtype.val_injective.comp e.injective)⟩
  have hTail (n : ℕ) := hL' (n + L) (Nat.le_add_left L n)
  have hFind (n : ℕ) (k : K) :
      ∃ i : Fin (n + L), ((n + L : ℕ) : ℝ) * angles (n + L) i = finiteSpec (n + L) k := by
    change finiteSpec (n + L) k ∈ Set.range (fun i => ((n + L : ℕ) : ℝ) * angles (n + L) i)
    rw [hChart _ (hTail n).2.2]
    refine ⟨⟨k, rfl⟩, ?_⟩
    have hk := ((hTail n).1 k).2 k.property
    refine ⟨?_, hk.2.trans (hTail n).2.1⟩
    simpa only [neg_mul] using (neg_le_neg (hTail n).2.1.le).trans hk.1.le
  choose ix hix using hFind
  let labels (n : ℕ) : Fin q ↪ Fin (n + L) := ⟨fun i => ix n (e i), by
    intro i j hij
    change ix n (e i) = ix n (e j) at hij
    apply e.injective
    apply Subtype.ext
    apply (hfiniteSpec _ (hTail n).2.2).injective
    rw [← hix n (e i), ← hix n (e j), hij]⟩
  refine ⟨q, L, points, labels, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨e i, rfl⟩, (e i).property⟩
    · rintro ⟨⟨k, rfl⟩, hk⟩
      refine ⟨e.symm ⟨k, hk⟩, ?_⟩
      simp [points]
  · intro n
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      change ((n + L : ℕ) : ℝ) * angles (n + L) (ix n (e j)) ∈ Ioo (-R) R
      rw [hix n (e j)]
      exact ((hTail n).1 (e j)).2 (e j).property
    · intro hi
      change ((n + L : ℕ) : ℝ) * angles (n + L) i ∈ Ioo (-R) R at hi
      have hiChart := Set.mem_range_self (f := fun i => ((n + L : ℕ) : ℝ) * angles (n + L) i) i
      rw [hChart _ (hTail n).2.2] at hiChart
      obtain ⟨⟨k, hk⟩, _⟩ := hiChart
      have hkK : k ∈ K := ((hTail n).1 k).1 (hk ▸ hi)
      refine ⟨e.symm ⟨k, hkK⟩, ?_⟩
      have hSame : ((n + L : ℕ) : ℝ) * angles (n + L) (ix n ⟨k, hkK⟩) =
          ((n + L : ℕ) : ℝ) * angles (n + L) i := (hix n ⟨k, hkK⟩).trans hk
      apply hAngles _ (hTail n).2.2
      have hRank : ((n + L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hTail n).2.2.ne'
      change angles (n + L) (ix n (e (e.symm ⟨k, hkK⟩))) = angles (n + L) i
      rw [Equiv.apply_symm_apply]
      exact mul_left_cancel₀ hRank hSame
  · intro i
    have hShift := (hConv (e i)).comp (tendsto_add_atTop_nat L)
    refine hShift.congr fun n => ?_
    exact (hix n (e i)).symm

/-- Reference input at the level of the indexed spectra in Valkó–Virág,
Corollary 2. The finite law is the ordered principal-chart law. -/
structure SineIndexedSpectralCoupling (β : ℝ) (S : PhaseModel) where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  phaseSample : Sample → S.Sample
  phaseLaw : @MeasurePreserving Sample S.Sample space S.space phaseSample law S.law
  sortedAngles : (N : ℕ) → Sample → Angles N
  sortedLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (sortedAngles N) law ((circularLaw β N).map sortAngles)
  limitIndex : Sample → ℤ → ℝ
  finiteIndex : ℕ → Sample → ℤ → ℝ
  orderedSpectra : ∀ᵐ ω ∂law,
    StrictMono (limitIndex ω) ∧
    (∀ x : ℝ, ∃ k : ℤ, limitIndex ω k < x) ∧
    (∀ x : ℝ, ∃ k : ℤ, x < limitIndex ω k) ∧
    (∀ N, 0 < N → StrictMono (finiteIndex N ω)) ∧
    (∀ N, 0 < N → Function.Injective (sortedAngles N ω))
  spectrumSets : ∀ᵐ ω ∂law,
    Set.range (limitIndex ω) = phasePoints S (phaseSample ω) ∧
    ∀ N : ℕ, 0 < N → Set.range (fun i => (N : ℝ) * sortedAngles N ω i) =
      Set.range (finiteIndex N ω) ∩ spatialInterval N
  indexConvergence : ∀ᵐ ω ∂law, ∀ k : ℤ,
    Tendsto (fun N => finiteIndex N ω k) atTop (𝓝 (limitIndex ω k))

attribute [instance] SineIndexedSpectralCoupling.space

/-- Corollary 2's indexed convergence supplies every compact-window match. -/
theorem sineSortedSpectralCoupling_of_indexed {β : ℝ} {S : PhaseModel}
    (C : SineIndexedSpectralCoupling β S) : Nonempty (SineSortedSpectralCoupling β S) := by
  refine ⟨{
    Sample := C.Sample
    space := C.space
    law := C.law
    phaseSample := C.phaseSample
    phaseLaw := C.phaseLaw
    sortedAngles := C.sortedAngles
    sortedLaw := C.sortedLaw
    localMatch := ?_ }⟩
  intro R _
  filter_upwards [C.orderedSpectra, C.spectrumSets, C.indexConvergence]
    with ω hOrder hSets hConv hL hR
  rw [← hSets.1] at hL hR ⊢
  exact indexedSpectra_windowMatch hOrder.1 hOrder.2.2.2.1 hOrder.2.1 hOrder.2.2.1
    hConv hOrder.2.2.2.2 hSets.2 hL hR

/-- The source-facing indexed reference coupling gives the exact labelled
spectral coupling used for the finite correlation limit. -/
theorem sineSpectralCoupling_of_indexed {β : ℝ} {S : PhaseModel} [IsProbabilityMeasure S.law]
    (hβ : 0 ≤ β) (C : SineIndexedSpectralCoupling β S) : Nonempty (SineSpectralCoupling β S) := by
  obtain ⟨C'⟩ := sineSortedSpectralCoupling_of_indexed C
  exact sineSpectralCoupling_of_sorted hβ C'

end SineBetaMom

end
