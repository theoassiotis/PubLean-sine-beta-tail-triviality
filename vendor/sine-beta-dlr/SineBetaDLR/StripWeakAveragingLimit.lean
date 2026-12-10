module

public import SineBetaDLR.StripFieldLp
public import SineBetaDLR.HilbertProductWeakLimit

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

private theorem HilbertProductWeakClusterPt.restriction_eq_of_sub_tendsto_zero
    {M : Type*} {H : M → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, InnerProductSpace ℝ (H m)] [∀ m, CompleteSpace (H m)]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {u : ℕ → ∀ m, H m} {x : ∀ m, H m}
    (hx : HilbertProductWeakClusterPt x atTop u) (m k : M)
    (A : H m →L[ℝ] G) (D : H k →L[ℝ] G)
    (h : Tendsto (fun n => A (u n m) - D (u n k)) atTop (𝓝 0)) :
    A (x m) = D (x k) := by
  let y := A (x m) - D (x k)
  let J : G →L[ℝ] ℝ := innerSL ℝ y
  have ht : Tendsto (fun n => (J.comp A) (u n m) - (J.comp D) (u n k)) atTop (𝓝 0) := by
    have hcomp := (J.continuous.continuousAt (x := 0)).tendsto.comp h
    rw [map_zero] at hcomp
    exact hcomp.congr (fun n => J.map_sub (A (u n m)) (D (u n k)))
  have hscalar := hx.pair_functional_eq_of_tendsto m k (J.comp A) (J.comp D) ht
  have hy : ‖y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪y, A (x m) - D (x k)⟫_ℝ = 0
    rw [inner_sub_right]
    exact hscalar
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg y]) : y = 0)

private theorem iUnion_fieldStrips :
    (⋃ n : ℕ, (univ : Set Configuration) ×ˢ strip ((n : ℝ) + 1)) = univ := by
  apply eq_univ_of_forall
  rintro ⟨γ, X⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |X 0|
  exact mem_iUnion.mpr ⟨n, mem_univ _, abs_le.mp (by linarith)⟩

private theorem ae_fieldPairShift_of_strips (P : PointProcess) (t : ℝ)
    (F : Configuration × Plane → Plane)
    (h : ∀ m : ℕ, F ∘ fieldPairShift t =ᵐ[fieldStripMeasure P ((m : ℝ) + 1)] F) :
    F ∘ fieldPairShift t =ᵐ[(P : Measure Configuration).prod volume] F := by
  let μ := (P : Measure Configuration).prod (volume : Measure Plane)
  let S := fun n : ℕ => (univ : Set Configuration) ×ˢ strip ((n : ℝ) + 1)
  have he : F ∘ fieldPairShift t =ᵐ[μ.restrict (⋃ n, S n)] F := by
    apply (ae_eq_restrict_iUnion_iff _ _ _).mpr
    intro m
    exact (h m).filter_mono (ae_mono (fieldStripMeasure_eq_restrict P _).ge)
  rwa [show (⋃ n, S n) = univ from iUnion_fieldStrips, Measure.restrict_univ] at he

/-- Pass strip L² bounds, translation constraints, and weak test limits to a
single jointly Borel field. The shift moves particles and spatial arguments
together by minus the displacement. -/
theorem exists_measurable_stripField_of_approximation {I : Type*}
    (P : PointProcess) (hS : IsStationary P)
    (Fseq : ℕ → Configuration × Plane → Plane)
    (hL : ∀ n m : ℕ, MemLp (Fseq n) 2 (fieldStripMeasure P ((m : ℝ) + 1)))
    (B : ℕ → ℝ)
    (hB : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ‖(hL n m).toLp (Fseq n)‖ ≤ B m)
    (hTranslation : ∀ (t : ℝ) (m k : ℕ) (h : (m : ℝ) + 1 + |t| ≤ (k : ℝ) + 1),
      Tendsto (fun n => ‖fieldStripLpShift P hS t h ((hL n k).toLp (Fseq n)) -
        (hL n m).toLp (Fseq n)‖) atTop (𝓝 0))
    (c : I → ℕ) (ℓ : ∀ i, FieldStripLp P (((c i : ℕ) : ℝ) + 1) →L[ℝ] ℝ)
    (a : I → ℝ)
    (hTest : ∀ i, Tendsto (fun n => ℓ i ((hL n (c i)).toLp (Fseq n))) atTop (𝓝 (a i))) :
    ∃ F : Configuration × Plane → Plane, Measurable F ∧
      ∃ hF : ∀ m : ℕ, MemLp F 2 (fieldStripMeasure P ((m : ℝ) + 1)),
        (∀ m : ℕ, ‖(hF m).toLp F‖ ≤ B m) ∧
        (∀ t : ℝ, F ∘ fieldPairShift t =ᵐ[(P : Measure Configuration).prod volume] F) ∧
        ∀ i, ℓ i ((hF (c i)).toLp F) = a i := by
  let U := fun (n m : ℕ) => (hL n m).toLp (Fseq n)
  obtain ⟨u, huB, hu⟩ := exists_hilbertProductWeakClusterPt_of_sequence U B hB
  have hcoherent (m k : ℕ) (hmk : m ≤ k) :
      fieldStripLpRestrict P
        (show (m : ℝ) + 1 ≤ (k : ℝ) + 1 by exact_mod_cast Nat.succ_le_succ hmk) (u k) = u m := by
    have hmk' : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmk
    apply hu.restriction_eq_of_eventuallyEq k m (fieldStripLpRestrict P hmk')
      (ContinuousLinearMap.id ℝ (FieldStripLp P ((m : ℝ) + 1)))
    apply Eventually.of_forall
    intro n
    apply Lp.ext
    exact (fieldStripLpRestrict_ae P hmk' (U n k)).trans
      (((hL n k).coeFn_toLp.filter_mono (ae_mono (fieldStripMeasure_mono P hmk'))).trans
        (hL n m).coeFn_toLp.symm)
  let F := glueFieldStripLp P u
  have hm := measurable_glueFieldStripLp P u
  have hae (m : ℕ) : F =ᵐ[fieldStripMeasure P ((m : ℝ) + 1)] u m :=
    glueFieldStripLp_ae P u hcoherent m
  have hF (m : ℕ) : MemLp F 2 (fieldStripMeasure P ((m : ℝ) + 1)) :=
    (Lp.memLp (u m)).ae_eq (hae m).symm
  have heq (m : ℕ) : (hF m).toLp F = u m := by
    apply Lp.ext
    exact (hF m).coeFn_toLp.trans (hae m)
  refine ⟨F, hm, hF, fun m => heq m ▸ huB m, ?_, ?_⟩
  · intro t
    apply ae_fieldPairShift_of_strips
    intro m
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) + 1 + |t|)
    have hmk : (m : ℝ) + 1 + |t| ≤ (k : ℝ) + 1 := by linarith
    have hs : fieldStripLpShift P hS t hmk (u k) = u m :=
      hu.restriction_eq_of_sub_tendsto_zero k m (fieldStripLpShift P hS t hmk)
        (ContinuousLinearMap.id ℝ (FieldStripLp P ((m : ℝ) + 1)))
        (tendsto_zero_iff_norm_tendsto_zero.mpr (hTranslation t m k hmk))
    have ht := fieldStripLpShift_ae P hS t hmk (u k)
    rw [hs] at ht
    have haeMap : ∀ᵐ z ∂(fieldStripMeasure P ((m : ℝ) + 1)).map (fieldPairShift t),
        F z = u k z := (hae k).filter_mono (ae_mono (map_fieldStripMeasure_fieldPairShift_le P hS t hmk))
    have hc : F ∘ fieldPairShift t =ᵐ[fieldStripMeasure P ((m : ℝ) + 1)] (u k) ∘ fieldPairShift t :=
      ae_of_ae_map (measurePreserving_fieldPairShift P hS t).measurable.aemeasurable haeMap
    exact hc.trans (ht.symm.trans (hae m).symm)
  · intro i
    rw [heq]
    exact hu.functional_eq_of_tendsto (c i) (ℓ i) (hTest i)

end

end SineBetaDLR

end
