module

public import SineBetaMom.ReciprocalWindow
public import SineBetaMom.Ensembles
import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- Squared ℓ² convergence of simple reciprocal spectra and exact chart
identification give the finite window matching used by the factorial
local-limit adapter. No cofinality of either sign is required. -/
theorem reciprocalSpectra_windowMatch {ι : Type*}
    {r : ℕ → ι → ℝ} {s : ι → ℝ} {angles : (N : ℕ) → Angles N}
    (hr : ∀ N, Summable (fun i => (r N i)^2)) (hs : Summable (fun i => (s i)^2))
    (h : Tendsto (fun N => ∑' i, (r N i - s i)^2) atTop (𝓝 0))
    (hSimple : Set.InjOn s {i | s i ≠ 0})
    (hFiniteSimple : ∀ N, 0 < N → Set.InjOn (r N) {i | r N i ≠ 0})
    (hAngles : ∀ N, 0 < N → Function.Injective (angles N))
    (hChart : ∀ N : ℕ, 0 < N → Set.range (fun i => (N : ℝ) * angles N i) =
      reciprocalSpectralPoints (r N) ∩ spatialInterval N)
    {R : ℝ} (hR : 0 < R) (hL : -R ∉ reciprocalSpectralPoints s) (hU : R ∉ reciprocalSpectralPoints s) :
    ∃ (q L : ℕ) (points : Fin q ↪ ℝ) (labels : (n : ℕ) → Fin q ↪ Fin (n + L)),
      Set.range points = reciprocalSpectralPoints s ∩ Ioo (-R) R ∧
      (∀ n, Set.range (labels n) =
        {i | ((n + L : ℕ) : ℝ) * angles (n + L) i ∈ Ioo (-R) R}) ∧
      (∀ i : Fin q, Tendsto
        (fun n : ℕ => ((n + L : ℕ) : ℝ) * angles (n + L) (labels n i))
        atTop (𝓝 (points i))) := by
  let K := reciprocalWindowIndices s R
  let _ : Fintype K := (finite_reciprocalWindowIndices hs hR).fintype
  let q := Fintype.card K
  let e : Fin q ≃ K := (Fintype.equivFin K).symm
  let points : Fin q ↪ ℝ := ⟨fun j => (s (e j))⁻¹, fun i j hij =>
    e.injective (Subtype.ext (hSimple (e i).2.1 (e j).2.1 (inv_injective hij)))⟩
  have hLarge : ∀ᶠ N : ℕ in atTop, R < Real.pi * (N : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (R / Real.pi)] with N hN
    simpa only [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp hN
  obtain ⟨L, hTail⟩ := eventually_atTop.mp
    ((eventually_reciprocalWindowIndices_eq hr hs h hR hL hU).and
      (hLarge.and (eventually_gt_atTop (0 : ℕ))))
  have hWin (n : ℕ) : reciprocalWindowIndices (r (n + L)) R = K :=
    (hTail (n + L) (Nat.le_add_left L n)).1
  have hN (n : ℕ) : 0 < n + L := (hTail (n + L) (Nat.le_add_left L n)).2.2
  have hChartWin (n : ℕ) : Ioo (-R) R ⊆ spatialInterval (n + L) := by
    intro x hx
    have hB := (hTail (n + L) (Nat.le_add_left L n)).2.1
    exact ⟨by simpa only [neg_mul] using (neg_le_neg hB.le).trans hx.1.le, hx.2.trans hB⟩
  have hK (n : ℕ) (k : K) : (k : ι) ∈ reciprocalWindowIndices (r (n + L)) R := by
    rw [hWin]
    exact k.2
  have hFind (n : ℕ) (k : K) : ∃ i : Fin (n + L),
      ((n + L : ℕ) : ℝ) * angles (n + L) i = (r (n + L) k)⁻¹ := by
    change _ ∈ Set.range _
    rw [hChart _ (hN n)]
    exact ⟨⟨k, (hK n k).1, rfl⟩, hChartWin n (hK n k).2⟩
  choose lab hLab using hFind
  let labels (n : ℕ) : Fin q ↪ Fin (n + L) := ⟨fun j => lab n (e j), by
    intro i j hij
    change lab n (e i) = lab n (e j) at hij
    have hij' : (r (n + L) (e i))⁻¹ = (r (n + L) (e j))⁻¹ := by
      rw [← hLab n (e i), ← hLab n (e j), hij]
    exact e.injective (Subtype.ext ((hFiniteSimple _ (hN n))
      (hK n (e i)).1 (hK n (e j)).1 (inv_injective hij')))⟩
  refine ⟨q, L, points, labels, ?_, ?_, ?_⟩
  · rw [← image_reciprocalWindowIndices]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (e i).2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨e.symm ⟨k, hk⟩, ?_⟩
      change (s (e (e.symm ⟨k, hk⟩)))⁻¹ = (s k)⁻¹
      rw [Equiv.apply_symm_apply]
  · intro n
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      change ((n + L : ℕ) : ℝ) * angles (n + L) (lab n (e j)) ∈ Ioo (-R) R
      rw [hLab n (e j)]
      exact (hK n (e j)).2
    · intro hi
      change ((n + L : ℕ) : ℝ) * angles (n + L) i ∈ Ioo (-R) R at hi
      have hMem := Set.mem_range_self (f := fun i => ((n + L : ℕ) : ℝ) * angles (n + L) i) i
      rw [hChart _ (hN n)] at hMem
      obtain ⟨⟨k, hk, hEq⟩, -⟩ := hMem
      have hEq' : (r (n + L) k)⁻¹ = ((n + L : ℕ) : ℝ) * angles (n + L) i := hEq
      have hkW : k ∈ reciprocalWindowIndices (r (n + L)) R := ⟨hk, by rwa [hEq']⟩
      have hkK : k ∈ K := hWin n ▸ hkW
      refine ⟨e.symm ⟨k, hkK⟩, ?_⟩
      have hSame := (hLab n ⟨k, hkK⟩).trans hEq
      have hRank : ((n + L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      change lab n (e (e.symm ⟨k, hkK⟩)) = i
      rw [Equiv.apply_symm_apply]
      exact hAngles _ (hN n) (mul_left_cancel₀ hRank hSame)
  · intro i
    have hp := ((tendsto_reciprocalSlot_of_sq_distance hr hs h (e i)).inv₀ (e i).2.1).comp
      (tendsto_add_atTop_nat L)
    exact hp.congr fun n => (hLab n (e i)).symm

end SineBetaMom

end
