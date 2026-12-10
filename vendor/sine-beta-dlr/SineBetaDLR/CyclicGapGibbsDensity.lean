module

public import SineBetaDLR.CircularGapPalmLaw
public import SineBetaDLR.PeriodicComparison
public import SineBetaDLR.CyclicGapLocalComparison
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The Section 8 potential is precisely the unnormalised circular pair kernel. -/
theorem cyclicGapPotential_eq_periodicLogSineKernel (n r : ℝ) :
    cyclicGapPotential n r = periodicLogSineKernel n r := by
  unfold cyclicGapPotential periodicLogSineKernel
  congr 4
  ring_nf

/-- A one-step extension of a proper cyclic sum. -/
theorem cyclicGapSum_succ {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n)
    {k : ℕ} (hk : k < n) :
    cyclicGapSum x i (k + 1) = cyclicGapSum x i k + x (i + ⟨k,hk⟩) := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
      insert ⟨k,hk⟩ (Finset.univ.filter fun j : Fin n => j.val < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h)
      · exact Nat.lt_succ_self k
      · omega
  rw [cyclicGapSum, he, Finset.sum_insert (by simp)]
  change x (i + ⟨k,hk⟩) + cyclicGapSum x i k = _
  ring_nf

/-- Cyclic sums telescope on the quotient circle, including the full period. -/
theorem cyclicGapSum_tupleCyclicGaps_mod {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    (cyclicGapSum (tupleCyclicGaps u) i k : AddCircle (n : ℝ)) =
      (u (i + Fin.ofNat n k) : AddCircle (n : ℝ)) - (u i : AddCircle (n : ℝ)) := by
  induction k with
  | zero => simp [cyclicGapSum]
  | succ k ih =>
    rw [cyclicGapSum_succ _ _ (by omega), AddCircle.coe_add, ih (by omega)]
    have hcast : (⟨k, by omega⟩ : Fin n) = Fin.ofNat n k := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt (show k < n by omega)]
    rw [hcast]
    have hpot (j : Fin n) : (tupleCyclicGaps u j : AddCircle (n : ℝ)) =
        (u (j + 1) : AddCircle (n : ℝ)) - (u j : AddCircle (n : ℝ)) := by
      rw [tupleCyclicGaps, AddCircle.coe_add, AddCircle.coe_sub]
      split_ifs <;> simp [AddCircle.coe_period]
    rw [hpot]
    have hs : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [hs, ← add_assoc]
    abel

/-- Every proper oriented gap sum has exactly the original circular pair
interaction. No additive normalisation is inserted. -/
theorem cyclicGapPotential_tupleCyclicGaps_sum {n : ℕ} [NeZero n]
    (u : Fin n → ℝ) (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    cyclicGapPotential n (cyclicGapSum (tupleCyclicGaps u) i k) =
      periodicLogSineKernel n (u (i + Fin.ofNat n k) - u i) := by
  rw [cyclicGapPotential_eq_periodicLogSineKernel]
  have he := congrArg (circlePeriodicLogSineKernel (n : ℝ)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))
      (cyclicGapSum_tupleCyclicGaps_mod u i hk)
  rw [← AddCircle.coe_sub] at he
  simpa only [circlePeriodicLogSineKernel_coe] using he

private theorem cyclic_oriented_row {n : ℕ} [NeZero n] (u : Fin n → ℝ) (i : Fin n) :
    (∑ k ∈ Finset.Icc 1 (n - 1),
      cyclicGapPotential n (cyclicGapSum (tupleCyclicGaps u) i k)) =
      ∑ j : Fin n, if i ≠ j then periodicLogSineKernel n (u j - u i) else 0 := by
  have hfirst : (∑ k ∈ Finset.Icc 1 (n - 1),
      cyclicGapPotential n (cyclicGapSum (tupleCyclicGaps u) i k)) =
      ∑ j ∈ (Finset.univ.erase (0 : Fin n)), periodicLogSineKernel n (u (i + j) - u i) := by
    apply Finset.sum_bij (fun k _ => Fin.ofNat n k)
    · intro k hk
      have hkm := Finset.mem_Icc.mp hk
      have hkn : k < n := by have hn := Nat.pos_of_ne_zero (NeZero.ne n); omega
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hz
      have hv := congrArg Fin.val hz
      simp only [Fin.ofNat, Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt hkn] at hv
      omega
    · intro a ha b hb he
      have han : a < n := by have := Finset.mem_Icc.mp ha; have := Nat.pos_of_ne_zero (NeZero.ne n); omega
      have hbn : b < n := by have := Finset.mem_Icc.mp hb; have := Nat.pos_of_ne_zero (NeZero.ne n); omega
      have hv := congrArg Fin.val he
      simpa only [Fin.ofNat, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn] using hv
    · intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      refine ⟨j.val, Finset.mem_Icc.mpr ⟨?_, by have := j.isLt; omega⟩, ?_⟩
      · have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      · apply Fin.ext
        simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt]
    · intro k hk
      exact cyclicGapPotential_tupleCyclicGaps_sum u i
        (by have := Finset.mem_Icc.mp hk; omega)
  rw [hfirst]
  calc
    _ = ∑ j : Fin n, if j ≠ 0 then periodicLogSineKernel n (u (i + j) - u i) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext j
      simp [and_comm]
    _ = ∑ j : Fin n, if i ≠ i + j then periodicLogSineKernel n (u (i + j) - u i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply propext
      exact (by constructor <;> intro h he <;> apply h <;> simpa using he : j ≠ 0 ↔ i ≠ i + j)
    _ = _ := Equiv.sum_comp (Equiv.addLeft i)
      (fun j : Fin n => if i ≠ j then periodicLogSineKernel n (u j - u i) else 0)

private theorem oriented_pairs_eq_two_hamiltonian {n : ℕ} (p : ℝ) (u : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then periodicLogSineKernel p (u j - u i) else 0) =
      2 * periodicHamiltonianValue p u := by
  have hsym (i j : Fin n) : periodicLogSineKernel p (u j - u i) =
      periodicLogSineKernel p (u i - u j) := by
    rw [← neg_sub (u i) (u j), periodicLogSineKernel_even]
  have he (i j : Fin n) : (if i ≠ j then periodicLogSineKernel p (u j - u i) else 0) =
      (if i < j then periodicLogSineKernel p (u i - u j) else 0) +
      (if j < i then periodicLogSineKernel p (u j - u i) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le, hsym]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n =>
    if j < i then periodicLogSineKernel p (u j - u i) else 0)]
  change periodicHamiltonianValue p u + periodicHamiltonianValue p u = _
  ring_nf

/-- The exact deterministic identity underlying (69)–(70): both pair
orientations give `β` times the pair Hamiltonian, with no additive constant. -/
theorem cyclicGapEnergy_tupleCyclicGaps {n : ℕ} [NeZero n]
    (β : ℝ) (u : Fin n → ℝ) :
    cyclicGapEnergy β (tupleCyclicGaps u) = β * periodicHamiltonianValue (n : ℝ) u := by
  unfold cyclicGapEnergy
  simp_rw [cyclic_oriented_row]
  rw [oriented_pairs_eq_two_hamiltonian]
  ring_nf

/-- Simultaneous cyclic rerooting preserves every consecutive interaction. -/
theorem cyclicGapSum_rotate {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i J : Fin n) (k : ℕ) :
    cyclicGapSum (cyclicGapRotate J x) i k = cyclicGapSum x (i + J) k := by
  apply Finset.sum_congr rfl
  intro j _
  change x ((i + j) + J) = x ((i + J) + j)
  congr 1
  ac_rfl

theorem cyclicGapEnergy_rotate {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ) (J : Fin n) :
    cyclicGapEnergy β (cyclicGapRotate J x) = cyclicGapEnergy β x := by
  unfold cyclicGapEnergy
  simp_rw [cyclicGapSum_rotate]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight J)
    (fun i : Fin n => ∑ k ∈ Finset.Icc 1 (n - 1), cyclicGapPotential n (cyclicGapSum x i k))

/-- Partial sums recover all original gaps, including the final wrap gap. -/
theorem tupleCyclicGaps_gapPartialSum {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (htotal : ∑ i, x i = (n : ℝ)) :
    tupleCyclicGaps (fun i : Fin n => gapPartialSum x i.val) = x := by
  ext i
  have hcast : Fin.ofNat n i.val = i := by
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  have hfull : gapPartialSum x n = n := (gapPartialSum_full x).trans htotal
  by_cases hlast : i.val + 1 = n
  · have hi : i + 1 = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Fin.val_zero]
      rw [Nat.add_mod_mod, hlast, Nat.mod_self]
    have hstep := gapPartialSum_succ x i.val
    rw [hlast, hfull, hcast] at hstep
    simp only [tupleCyclicGaps, hi, Fin.val_zero, gapPartialSum_zero, ite_true]
    linarith
  · have hil : i.val + 1 < n := by have := i.isLt; omega
    have hiv := Fin.val_add_one_of_lt' hil
    have hne : i + 1 ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [hiv, Fin.val_zero] at hv
      omega
    simp only [tupleCyclicGaps, ite_eq_right hne, add_zero, hiv]
    rw [gapPartialSum_succ, hcast]
    ring_nf

/-- Equation (69) in the paper's reconstruction coordinates `s_0,…,s_{n-1}`. -/
theorem cyclicGapEnergy_eq_partialSum_hamiltonian {n : ℕ} [NeZero n]
    (β : ℝ) (x : Fin n → ℝ) (htotal : ∑ i, x i = (n : ℝ)) :
    cyclicGapEnergy β x = β * periodicHamiltonianValue (n : ℝ)
      (fun i : Fin n => gapPartialSum x i.val) := by
  have he := cyclicGapEnergy_tupleCyclicGaps β (fun i : Fin n => gapPartialSum x i.val)
  rw [tupleCyclicGaps_gapPartialSum x htotal] at he
  exact he

/-- The source energy is independent of the selected sorted root. -/
theorem cyclicGapEnergy_rootedCyclicGaps {n : ℕ} [NeZero n] (β : ℝ)
    (γ : Configuration) (hγ : γ ∈ simplePeriodSector n) (J : Fin n) :
    cyclicGapEnergy β (rootedCyclicGaps γ J) =
      β * periodicHamiltonianValue (n : ℝ) (sortedCoordinates n γ) := by
  rw [rootedCyclicGaps, ite_eq_left hγ, cyclicGapEnergy_rotate,
    cyclicGapEnergy_tupleCyclicGaps]

/-- Relation to the existing renormalised configuration energy. That energy
is `2 H_per + n log(n/(2π))`, whereas (69) uses the pair Hamiltonian itself. -/
theorem cyclicGapEnergy_rooted_eq_configurationEnergy {n : ℕ} [NeZero n] (β : ℝ)
    (γ : Configuration) (hγ : γ ∈ simplePeriodSector n) (J : Fin n) :
    cyclicGapEnergy β (rootedCyclicGaps γ J) =
      (β / 2) * ((periodicConfigurationEnergy (n : ℝ) γ).toReal -
        (n : ℝ) * periodicNormalization (n : ℝ)) := by
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let u := sortedCoordinates n γ
  have hu : StrictMono u := strictMono_sortedCoordinates n γ
  have hbox : ∀ i, u i ∈ Ioo (0 : ℝ) n :=
    fun i => sortedCoordinates_mem γ measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2 i
  have hrepr := ofTuple_sortedCoordinates γ measurableSet_Ioo hγ.1 hγ.2.1 hγ.2.2
  have hq : Function.Injective (fun i => (u i : AddCircle (n : ℝ))) := by
    let : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr hn⟩
    intro i j hij
    apply hu.injective
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa using (show u i ∈ Ico (0 : ℝ) n from ⟨(hbox i).1.le, (hbox i).2⟩))
      (by simpa using (show u j ∈ Ico (0 : ℝ) n from ⟨(hbox j).1.le, (hbox j).2⟩))).mp hij
  have henergy : (periodicConfigurationEnergy (n : ℝ) γ).toReal =
      2 * periodicHamiltonianValue (n : ℝ) u + (n : ℝ) * periodicNormalization (n : ℝ) := by
    rw [← hrepr, periodicConfigurationEnergy_ofTuple n hn u hu.injective hbox,
      periodicCoordinateEnergy, ite_eq_left hq, EReal.toReal_coe,
      periodicEnergyValue_eq_two_hamiltonian n hn]
  rw [cyclicGapEnergy_rootedCyclicGaps β γ hγ J, henergy]
  change β * periodicHamiltonianValue (n : ℝ) u = _
  ring_nf

/-- Circular pair Hamiltonians depend only on locations modulo the period. -/
theorem periodicHamiltonianValue_congr_mod {n : ℕ} (p : ℝ) (hp : 0 < p)
    (u v : Fin n → ℝ) (he : ∀ i, (u i : AddCircle p) = (v i : AddCircle p)) :
    periodicHamiltonianValue p u = periodicHamiltonianValue p v := by
  unfold periodicHamiltonianValue
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · change periodicLogSineKernel p (u i - u j) = periodicLogSineKernel p (v i - v j)
    have h := congrArg (circlePeriodicLogSineKernel p hp)
      (show ((u i - u j : ℝ) : AddCircle p) = ((v i - v j : ℝ) : AddCircle p) by
        simp only [AddCircle.coe_sub, he])
    simpa only [circlePeriodicLogSineKernel_coe] using h
  · rfl

theorem periodicHamiltonianValue_translate {n : ℕ} (p t : ℝ) (u : Fin n → ℝ) :
    periodicHamiltonianValue p (fun i => t + u i) = periodicHamiltonianValue p u := by
  unfold periodicHamiltonianValue periodicChord
  simp only [add_sub_add_left_eq_sub]

/-- The actual fixed-cut representatives of the marked reconstructed tuple. -/
def markedGapPositions (n : ℕ) [NeZero n] (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => let y := t + gapPartialSum x i.val
    if (n : ℝ) ≤ y then y - n else y

theorem markedGapPositions_mod (n : ℕ) [NeZero n] (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (markedGapPositions n t x i : AddCircle (n : ℝ)) =
      ((t + gapPartialSum x i.val : ℝ) : AddCircle (n : ℝ)) := by
  dsimp only [markedGapPositions]
  split_ifs <;> simp [AddCircle.coe_period]

theorem markedGapPositions_mem_Ico (n : ℕ) [NeZero n] (t : ℝ) (ht : t ∈ Ico (0 : ℝ) n)
    (x : Fin n → ℝ) (hx : x ∈ positiveGapSimplex n) (i : Fin n) :
    markedGapPositions n t x i ∈ Ico (0 : ℝ) n := by
  have hP := gapPartialSum_mem_Ico hx.1 hx.2 i
  dsimp only [markedGapPositions]
  split_ifs with h
  · constructor <;> linarith [ht.1, ht.2, hP.1, hP.2]
  · constructor <;> linarith [ht.1, ht.2, hP.1, hP.2]

/-- The equality immediately preceding (70), for the paper's actual marked
reconstruction reduced modulo the fixed cut. It is independent of `t`. -/
theorem cyclicGapEnergy_eq_marked_hamiltonian {n : ℕ} [NeZero n]
    (β t : ℝ) (x : Fin n → ℝ) (htotal : ∑ i, x i = (n : ℝ)) :
    cyclicGapEnergy β x = β * periodicHamiltonianValue (n : ℝ) (markedGapPositions n t x) := by
  rw [periodicHamiltonianValue_congr_mod (n : ℝ)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) _
      (fun i => t + gapPartialSum x i.val) (markedGapPositions_mod n t x),
    periodicHamiltonianValue_translate]
  exact cyclicGapEnergy_eq_partialSum_hamiltonian β x htotal

/-- In coordinates `(t,x₁,…,xₙ₋₁)`, the lifted positions have this lower
triangular derivative: every entry on and below the diagonal equals one. -/
def gapLiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem gapLiftMatrix_isLowerTriangular (n : ℕ) : (gapLiftMatrix n).IsLowerTriangular := by
  intro i j hij
  exact ite_eq_right (not_le_of_gt hij)

/-- The lifted marked-coordinate change has determinant exactly one. -/
@[simp] theorem det_gapLiftMatrix (n : ℕ) : (gapLiftMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (gapLiftMatrix_isLowerTriangular n)]
  simp [gapLiftMatrix]

/-- The explicit unwrapped prefix-sum coordinate change. -/
def gapLiftCoordinates (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (gapLiftMatrix n)

theorem gapLiftCoordinates_apply (n : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    gapLiftCoordinates n z i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), z j := by
  simp [gapLiftCoordinates, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, gapLiftMatrix,
    Finset.sum_filter]

/-- On a region with fixed winding indices, reduction modulo the cut only
subtracts a fixed vector; the derivative remains the triangular matrix above. -/
def gapLiftAffineChart (n : ℕ) (q : Fin n → ℤ) (z : Fin n → ℝ) : Fin n → ℝ :=
  gapLiftCoordinates n z - fun i => (q i : ℝ) * n

theorem hasFDerivAt_gapLiftAffineChart (n : ℕ) (q : Fin n → ℤ) (z : Fin n → ℝ) :
    HasFDerivAt (gapLiftAffineChart n q)
      (gapLiftCoordinates n).toContinuousLinearMap z := by
  exact (gapLiftCoordinates n).toContinuousLinearMap.hasFDerivAt.sub_const _

/-- The full-dimensional lifted chart preserves Lebesgue measure. -/
theorem gapLiftCoordinates_map_volume (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).map (gapLiftCoordinates n) = volume := by
  have he := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (M := gapLiftMatrix n) (by simp)
  simpa only [gapLiftCoordinates, det_gapLiftMatrix, inv_one, abs_one, ENNReal.ofReal_one, one_smul] using he

/-- Every affine branch associated with a fixed pattern of crossings at the
cut preserves Lebesgue measure, so its Jacobian introduces no gap-dependent factor. -/
theorem gapLiftAffineChart_map_volume (n : ℕ) (q : Fin n → ℤ) :
    (volume : Measure (Fin n → ℝ)).map (gapLiftAffineChart n q) = volume := by
  have he : gapLiftAffineChart n q =
      (fun y : Fin n → ℝ => y - fun i => (q i : ℝ) * n) ∘ gapLiftCoordinates n := rfl
  have hf : Measurable (gapLiftCoordinates n) :=
    (gapLiftCoordinates n).toContinuousLinearMap.measurable
  have hg : Measurable (fun y : Fin n → ℝ => y - fun i => (q i : ℝ) * n) :=
    measurable_id.sub_const _
  rw [he, ← Measure.map_map hg hf, gapLiftCoordinates_map_volume]
  exact map_sub_right_eq_self _ _

end
end SineBetaDLR
end
