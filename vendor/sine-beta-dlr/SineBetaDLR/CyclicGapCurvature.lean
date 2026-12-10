module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Set Filter Fin.NatCast
open scoped Classical Topology BigOperators

namespace SineBetaDLR
noncomputable section

/-- The periodic logarithmic pair potential from Section 8. -/
def cyclicGapPotential (n r : ℝ) : ℝ :=
  -Real.log |2 * Real.sin ((Real.pi / n)*r)|

def cyclicGapPotentialDeriv (n r : ℝ) : ℝ :=
  -(Real.pi / n) * Real.cos ((Real.pi / n)*r) / Real.sin ((Real.pi / n)*r)

def cyclicGapCurvature (n r : ℝ) : ℝ :=
  (Real.pi / n)^2 / (Real.sin ((Real.pi / n)*r))^2

/-- The nonnegative ratio cost in the scalar transport bound. -/
def gapRatioCost (t : ℝ) : ℝ := t - 1 - Real.log t

def cyclicGapBregman (n x y : ℝ) : ℝ :=
  cyclicGapPotential n y - cyclicGapPotential n x - cyclicGapPotentialDeriv n x * (y - x)

theorem cyclicGap_sin_pos {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    0 < Real.sin ((Real.pi / n)*r) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (div_pos Real.pi_pos hn) hr.1
  · have he : (Real.pi / n)*n = Real.pi := div_mul_cancel₀ _ hn.ne'
    calc
      _ < (Real.pi / n)*n := mul_lt_mul_of_pos_left hr.2 (div_pos Real.pi_pos hn)
      _ = _ := he

/-- The first derivative of the periodic pair potential on its open cell. -/
theorem hasDerivAt_cyclicGapPotential {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    HasDerivAt (cyclicGapPotential n) (cyclicGapPotentialDeriv n r) r := by
  have hs : Real.sin ((Real.pi / n)*r) ≠ 0 := (cyclicGap_sin_pos hn hr).ne'
  have ha := (hasDerivAt_id r).const_mul (Real.pi / n)
  have hsin := (Real.hasDerivAt_sin ((Real.pi / n)*r)).comp r ha
  have hd := ((hsin.const_mul 2).log (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)).neg
  convert hd using 1
  · ext t
    simp only [cyclicGapPotential, Real.log_abs, Function.comp_apply, Pi.neg_apply]
  · dsimp [cyclicGapPotentialDeriv]
    field_simp

/-- Equation (71), the exact second derivative. -/
theorem hasDerivAt_cyclicGapPotentialDeriv {n r : ℝ} (hn : 0 < n)
    (hr : r ∈ Ioo 0 n) :
    HasDerivAt (cyclicGapPotentialDeriv n) (cyclicGapCurvature n r) r := by
  have hs : Real.sin ((Real.pi / n)*r) ≠ 0 := (cyclicGap_sin_pos hn hr).ne'
  have ha := (hasDerivAt_id r).const_mul (Real.pi / n)
  have hsin := (Real.hasDerivAt_sin ((Real.pi / n)*r)).comp r ha
  have hcos := ((Real.hasDerivAt_cos ((Real.pi / n)*r)).comp r ha).const_mul (-(Real.pi / n))
  convert hcos.div hsin hs using 1
  · ext t
    simp only [cyclicGapPotentialDeriv, Function.comp_apply, Pi.div_apply]
  · dsimp [cyclicGapCurvature]
    simp only [mul_one]
    congr 1
    have he := congrArg (fun z : ℝ => (Real.pi / n)^2 * z)
      (Real.sin_sq_add_cos_sq ((Real.pi / n)*r))
    nlinarith

theorem deriv_cyclicGapPotential {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    deriv (cyclicGapPotential n) r = cyclicGapPotentialDeriv n r :=
  (hasDerivAt_cyclicGapPotential hn hr).deriv

/-- The exact iterated derivative form of equation (71). -/
theorem deriv2_cyclicGapPotential {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    deriv (deriv (cyclicGapPotential n)) r = cyclicGapCurvature n r := by
  have he : deriv (cyclicGapPotential n) =ᶠ[𝓝 r] cyclicGapPotentialDeriv n := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact deriv_cyclicGapPotential hn ht
  rw [he.deriv_eq]
  exact (hasDerivAt_cyclicGapPotentialDeriv hn hr).deriv

/-- The curvature lower bound in (71). -/
theorem cyclicGapCurvature_ge_inv_sq {n r : ℝ} (hn : 0 < n) (hr : r ∈ Ioo 0 n) :
    1 / r ^ 2 ≤ cyclicGapCurvature n r := by
  have hc : 0 < Real.pi / n := div_pos Real.pi_pos hn
  have hs := cyclicGap_sin_pos hn hr
  have ht := Real.sin_le (mul_nonneg hc.le hr.1.le)
  have hsq : (Real.sin ((Real.pi / n)*r))^2 ≤ ((Real.pi / n)*r)^2 :=
    (sq_le_sq₀ hs.le (mul_nonneg hc.le hr.1.le)).mpr ht
  rw [cyclicGapCurvature, div_le_div_iff₀ (sq_pos_of_pos hr.1) (sq_pos_of_pos hs)]
  simpa only [one_mul, mul_pow] using hsq

/-- The lower bound in (71) stated for the actual second derivative. -/
theorem deriv2_cyclicGapPotential_ge_inv_sq {n r : ℝ} (hn : 0 < n)
    (hr : r ∈ Ioo 0 n) : 1 / r ^ 2 ≤ deriv (deriv (cyclicGapPotential n)) r := by
  rw [deriv2_cyclicGapPotential hn hr]
  exact cyclicGapCurvature_ge_inv_sq hn hr

private theorem cyclicGap_reflect_argument {n : ℝ} (hn : n ≠ 0) (r : ℝ) :
    (Real.pi / n)*(n - r) = Real.pi - (Real.pi / n)*r := by
  field_simp

/-- Reflection preserves the pair potential. -/
theorem cyclicGapPotential_reflect {n : ℝ} (hn : 0 < n) (r : ℝ) :
    cyclicGapPotential n (n - r) = cyclicGapPotential n r := by
  rw [cyclicGapPotential, cyclicGapPotential, cyclicGap_reflect_argument hn.ne', Real.sin_pi_sub]

/-- Reflection reverses the first derivative. -/
theorem cyclicGapPotentialDeriv_reflect {n : ℝ} (hn : 0 < n) (r : ℝ) :
    cyclicGapPotentialDeriv n (n - r) = -cyclicGapPotentialDeriv n r := by
  rw [cyclicGapPotentialDeriv, cyclicGapPotentialDeriv,
    cyclicGap_reflect_argument hn.ne', Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- Simultaneous reflection preserves the scalar Bregman divergence. -/
theorem cyclicGapBregman_reflect {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    cyclicGapBregman n (n - x) (n - y) = cyclicGapBregman n x y := by
  rw [cyclicGapBregman, cyclicGapBregman, cyclicGapPotential_reflect hn,
    cyclicGapPotential_reflect hn, cyclicGapPotentialDeriv_reflect hn]
  ring

private theorem convexOn_cyclicGapPotential_add_log {n : ℝ} (hn : 0 < n) :
    ConvexOn ℝ (Ioo 0 n) (fun r => cyclicGapPotential n r + Real.log r) := by
  let F : ℝ → ℝ := fun r => cyclicGapPotential n r + Real.log r
  let F' : ℝ → ℝ := fun r => cyclicGapPotentialDeriv n r + r⁻¹
  let F'' : ℝ → ℝ := fun r => cyclicGapCurvature n r - (r^2)⁻¹
  have hd (r : ℝ) (hr : r ∈ Ioo 0 n) : HasDerivAt F (F' r) r :=
    (hasDerivAt_cyclicGapPotential hn hr).add (Real.hasDerivAt_log hr.1.ne')
  have hdd (r : ℝ) (hr : r ∈ Ioo 0 n) : HasDerivAt F' (F'' r) r := by
    convert (hasDerivAt_cyclicGapPotentialDeriv hn hr).add (hasDerivAt_inv hr.1.ne') using 1
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 n)
    (f' := F') (f'' := F'')
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hd r hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact (hdd r hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    exact sub_nonneg.mpr (by simpa only [one_div] using cyclicGapCurvature_ge_inv_sq hn hr)

private theorem convex_supporting_line {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ S f) {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hd : HasDerivAt f f' x) : f' * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have he := hf.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field] at he
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp he
  · simp
  · have he := hf.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field] at he
    have ht := (div_le_iff₀ (sub_pos.mpr hyx)).mp he
    nlinarith

/-- Equation (76): the scalar Bregman cost dominates the ratio cost. -/
theorem gapRatioCost_le_cyclicGapBregman {n x y : ℝ} (hn : 0 < n)
    (hx : x ∈ Ioo 0 n) (hy : y ∈ Ioo 0 n) :
    gapRatioCost (y / x) ≤ cyclicGapBregman n x y := by
  have hd := (hasDerivAt_cyclicGapPotential hn hx).add (Real.hasDerivAt_log hx.1.ne')
  have he := convex_supporting_line (convexOn_cyclicGapPotential_add_log hn) hx hy hd
  have ht : (cyclicGapPotentialDeriv n x + x⁻¹) * (y - x) =
      cyclicGapPotentialDeriv n x * (y - x) + y / x - 1 := by
    field_simp [hx.1.ne']
    ring
  rw [ht] at he
  dsimp [gapRatioCost, cyclicGapBregman]
  rw [Real.log_div hy.1.ne' hx.1.ne']
  linarith

theorem gapRatioCost_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gapRatioCost t := by
  exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht)

/-- Every scalar cyclic-gap Bregman term is nonnegative. -/
theorem cyclicGapBregman_nonneg {n x y : ℝ} (hn : 0 < n)
    (hx : x ∈ Ioo 0 n) (hy : y ∈ Ioo 0 n) :
    0 ≤ cyclicGapBregman n x y :=
  (gapRatioCost_nonneg (div_pos hy.1 hx.1)).trans
    (gapRatioCost_le_cyclicGapBregman hn hx hy)

/-- The sum of `k` consecutive cyclic gaps starting at `i`. -/
def cyclicGapSum {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), x (i + j)

private theorem sum_cyclic_shift {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, x (i + j)) = ∑ j, x j := Equiv.sum_comp (Equiv.addLeft i) x

@[simp] theorem cyclicGapSum_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    cyclicGapSum x i 1 = x i := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < 1) = {0} := by
    ext j
    simp [Fin.val_eq_zero_iff]
  rw [cyclicGapSum, he, Finset.sum_singleton, add_zero]

theorem cyclicGapSum_full {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    cyclicGapSum x i n = ∑ j, x j := by
  rw [cyclicGapSum, Finset.filter_true_of_mem (fun j hj => j.isLt)]
  exact Equiv.sum_comp (Equiv.addLeft i) x

theorem cyclicGapSum_sub {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    cyclicGapSum (fun j => y j-x j) i k = cyclicGapSum y i k - cyclicGapSum x i k := by
  unfold cyclicGapSum
  rw [Finset.sum_sub_distrib]

/-- A complementary arc starting immediately after a gap sums to the total
length minus that gap. -/
theorem cyclicGapSum_complement {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    cyclicGapSum x (i + 1) (n - 1) = (∑ j, x j) - x i := by
  have hn : 0 < n := NeZero.pos n
  have hlast : n - 1 < n := by omega
  let q : Fin n := ⟨n - 1, hlast⟩
  have hfilter : Finset.univ.filter (fun j : Fin n => j.val < n - 1) = Finset.univ.erase q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have he : j ≠ q ↔ j.val ≠ n - 1 := by simp only [ne_eq, Fin.ext_iff, q]
    rw [he]
    omega
  have hqcast : q = Nat.cast (R := Fin n) (n - 1) := (Fin.natCast_eq_mk hlast).symm
  have hstep : (1 : Fin n)+q = 0 := by
    rw [hqcast]
    have he := congrArg (fun m : ℕ => Nat.cast (R := Fin n) m) (show 1 + (n - 1) = n by omega)
    simpa only [Nat.cast_add, Nat.cast_one, Fin.natCast_self] using he
  have he := Finset.sum_erase_add Finset.univ (fun j : Fin n => x ((i + 1)+j)) (Finset.mem_univ q)
  rw [← hfilter] at he
  change cyclicGapSum x (i + 1) (n - 1) + x ((i + 1)+q) = ∑ j, x ((i + 1)+j) at he
  rw [add_assoc, hstep, add_zero, sum_cyclic_shift x (i + 1)] at he
  linarith

/-- Every proper nonempty consecutive gap sum lies in the open periodic cell. -/
theorem cyclicGapSum_mem_Ioo {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (htotal : ∑ i, x i = (n : ℝ))
    (i : Fin n) {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    cyclicGapSum x i k ∈ Ioo 0 (n : ℝ) := by
  constructor
  · apply Finset.sum_pos (fun j hj => hx (i + j))
    refine ⟨0, ?_⟩
    simp [hk]
  · have he : cyclicGapSum x i k < ∑ j : Fin n, x (i + j) := by
      rw [cyclicGapSum, Finset.sum_filter]
      apply Finset.sum_lt_sum
      · intro j hj
        split_ifs
        · rfl
        · exact (hx (i + j)).le
      · refine ⟨⟨k,hkn⟩, Finset.mem_univ _, ?_⟩
        simp only [lt_self_iff_false, ite_false]
        exact hx _
    rw [sum_cyclic_shift x i, htotal] at he
    exact he

/-- The cyclic gap energy in equation (69), with both orientations counted. -/
def cyclicGapEnergy {n : ℕ} [NeZero n] (β : ℝ) (x : Fin n → ℝ) : ℝ :=
  (β / 2) * ∑ i, ∑ k ∈ Finset.Icc 1 (n - 1),
    cyclicGapPotential n (cyclicGapSum x i k)

/-- The explicit directional first-order term of the cyclic energy. -/
def cyclicGapEnergyDirectional {n : ℕ} [NeZero n] (β : ℝ)
    (x h : Fin n → ℝ) : ℝ :=
  (β / 2) * ∑ i, ∑ k ∈ Finset.Icc 1 (n - 1),
    cyclicGapPotentialDeriv n (cyclicGapSum x i k) * cyclicGapSum h i k

def cyclicGapEnergyBregman {n : ℕ} [NeZero n] (β : ℝ) (x y : Fin n → ℝ) : ℝ :=
  cyclicGapEnergy β y - cyclicGapEnergy β x -
    cyclicGapEnergyDirectional β x (fun i => y i - x i)

theorem cyclicGapEnergyBregman_eq_sum {n : ℕ} [NeZero n] (β : ℝ)
    (x y : Fin n → ℝ) :
    cyclicGapEnergyBregman β x y = (β / 2) * ∑ i, ∑ k ∈ Finset.Icc 1 (n - 1),
      cyclicGapBregman n (cyclicGapSum x i k) (cyclicGapSum y i k) := by
  simp only [cyclicGapEnergyBregman, cyclicGapEnergy, cyclicGapEnergyDirectional,
    cyclicGapBregman, cyclicGapSum_sub, Finset.sum_sub_distrib]
  ring

theorem cyclicGapSum_line {n : ℕ} [NeZero n] (x h : Fin n → ℝ)
    (i : Fin n) (k : ℕ) (t : ℝ) :
    cyclicGapSum (fun j => x j + t * h j) i k = cyclicGapSum x i k + t * cyclicGapSum h i k := by
  unfold cyclicGapSum
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The first-order term used above is the actual derivative along every
coordinate direction through a positive cyclic gap vector. -/
theorem hasDerivAt_cyclicGapEnergy_line {n : ℕ} [NeZero n] (β : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (htx : ∑ i, x i = (n : ℝ))
    (h : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => cyclicGapEnergy β (fun i => x i + t * h i))
      (cyclicGapEnergyDirectional β x h) 0 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hd (i : Fin n) (k : ℕ) (hk : k ∈ Finset.Icc 1 (n - 1)) :
      HasDerivAt (fun t : ℝ => cyclicGapPotential n (cyclicGapSum x i k + t * cyclicGapSum h i k))
        (cyclicGapPotentialDeriv n (cyclicGapSum x i k) * cyclicGapSum h i k) 0 := by
    have hk' := Finset.mem_Icc.mp hk
    have hmem := cyclicGapSum_mem_Ioo hx htx i (by omega : 0 < k) (by omega : k < n)
    have hl : HasDerivAt (fun t : ℝ => cyclicGapSum x i k + t * cyclicGapSum h i k)
        (cyclicGapSum h i k) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (cyclicGapSum x i k)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (cyclicGapSum h i k)) using 1
      · ext t
        simp only [Pi.add_apply, id_eq]
      · simp
    have hg : HasDerivAt (cyclicGapPotential n) (cyclicGapPotentialDeriv n (cyclicGapSum x i k))
        (cyclicGapSum x i k + (0 : ℝ) * cyclicGapSum h i k) := by
      simpa only [zero_mul, add_zero] using hasDerivAt_cyclicGapPotential hnR hmem
    have he : HasDerivAt ((cyclicGapPotential n) ∘
        (fun t : ℝ => cyclicGapSum x i k + t * cyclicGapSum h i k))
        (cyclicGapPotentialDeriv n (cyclicGapSum x i k) * cyclicGapSum h i k) 0 :=
      hg.comp 0 hl
    simpa only [Function.comp_def] using he
  have hs := (HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    HasDerivAt.fun_sum (fun k hk => hd i k hk))).const_mul (β / 2)
  simpa only [cyclicGapEnergy, cyclicGapEnergyDirectional, cyclicGapSum_line] using hs

/-- The finite cyclic sum bound used in Lemma 8.3. The two complementary
orientations yield the full coefficient `β` on nearest-neighbor ratio costs. -/
theorem cyclicGapEnergyBregman_ge_sum_gapRatioCost {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 ≤ β) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (htx : ∑ i, x i = (n : ℝ)) (hty : ∑ i, y i = (n : ℝ)) :
    β * ∑ i, gapRatioCost (y i / x i) ≤ cyclicGapEnergyBregman β x y := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let B : Fin n → ℕ → ℝ := fun i k =>
    cyclicGapBregman n (cyclicGapSum x i k) (cyclicGapSum y i k)
  have hB (i : Fin n) (k : ℕ) (hk : k ∈ Finset.Icc 1 (n - 1)) : 0 ≤ B i k := by
    have hk' := Finset.mem_Icc.mp hk
    exact cyclicGapBregman_nonneg hnR
      (cyclicGapSum_mem_Ioo hx htx i (by omega) (by omega))
      (cyclicGapSum_mem_Ioo hy hty i (by omega) (by omega))
  have hc (i : Fin n) : B (i + 1) (n - 1) = B i 1 := by
    dsimp [B]
    rw [cyclicGapSum_complement, cyclicGapSum_complement, htx, hty,
      cyclicGapBregman_reflect hnR, cyclicGapSum_one, cyclicGapSum_one]
  have hl : (∑ i, B i (n - 1)) = ∑ i, B i 1 := by
    calc
      _ = ∑ i, B (i + 1) (n - 1) :=
        (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i => B i (n - 1))).symm
      _ = _ := Finset.sum_congr rfl (fun i hi => hc i)
  have hp (i : Fin n) : B i 1 + B i (n - 1) ≤ ∑ k ∈ Finset.Icc 1 (n - 1), B i k := by
    rw [← Finset.sum_pair (show (1 : ℕ) ≠ n - 1 by omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
    · intro k hk hnot
      exact hB i k hk
  have hpSum : 2 * (∑ i, B i 1) ≤ ∑ i, ∑ k ∈ Finset.Icc 1 (n - 1), B i k := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hp i)
    rw [Finset.sum_add_distrib, hl] at he
    linarith
  have hcost : (∑ i, gapRatioCost (y i / x i)) ≤ ∑ i, B i 1 := by
    apply Finset.sum_le_sum
    intro i hi
    have he := gapRatioCost_le_cyclicGapBregman hnR
      (cyclicGapSum_mem_Ioo hx htx i (k := 1) (by omega) (by omega))
      (cyclicGapSum_mem_Ioo hy hty i (k := 1) (by omega) (by omega))
    simpa only [cyclicGapSum_one, B] using he
  rw [cyclicGapEnergyBregman_eq_sum]
  calc
    _ ≤ β * ∑ i, B i 1 := mul_le_mul_of_nonneg_left hcost hβ
    _ = (β / 2) * (2 * (∑ i, B i 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpSum (by positivity)

/-- Equation (76) stated using Lean's derivative operator. -/
theorem gapRatioCost_le_cyclicGapPotential_remainder {n x y : ℝ} (hn : 0 < n)
    (hx : x ∈ Ioo 0 n) (hy : y ∈ Ioo 0 n) :
    gapRatioCost (y / x) ≤ cyclicGapPotential n y - cyclicGapPotential n x -
      deriv (cyclicGapPotential n) x * (y - x) := by
  rw [deriv_cyclicGapPotential hn hx]
  exact gapRatioCost_le_cyclicGapBregman hn hx hy

/-- The finite cyclic transport cost with its actual directional derivative. -/
theorem cyclicGapEnergy_remainder_ge_sum_gapRatioCost {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 ≤ β) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (htx : ∑ i, x i = (n : ℝ)) (hty : ∑ i, y i = (n : ℝ)) :
    β * ∑ i, gapRatioCost (y i / x i) ≤
      cyclicGapEnergy β y - cyclicGapEnergy β x -
        deriv (fun t : ℝ => cyclicGapEnergy β (fun i => x i + t * (y i - x i))) 0 := by
  rw [(hasDerivAt_cyclicGapEnergy_line β hx htx (fun i => y i - x i)).deriv]
  exact cyclicGapEnergyBregman_ge_sum_gapRatioCost hn hβ hx hy htx hty

end
end SineBetaDLR
end
