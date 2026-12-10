module

public import SineBetaMom.BrownianAdaptedIntegralBoundedMul

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Uniformly subdivide each cell of any deterministic partition. -/
def brownianAdaptedSubdivision (σ : ℕ → ℝ) (r j : ℕ) : ℝ :=
  phaseEulerUniformGrid (σ (j/r)) (σ (j/r+1)) r (j%r)

theorem brownianAdaptedSubdivision_mul (σ : ℕ → ℝ) {r : ℕ} (hr : 0 < r) (i : ℕ) :
    brownianAdaptedSubdivision σ r (i*r) = σ i := by
  simp [brownianAdaptedSubdivision, Nat.mul_div_cancel _ hr, Nat.mul_mod_right]

theorem brownianAdaptedSubdivision_cell (σ : ℕ → ℝ) {r : ℕ} (hr : 0 < r)
    (i k : ℕ) (hk : k ≤ r) :
    brownianAdaptedSubdivision σ r (i*r+k) = phaseEulerUniformGrid (σ i) (σ (i+1)) r k := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [← Nat.succ_mul, brownianAdaptedSubdivision_mul σ hr,
      phaseEulerUniformGrid_last _ _ hr]
  · have hdiv : (i*r+k)/r=i := by
      rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hk, add_zero]
    have hmod : (i*r+k)%r=k := by simp [Nat.add_mod, Nat.mod_eq_of_lt hk]
    simp only [brownianAdaptedSubdivision, hdiv, hmod]

theorem brownianAdaptedSubdivision_mem_cell {σ : ℕ → ℝ} (hσ : Monotone σ)
    {r : ℕ} (hr : 0 < r) (j : ℕ) :
    brownianAdaptedSubdivision σ r j ∈ Icc (σ (j/r)) (σ (j/r+1)) :=
  phaseEulerUniformGrid_mem_Icc (hσ (Nat.le_succ _)) hr (Nat.mod_lt j hr).le

theorem monotone_brownianAdaptedSubdivision {σ : ℕ → ℝ} (hσ : Monotone σ) (r : ℕ) :
    Monotone (brownianAdaptedSubdivision σ r) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · intro i j _
    simp [brownianAdaptedSubdivision, phaseEulerUniformGrid]
  intro i j hij
  have hq : i/r ≤ j/r := Nat.div_le_div_right hij
  rcases hq.eq_or_lt with hq | hq
  · have hm : i%r ≤ j%r := by
      have h1 := Nat.div_add_mod i r
      have h2 := Nat.div_add_mod j r
      rw [hq] at h1
      omega
    dsimp [brownianAdaptedSubdivision]
    rw [hq]
    exact monotone_phaseEulerUniformGrid (hσ (Nat.le_succ _)) r hm
  · exact (brownianAdaptedSubdivision_mem_cell hσ hr i).2.trans
      ((hσ (Nat.succ_le_of_lt hq)).trans (brownianAdaptedSubdivision_mem_cell hσ hr j).1)

theorem brownianAdaptedSubdivision_step (σ : ℕ → ℝ) {r : ℕ} (hr : 0 < r) (j : ℕ) :
    brownianAdaptedSubdivision σ r (j+1)-brownianAdaptedSubdivision σ r j =
      (σ (j/r+1)-σ (j/r))/(r:ℝ) := by
  have hj : j=(j/r)*r+j%r := by
    simpa only [Nat.mul_comm r (j/r)] using (Nat.div_add_mod j r).symm
  have hj1 : j+1=(j/r)*r+(j%r+1) := by omega
  rw [hj1, brownianAdaptedSubdivision_cell σ hr _ _ (Nat.succ_le_of_lt (Nat.mod_lt j hr))]
  conv_lhs => rhs; rw [hj, brownianAdaptedSubdivision_cell σ hr _ _ (Nat.mod_lt j hr).le]
  exact phaseEulerUniformGrid_step _ _ _ _

theorem tendsto_brownianAdaptedSubdivision_integral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M)
    (σ : ℕ → ℝ) (hσ : Monotone σ) (k : ℕ)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ 0) (σ k))) :
    Tendsto (fun r ↦ eLpNorm (brownianAdaptedPartitionSum P F (brownianAdaptedSubdivision σ r) (k*r) -
      brownianAdaptedUniformIntegral hNoise hF hBound (hσ (Nat.zero_le k)) hCont) 2 P.law)
      atTop (𝓝 0) := by
  apply tendsto_brownianAdaptedPartitionSum_integral hNoise hF hBound (hσ (Nat.zero_le k)) hCont
    (brownianAdaptedSubdivision σ) (fun r ↦ k*r) (monotone_brownianAdaptedSubdivision hσ)
  · intro r hr
    simpa only [Nat.zero_mul] using brownianAdaptedSubdivision_mul σ hr 0
  · intro r hr
    exact brownianAdaptedSubdivision_mul σ hr k
  · intro d hd
    have hStep : Tendsto (fun r : ℕ ↦ (σ k-σ 0)/(r:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hStep.eventually_lt_const hd, eventually_gt_atTop (0:ℕ)] with r hrD hr
    intro j hj
    have hq : j/r < k := (Nat.div_lt_iff_lt_mul hr).mpr hj
    rw [brownianAdaptedSubdivision_step σ hr]
    exact (div_le_div_of_nonneg_right (sub_le_sub (hσ (Nat.succ_le_of_lt hq)) (hσ (Nat.zero_le _)))
      (Nat.cast_nonneg _)).trans_lt hrD

end SineBetaMom

end
