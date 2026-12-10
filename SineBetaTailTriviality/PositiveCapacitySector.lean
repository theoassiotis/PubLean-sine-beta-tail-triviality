module

public import SineBetaTailTriviality.CanonicalPairRepulsion

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators Classical ENNReal Topology

namespace SineBetaTailTriviality
open SineBetaDLR
noncomputable section

/-- Mean count greater than one forces a positive fixed sector with at least two particles. -/
theorem exists_positive_count_sector_ge_two_of_unitIntensity {P : PointProcess}
    (hI : UnitIntensity P) (W : BoundedRegion) (hW : 1 < volume W.carrier) :
    ∃ n : ℕ, 2 ≤ n ∧ 0 < (P : Measure Configuration) {γ | γ.count W.carrier = n} := by
  by_contra! h
  have hNull : (P : Measure Configuration) {γ | 2 ≤ γ.count W.carrier} = 0 := by
    have hSet : {γ : Configuration | 2 ≤ γ.count W.carrier} =
        ⋃ n : ℕ, ⋃ (_ : 2 ≤ n), {γ : Configuration | γ.count W.carrier = n} := by
      ext γ
      simp
    rw [hSet]
    apply measure_iUnion_null
    intro n
    apply measure_iUnion_null
    intro hn
    exact le_antisymm (h n hn) bot_le
  have hSmall : ∀ᵐ γ ∂(P : Measure Configuration), γ.count W.carrier ≤ 1 := by
    rw [ae_iff]
    convert hNull using 1
    congr 1
    ext γ
    simp only [mem_ofPred_eq]
    omega
  have hIntegral : (∫⁻ γ, γ.measure W.carrier ∂(P : Measure Configuration)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Configuration, (1 : ℝ≥0∞) ∂(P : Measure Configuration) := by
        apply lintegral_mono_ae
        filter_upwards [hSmall] with γ hγ
        rw [γ.measure_eq_count W.measurable W.bounded]
        exact_mod_cast hγ
      _ = 1 := by simp
  rw [hI W.carrier W.measurable W.bounded] at hIntegral
  exact (not_le_of_gt hW) hIntegral

theorem exists_positive_exterior_count_sector_ge_two {P : PointProcess}
    (hI : UnitIntensity P) (hRigid : NumberRigid P) (W : BoundedRegion)
    (hW : 1 < volume W.carrier) :
    ∃ (N : Configuration → ℕ) (_hN : Measurable N) (n : ℕ), 2 ≤ n ∧
      (∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
      0 < ((P : Measure Configuration).map W.exterior) {ξ | N ξ = n} := by
  obtain ⟨N, hN, hc⟩ := hRigid.exists_measurable_exterior_count W.measurable W.bounded
  obtain ⟨n, hn, hPos⟩ := exists_positive_count_sector_ge_two_of_unitIntensity hI W hW
  refine ⟨N, hN, n, hn, hc.symm, ?_⟩
  have hExt : Measurable W.exterior := Configuration.measurable_restrict W.measurable.compl
  rw [Measure.map_apply hExt (measurableSet_eq_fun hN measurable_const)]
  have hEq : {γ : Configuration | N (W.exterior γ) = n} =ᵐ[(P : Measure Configuration)]
      {γ | γ.count W.carrier = n} := by
    filter_upwards [hc] with γ hγ
    exact congrArg (fun m : ℕ => m = n) hγ.symm
  exact (measure_congr hEq).symm ▸ hPos

/-- Countable dense tests select a measurable positive-measure set with a common lower bound. -/
theorem exists_positive_measure_uniform_lower_bound
    {Y X : Type*} [MeasurableSpace Y] [TopologicalSpace X] [SecondCountableTopology X]
    (μ : Measure Y) (G : Set Y) (hG : MeasurableSet G) (hGPos : 0 < μ G)
    (K : Set X) (hK : IsCompact K) (hne : K.Nonempty) (F : Y → X → ℝ)
    (hMeas : ∀ x ∈ K, Measurable (fun y => F y x))
    (hCont : ∀ y ∈ G, ContinuousOn (F y) K)
    (hPos : ∀ y ∈ G, ∀ x ∈ K, 0 < F y x) :
    ∃ (S : Set Y) (c : ℝ), MeasurableSet S ∧ S ⊆ G ∧ 0 < μ S ∧ 0 < c ∧
      ∀ y ∈ S, ∀ x ∈ K, c ≤ F y x := by
  let : Nonempty K := hne.to_subtype
  let q : ℕ → K := denseSeq K
  have hDense : DenseRange q := denseRange_denseSeq K
  let c := fun k : ℕ => 1 / ((k : ℝ) + 1)
  let A := fun k : ℕ => G ∩ ⋂ j : ℕ, {y | c k ≤ F y (q j)}
  have hAMeas (k : ℕ) : MeasurableSet (A k) := hG.inter (MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (hMeas (q j) (q j).property))
  have hCover : G ⊆ ⋃ k : ℕ, A k := by
    intro y hy
    obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hne (hCont y hy)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hPos y hy x hx)
    apply mem_iUnion.mpr
    refine ⟨k, hy, mem_iInter.mpr (fun j => ?_)⟩
    exact hk.le.trans (hMin (q j).property)
  have hSome : ∃ k : ℕ, 0 < μ (A k) := by
    by_contra! hNull
    have hz : μ (⋃ k : ℕ, A k) = 0 := measure_iUnion_null
      (fun k => le_antisymm (hNull k) bot_le)
    exact hGPos.ne' (le_antisymm ((measure_mono hCover).trans_eq hz) bot_le)
  obtain ⟨k, hk⟩ := hSome
  refine ⟨A k, c k, hAMeas k, inter_subset_left, hk, by dsimp [c]; positivity, ?_⟩
  intro y hy x hx
  have hCy : Continuous (fun z : K => F y z) :=
    continuousOn_iff_continuous_domRestrict.mp (hCont y hy.1)
  have hClosed : IsClosed {z : K | c k ≤ F y z} := isClosed_le continuous_const hCy
  have hOnDense : range q ⊆ {z : K | c k ≤ F y z} := by
    rintro _ ⟨j, rfl⟩
    exact mem_iInter.mp hy.2 j
  have hAll := closure_minimal hOnDense hClosed
  rw [hDense.closure_range] at hAll
  exact hAll (mem_univ ⟨x, hx⟩)

theorem exteriorUniformSet_const_count_iff (Λ : Window) (r : ℕ → Configuration)
    (N : Configuration → ℕ) (ξ : Configuration) (n : ℕ) (hCount : N ξ = n) :
    ξ ∈ exteriorUniformSet Λ r N ↔ ξ ∈ exteriorUniformSet Λ r (fun _ => n) := by
  simp only [exteriorUniformSet, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq,
    exteriorPotentialCutoff, hCount]

theorem measurable_fixed_rank_canonicalSectorFactor (β : ℝ) (Λ : Window)
    (r : ℕ → Configuration) (n : ℕ) (x : Fin n → ℝ) :
    Measurable (fun ξ => canonicalSectorContinuousFactor β Λ r (fun _ => n) ξ x) := by
  have hZ := (measurable_exteriorPartition β Λ r (n := fun _ => n) measurable_const).ennreal_toReal
  have hG := (Measurable.of_uncurry_right (f := exteriorPotential Λ r (fun _ => n))
    (measurable_exteriorPotential Λ r measurable_const) (y := Configuration.ofTuple x)).ereal_toReal
  unfold canonicalSectorContinuousFactor
  exact (hZ.inv.mul measurable_const).mul (Real.measurable_exp.comp (hG.const_mul (-β)))

theorem exists_positive_sector_uniform_pair_lower_bound {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hRigid : NumberRigid P) (hI : UnitIntensity P)
    (W : BoundedRegion) (hW : 1 < volume W.carrier) (hCompact : IsCompact W.carrier) :
    ∃ (N : Configuration → ℕ) (_hN : Measurable N) (n : ℕ) (r : ℕ → Configuration),
      2 ≤ n ∧ (∀ k, r k ∈ Configuration.fibre W.carrier k) ∧
      (∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
      ∀ (i j : Fin n), i < j → ∀ K : Set (Fin n → ℝ), IsCompact K → K.Nonempty →
        (∀ x ∈ K, ∀ k, x k ∈ W.carrier) → (∀ x ∈ K, PairSeparatedExcept i j x) →
        ∃ (S : Set Configuration) (c : ℝ), MeasurableSet S ∧
          S ⊆ {ξ | N ξ = n} ∧ S ⊆ exteriorUniformSet (W.toWindow (zero_lt_one.trans hW)) r (fun _ => n) ∧
          0 < ((P : Measure Configuration).map W.exterior) S ∧ 0 < c ∧
          ∀ ξ ∈ S, ∀ x ∈ K,
            c * |x i - x j| ^ β ≤
              canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => n) ξ x := by
  let hWPos := zero_lt_one.trans hW
  let Λ := W.toWindow hWPos
  let μ := (P : Measure Configuration).map W.exterior
  obtain ⟨N, hN, n, hn, hc, hLevelPos⟩ := exists_positive_exterior_count_sector_ge_two hI hRigid W hW
  obtain ⟨r, hr⟩ := exists_simple_fibre_reference Λ
  have hGood := hP.ae_mem_exteriorUniformSet Λ hCompact (fun k => (hr k).1) hN hc
  change ∀ᵐ ξ ∂μ, ξ ∈ exteriorUniformSet Λ r N at hGood
  let G := {ξ | N ξ = n} ∩ exteriorUniformSet Λ r (fun _ => n)
  have hGMeas : MeasurableSet G := (measurableSet_eq_fun hN measurable_const).inter
    (measurableSet_exteriorUniformSet Λ r measurable_const)
  have hGEq : G =ᵐ[μ] {ξ | N ξ = n} := by
    filter_upwards [hGood] with ξ hξ
    by_cases hNn : N ξ = n
    · have hξ' := (exteriorUniformSet_const_count_iff Λ r N ξ n hNn).mp hξ
      simp [G, hNn, hξ']
    · simp [G, hNn]
  have hGPos : 0 < μ G := (measure_congr hGEq).symm ▸ hLevelPos
  refine ⟨N, hN, n, r, hn, (fun k => (hr k).1), hc, ?_⟩
  intro i j hij K hK hne hInside hSeparated
  let F := fun ξ x => otherPairVandermonde β i j x * canonicalSectorContinuousFactor β Λ r (fun _ => n) ξ x
  have hFMeas (x : Fin n → ℝ) (_hx : x ∈ K) : Measurable (fun ξ => F ξ x) :=
    (measurable_fixed_rank_canonicalSectorFactor β Λ r n x).const_mul _
  have hFCont (ξ : Configuration) (hξ : ξ ∈ G) : ContinuousOn (F ξ) K :=
    (((continuous_otherPairVandermonde hP.1 i j).continuousOn).mul
      (continuousOn_canonicalSectorContinuousFactor β Λ hCompact r (fun _ => n) ξ (hr n).1 hξ.2)).mono hInside
  have hFPos (ξ : Configuration) (hξ : ξ ∈ G) (x : Fin n → ℝ) (hx : x ∈ K) : 0 < F ξ x :=
    mul_pos (otherPairVandermonde_pos β i j x (hSeparated x hx))
      (canonicalSectorContinuousFactor_pos hP.1 Λ hCompact r measurable_const ξ (hr n).1 hξ.2 x)
  obtain ⟨S, c, hS, hSG, hSPos, hcPos, hLower⟩ :=
    exists_positive_measure_uniform_lower_bound μ G hGMeas hGPos K hK hne F hFMeas hFCont hFPos
  refine ⟨S, c, hS, hSG.trans inter_subset_left, hSG.trans inter_subset_right, hSPos, hcPos, ?_⟩
  intro ξ hξ x hx
  calc
    c * |x i - x j| ^ β ≤ F ξ x * |x i - x j| ^ β :=
      mul_le_mul_of_nonneg_right (hLower ξ hξ x hx) (Real.rpow_nonneg (abs_nonneg _) β)
    _ = _ := by rw [canonicalLabelledSectorDensity_extract_pair β Λ r (fun _ => n) ξ i j hij x]; ring

/-- A compact full-dimensional parameter box for a selected collision pair. -/
def collisionTubeScale (a b : ℝ) (m : ℕ) : ℝ := (b - a) / (2 * (m : ℝ) + 8)

def collisionTubeTuple (m : ℕ) (z t : ℝ) (u : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases z (Fin.cases (z + t) u)

def collisionTubeLower (a d : ℝ) {m : ℕ} (k : Fin (m + 2)) : ℝ :=
  if k.val < 2 then a + d else a + (2 * (k.val : ℝ)) * d

def collisionTubeUpper (a d : ℝ) {m : ℕ} (k : Fin (m + 2)) : ℝ :=
  if k.val < 2 then a + 3 * d else a + (2 * (k.val : ℝ) + 1) * d

def collisionTubeParameters (a b : ℝ) (m : ℕ) : Set ((ℝ × ℝ) × (Fin m → ℝ)) :=
  let d := collisionTubeScale a b m
  (Icc (a + d) (a + 2 * d) ×ˢ Icc 0 d) ×ˢ
    {u | ∀ k : Fin m, u k ∈ Icc (a + (2 * (k.val : ℝ) + 4) * d)
      (a + (2 * (k.val : ℝ) + 5) * d)}

def collisionTube (a b : ℝ) (m : ℕ) : Set (Fin (m + 2) → ℝ) :=
  (fun p : (ℝ × ℝ) × (Fin m → ℝ) => collisionTubeTuple m p.1.1 p.1.2 p.2) ''
    collisionTubeParameters a b m

theorem collisionTubeScale_pos {a b : ℝ} (hab : a < b) (m : ℕ) : 0 < collisionTubeScale a b m :=
  div_pos (sub_pos.mpr hab) (by positivity)

theorem continuous_collisionTubeTuple (m : ℕ) : Continuous
    (fun p : (ℝ × ℝ) × (Fin m → ℝ) => collisionTubeTuple m p.1.1 p.1.2 p.2) := by
  apply continuous_pi
  intro k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · exact continuous_fst.fst
  · exact continuous_fst.fst.add continuous_fst.snd
  · exact (continuous_apply k).comp continuous_snd

theorem isCompact_collisionTubeParameters (a b : ℝ) (m : ℕ) :
    IsCompact (collisionTubeParameters a b m) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_pi_infinite (fun _ => isCompact_Icc))

theorem collisionTubeParameters_nonempty {a b : ℝ} (hab : a < b) (m : ℕ) :
    (collisionTubeParameters a b m).Nonempty := by
  let d := collisionTubeScale a b m
  have hd : 0 < d := collisionTubeScale_pos hab m
  refine ⟨((a + d, 0), fun k : Fin m => a + (2 * (k.val : ℝ) + 4) * d), ?_⟩
  refine ⟨⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hd.le⟩⟩, ?_⟩
  intro k
  exact ⟨le_rfl, by linarith⟩

theorem isCompact_collisionTube (a b : ℝ) (m : ℕ) : IsCompact (collisionTube a b m) :=
  (isCompact_collisionTubeParameters a b m).image (continuous_collisionTubeTuple m)

theorem collisionTube_nonempty {a b : ℝ} (hab : a < b) (m : ℕ) :
    (collisionTube a b m).Nonempty :=
  (collisionTubeParameters_nonempty hab m).image _

theorem collisionTubeTuple_bounds {a d : ℝ} (hd : 0 < d) (m : ℕ) (z t : ℝ) (u : Fin m → ℝ)
    (hz : z ∈ Icc (a + d) (a + 2 * d)) (ht : t ∈ Icc 0 d)
    (hu : ∀ k : Fin m, u k ∈ Icc (a + (2 * (k.val : ℝ) + 4) * d)
      (a + (2 * (k.val : ℝ) + 5) * d)) (k : Fin (m + 2)) :
    collisionTubeLower a d k ≤ collisionTubeTuple m z t u k ∧
      collisionTubeTuple m z t u k ≤ collisionTubeUpper a d k := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · simp only [collisionTubeLower, collisionTubeUpper, collisionTubeTuple, Fin.val_zero,
      show (0 : ℕ) < 2 by decide, ite_true, Fin.cases_zero]
    exact ⟨hz.1, by linarith [hz.2]⟩
  · simp only [collisionTubeLower, collisionTubeUpper, collisionTubeTuple, Fin.val_succ, Fin.val_zero,
      show (0 + 1 : ℕ) < 2 by decide, ite_true, Fin.cases_succ, Fin.cases_zero]
    exact ⟨by linarith [hz.1, ht.1], by linarith [hz.2, ht.2]⟩
  · have hk : ¬(k.val + 1 + 1 < 2) := by omega
    simp only [collisionTubeLower, collisionTubeUpper, collisionTubeTuple, Fin.val_succ,
      hk, ite_false, Fin.cases_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith [(hu k).1, (hu k).2]

theorem collisionTube_bounds {a b : ℝ} (hab : a < b) (m : ℕ)
    (x : Fin (m + 2) → ℝ) (hx : x ∈ collisionTube a b m) (k : Fin (m + 2)) :
    collisionTubeLower a (collisionTubeScale a b m) k ≤ x k ∧
      x k ≤ collisionTubeUpper a (collisionTubeScale a b m) k := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact collisionTubeTuple_bounds (collisionTubeScale_pos hab m) m p.1.1 p.1.2 p.2 hp.1.1 hp.1.2 hp.2 k

theorem collisionTube_inside {a b : ℝ} (hab : a < b) (m : ℕ)
    (x : Fin (m + 2) → ℝ) (hx : x ∈ collisionTube a b m) (k : Fin (m + 2)) : x k ∈ Ioo a b := by
  let d := collisionTubeScale a b m
  have hd : 0 < d := collisionTubeScale_pos hab m
  have hScale : (2 * (m : ℝ) + 8) * d = b - a :=
    mul_div_cancel₀ _ (by positivity : 2 * (m : ℝ) + 8 ≠ 0)
  have hBound := collisionTube_bounds hab m x hx k
  change collisionTubeLower a d k ≤ x k ∧ x k ≤ collisionTubeUpper a d k at hBound
  by_cases hk : k.val < 2
  · simp only [collisionTubeLower, collisionTubeUpper, hk, ite_true] at hBound
    have hCoeff : (3 : ℝ) < 2 * (m : ℝ) + 8 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hGap := mul_lt_mul_of_pos_right hCoeff hd
    constructor <;> linarith [hBound.1, hBound.2]
  · simp only [collisionTubeLower, collisionTubeUpper, hk, ite_false] at hBound
    have hkR : (k.val : ℝ) < (m : ℝ) + 2 := by exact_mod_cast k.isLt
    have hk2 : (2 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (by omega : 2 ≤ k.val)
    have hGap := mul_lt_mul_of_pos_right (show 2 * (k.val : ℝ) + 1 < 2 * (m : ℝ) + 8 by linarith) hd
    have hLow := mul_pos (show 0 < 2 * (k.val : ℝ) by linarith) hd
    constructor <;> linarith [hBound.1, hBound.2]

theorem collisionTube_pairSeparated {a b : ℝ} (hab : a < b) (m : ℕ)
    (x : Fin (m + 2) → ℝ) (hx : x ∈ collisionTube a b m) :
    PairSeparatedExcept (0 : Fin (m + 2)) (1 : Fin (m + 2)) x := by
  let d := collisionTubeScale a b m
  have hd : 0 < d := collisionTubeScale_pos hab m
  intro i j hij hExcept
  have hi := collisionTube_bounds hab m x hx i
  have hj := collisionTube_bounds hab m x hx j
  change collisionTubeLower a d i ≤ x i ∧ x i ≤ collisionTubeUpper a d i at hi
  change collisionTubeLower a d j ≤ x j ∧ x j ≤ collisionTubeUpper a d j at hj
  by_cases hj2 : j.val < 2
  · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; have hval : i.val < j.val := hij; omega)
    have hj1 : j = 1 := Fin.ext (by simp only [Fin.val_one]; have hval : i.val < j.val := hij; omega)
    simp [hi0, hj1] at hExcept
  · simp only [collisionTubeLower, collisionTubeUpper, hj2, ite_false] at hj
    by_cases hi2 : i.val < 2
    · simp only [collisionTubeLower, collisionTubeUpper, hi2, ite_true] at hi
      have hCoeff : (3 : ℝ) < 2 * (j.val : ℝ) := by exact_mod_cast (by omega : 3 < 2 * j.val)
      have hGap := mul_lt_mul_of_pos_right hCoeff hd
      exact ne_of_lt (by linarith [hi.2, hj.1])
    · simp only [collisionTubeLower, collisionTubeUpper, hi2, ite_false] at hi
      have hNat : 2 * i.val + 1 < 2 * j.val := by have := hij; simp only [Fin.lt_def] at this; omega
      have hCoeff : 2 * (i.val : ℝ) + 1 < 2 * (j.val : ℝ) := by exact_mod_cast hNat
      have hGap := mul_lt_mul_of_pos_right hCoeff hd
      exact ne_of_lt (by linarith [hi.2, hj.1])

theorem exteriorGibbsKernel_count_congr (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {N : Configuration → ℕ} (hN : Measurable N) (ξ : Configuration) (n : ℕ) (hCount : N ξ = n) :
    exteriorGibbsKernel β Λ r hN ξ = exteriorGibbsKernel β Λ r (n := fun _ => n) measurable_const ξ := by
  have hPotential (η : Configuration) : exteriorPotential Λ r N ξ η =
      exteriorPotential Λ r (fun _ => n) ξ η := by
    simp only [exteriorPotential, exteriorPotentialCutoff, hCount]
  have hWeight : exteriorWeight β Λ r N ξ = exteriorWeight β Λ r (fun _ => n) ξ := by
    funext η
    unfold exteriorWeight
    simp only [hPotential]
  have hPartition : exteriorPartition β Λ r N ξ = exteriorPartition β Λ r (fun _ => n) ξ := by
    unfold exteriorPartition
    rw [hWeight, hCount]
  change exteriorGibbsMeasure β Λ r N ξ = exteriorGibbsMeasure β Λ r (fun _ => n) ξ
  unfold exteriorGibbsMeasure
  rw [hPartition, hCount, hWeight]

theorem exists_positive_exterior_collisionTube_lower_bound {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hRigid : NumberRigid P) (hI : UnitIntensity P)
    (W : BoundedRegion) (hW : 1 < volume W.carrier) (hCompact : IsCompact W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) :
    ∃ (N : Configuration → ℕ) (hN : Measurable N) (m : ℕ) (r : ℕ → Configuration)
      (S : Set Configuration) (c : ℝ),
      (∀ k, r k ∈ Configuration.fibre W.carrier k) ∧
      (∀ᵐ γ ∂(P : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
      MeasurableSet S ∧ S ⊆ {ξ | N ξ = m + 2} ∧
      0 < ((P : Measure Configuration).map W.exterior) S ∧ 0 < c ∧
      ∀ ξ ∈ S,
        exteriorGibbsKernel β (W.toWindow (zero_lt_one.trans hW)) r hN ξ =
          ((labelledInteriorVolume W (m + 2)).withDensity (fun x => ENNReal.ofReal
            (canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => m + 2) ξ x))).map
              Configuration.ofTuple ∧
        ∀ x ∈ collisionTube a b m,
          c * |x 0 - x 1| ^ β ≤
            canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => m + 2) ξ x := by
  obtain ⟨N, hN, n, r, hn, hr, hc, hSelect⟩ :=
    exists_positive_sector_uniform_pair_lower_bound hP hRigid hI W hW hCompact
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨S, c, hS, hLevel, hGood, hSPos, hcPos, hLower⟩ :=
    hSelect 0 1 (by simp) (collisionTube a b m) (isCompact_collisionTube a b m)
      (collisionTube_nonempty hab m)
      (fun x hx k => hContain (collisionTube_inside hab m x hx k))
      (fun x hx => collisionTube_pairSeparated hab m x hx)
  refine ⟨N, hN, m, r, S, c, hr, hc, hS, hLevel, hSPos, hcPos, ?_⟩
  intro ξ hξ
  refine ⟨?_, hLower ξ hξ⟩
  rw [exteriorGibbsKernel_count_congr β _ r hN ξ (m + 2) (hLevel hξ)]
  exact exteriorGibbsKernel_eq_labelledSectorDensity_of_mem hP.1 W (zero_lt_one.trans hW) hCompact
    r measurable_const ξ (hr _) (hGood hξ)

/-- The checked Sine-beta fixed-sector input to the subcritical trace estimate.
This statement is a conditional-density lower bound, not a capacity conclusion. -/
theorem sineBetaLaw_positive_capacity_sector_inputs (β : ℝ) (hβ : 0 < β)
    (W : BoundedRegion) (hW : 1 < volume W.carrier) (hCompact : IsCompact W.carrier)
    (a b : ℝ) (hab : a < b) (hContain : Ioo a b ⊆ W.carrier) :
    ∃ (N : Configuration → ℕ) (hN : Measurable N) (m : ℕ) (r : ℕ → Configuration)
      (S : Set Configuration) (c : ℝ),
      (∀ k, r k ∈ Configuration.fibre W.carrier k) ∧
      (∀ᵐ γ ∂(sineBetaLaw β hβ : Measure Configuration), N (W.exterior γ) = γ.count W.carrier) ∧
      MeasurableSet S ∧ S ⊆ {ξ | N ξ = m + 2} ∧
      0 < ((sineBetaLaw β hβ : Measure Configuration).map W.exterior) S ∧ 0 < c ∧
      ∀ ξ ∈ S,
        exteriorGibbsKernel β (W.toWindow (zero_lt_one.trans hW)) r hN ξ =
          ((labelledInteriorVolume W (m + 2)).withDensity (fun x => ENNReal.ofReal
            (canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => m + 2) ξ x))).map
              Configuration.ofTuple ∧
        ∀ x ∈ collisionTube a b m,
          c * |x 0 - x 1| ^ β ≤
            canonicalLabelledSectorDensity β (W.toWindow (zero_lt_one.trans hW)) r (fun _ => m + 2) ξ x :=
  exists_positive_exterior_collisionTube_lower_bound (sineBetaLaw_canonicalDLR β hβ)
    (sineBetaLaw_numberRigid β hβ) ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)
    W hW hCompact a b hab hContain

/-- The remaining coordinates range in nondegenerate disjoint compact intervals. -/
def collisionTubeOtherInterval (a b : ℝ) (m : ℕ) (k : Fin m) : Set ℝ :=
  let d := collisionTubeScale a b m
  Icc (a + (2 * (k.val : ℝ) + 4) * d) (a + (2 * (k.val : ℝ) + 5) * d)

theorem collisionTubeOtherInterval_nonempty {a b : ℝ} (hab : a < b) (m : ℕ) (k : Fin m) :
    (collisionTubeOtherInterval a b m k).Nonempty := by
  have hd := collisionTubeScale_pos hab m
  exact nonempty_Icc.mpr (by linarith)

theorem isCompact_collisionTubeOtherInterval (a b : ℝ) (m : ℕ) (k : Fin m) :
    IsCompact (collisionTubeOtherInterval a b m k) := isCompact_Icc

theorem collisionTubeOtherIntervals_disjoint {a b : ℝ} (hab : a < b) (m : ℕ)
    (k l : Fin m) (hkl : k < l) :
    Disjoint (collisionTubeOtherInterval a b m k) (collisionTubeOtherInterval a b m l) := by
  have hd := collisionTubeScale_pos hab m
  have hNat : 2 * k.val + 5 < 2 * l.val + 4 := by have h : k.val < l.val := hkl; omega
  have hCoeff : 2 * (k.val : ℝ) + 5 < 2 * (l.val : ℝ) + 4 := by exact_mod_cast hNat
  have hGap := mul_lt_mul_of_pos_right hCoeff hd
  apply Set.disjoint_left.mpr
  intro x hxk hxl
  have hk := hxk.2
  have hl := hxl.1
  linarith

theorem collisionTube_chart {a b : ℝ} (m : ℕ) (z t : ℝ) (u : Fin m → ℝ)
    (hz : z ∈ Icc (a + collisionTubeScale a b m) (a + 2 * collisionTubeScale a b m))
    (ht : t ∈ Icc 0 (collisionTubeScale a b m))
    (hu : ∀ k, u k ∈ collisionTubeOtherInterval a b m k) :
    collisionTubeTuple m z t u ∈ collisionTube a b m ∧
      collisionTubeTuple m z t u 0 = z ∧ collisionTubeTuple m z t u 1 = z + t := by
  refine ⟨⟨((z, t), u), ⟨⟨hz, ht⟩, hu⟩, rfl⟩, by simp [collisionTubeTuple], ?_⟩
  rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ by apply Fin.ext; simp]
  rfl

theorem collisionTubeParameters_measure_pos {a b : ℝ} (hab : a < b) (m : ℕ) :
    0 < (((volume : Measure ℝ).prod volume).prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))))
      (collisionTubeParameters a b m) := by
  let d := collisionTubeScale a b m
  have hd : 0 < d := collisionTubeScale_pos hab m
  have hSet : {u : Fin m → ℝ | ∀ k, u k ∈ collisionTubeOtherInterval a b m k} =
      Set.univ.pi (collisionTubeOtherInterval a b m) := by ext u; simp
  change 0 < (((volume : Measure ℝ).prod volume).prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))))
    ((Icc (a + d) (a + 2 * d) ×ˢ Icc 0 d) ×ˢ {u | ∀ k, u k ∈ collisionTubeOtherInterval a b m k})
  rw [Measure.prod_prod, Measure.prod_prod, hSet, Measure.pi_pi]
  have hZ : 0 < (volume : Measure ℝ) (Icc (a + d) (a + 2 * d)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hT : 0 < (volume : Measure ℝ) (Icc 0 d) := by simp [Real.volume_Icc, hd]
  have hOthers : 0 < ∏ k : Fin m, (volume : Measure ℝ) (collisionTubeOtherInterval a b m k) := by
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    apply ne_of_gt
    rw [collisionTubeOtherInterval, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact ENNReal.mul_pos (ENNReal.mul_pos hZ.ne' hT.ne').ne' hOthers.ne'

def capacitySectorClosedInterval (a b : ℝ) : BoundedRegion where
  carrier := Icc a b
  measurable := measurableSet_Icc
  bounded := Metric.isBounded_Icc a b

theorem capacitySectorClosedInterval_volume_gt_one (a b : ℝ) (hLength : 1 < b - a) :
    1 < volume (capacitySectorClosedInterval a b).carrier := by
  change 1 < volume (Icc a b)
  rw [Real.volume_Icc]
  exact ENNReal.one_lt_ofReal.mpr hLength

end
end SineBetaTailTriviality
end
