import SparseFockFormal.SparseStackSeededGenerator

/-!
# Dyadic seeded SparseStack at the rounded Nelson--Nguyen scale

The binary finite-field generator naturally produces a stack width
`b = 2^(v-1)`, whereas the paper's canonical integer width `roundedB` need
not be a power of two.  This module closes that interface gap.  If the
dyadic width is at least `roundedB`, the enlarged row count still satisfies
the paper's scale inequalities.  The concrete sparse-Fock band theorem can
therefore be applied directly at the dyadic width, with no analytic
hypothesis.

Choosing the dyadic width below `2 * roundedB` gives the advertised
factor-two row rounding.  The polynomial generator uses degree
`4 * failureOrder d delta` and has exactly
`2^(u * (4 * failureOrder d delta))` seeds.
-/

open scoped Matrix.Norms.L2Operator

namespace SparseFock

namespace SparseStackDyadicSeeded

open ParsevalFrame SparseStackModel SparseStackDistribution
open FiniteLocalMoments PaperParameters MainTheoremAssembly
open ConcreteBandEnvelope SparseIIDCoupling
open ConcreteLadder FiniteHilbert
open SparseStackSeededGenerator

noncomputable section

/-- Enlarging the stack width beyond `roundedB` preserves the complete OSE
failure bound.  This is useful independently of the finite-field generator:
any law whose combined selectors match the iid law through order `4q`
inherits the conclusion at the enlarged width. -/
theorem enlarged_width_ose_failure_le_delta
    {n d b : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hbround : roundedB d (failureOrder d delta) eps ≤ b)
    (F : Frame n d)
    (mu : FiniteLaw
      (RawSample (roundedS (failureOrder d delta) eps) b n))
    (hmatch : MatchesUpTo mu
      (rawSampleLaw (roundedS (failureOrder d delta) eps) b n
        (by
          have hb0 : 2 ≤ roundedB d (failureOrder d delta) eps :=
            two_le_main_roundedB (d := d) (delta := delta) heps0 heps1
          omega))
      (4 * failureOrder d delta)) :
    mu.prob {z | ¬ MatrixTail.IsSparseStackOSE F (toSample z) eps} ≤
      delta := by
  let q := failureOrder d delta
  let s := roundedS q eps
  let beta := betaEnvelope d q (((s * b : ℕ) : ℝ)) (s : ℝ)
  have hq : 0 < q := Nat.zero_lt_of_lt (one_le_failureOrder d delta)
  have hs : 0 < s := by
    simpa [s, q] using
      (roundedS_pos (q := failureOrder d delta) heps0)
  have hbTwo : 2 ≤ b := by
    have hb0 : 2 ≤ roundedB d q eps := by
      simpa [q] using
        (two_le_main_roundedB (d := d) (delta := delta) heps0 heps1)
    have hbround' : roundedB d q eps ≤ b := by simpa [q] using hbround
    omega
  have hb : 1 < b := by omega
  have hm : (0 : ℝ) < ((s * b : ℕ) : ℝ) := by positivity
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hbeta0 : 0 ≤ beta := betaEnvelope_nonneg hm hsR
  have hroundedRows : roundedM d q eps ≤ s * b := by
    rw [roundedM_eq_s_mul_b]
    exact Nat.mul_le_mul_left s (by simpa [q] using hbround)
  have hmLower : M0 d q eps ≤ (((s * b : ℕ) : ℝ)) := by
    calc
      M0 d q eps ≤ (roundedM d q eps : ℝ) := roundedM_lower heps0
      _ ≤ ((s * b : ℕ) : ℝ) := by exact_mod_cast hroundedRows
  have hmScale :
      L ^ 2 * (Dq d q : ℝ) ≤ eps ^ 2 * (((s * b : ℕ) : ℝ)) := by
    have hraw := (div_le_iff₀ (sq_pos_of_pos heps0)).mp
      (by simpa [M0] using hmLower)
    simpa [mul_comm] using hraw
  have hsScale :
      L * ((2 * q + 1 : ℕ) : ℝ) ≤ eps * (s : ℝ) := by
    have hraw := (div_le_iff₀ heps0).mp (roundedS_lower q eps)
    simpa [s, mul_comm] using hraw
  have hbeta : beta ≤ 3 * Cband * eps / L := by
    exact betaEnvelope_le_three_Cband heps0 heps1 hm hsR hmScale hsScale
  have hband : ∀ shift nu, nu ≤ 2 * q →
      ‖normalizedBand (s * b) F b shift *
        gradeProjection (d := d) nu‖ ≤ beta := by
    intro shift nu hnu
    exact concrete_band_bound_le_beta F s b q nu hs hb hnu shift
  have hmatch' : MatchesUpTo mu
      (rawSampleLaw s b n (lt_trans Nat.zero_lt_one hb)) (4 * q) := by
    simpa [q, s] using hmatch
  have htail :=
    SparseStackLimitedIndependence.failure_tail_of_band_bounds
      hs hb F hq hbeta0 hband heps0 mu hmatch'
  have hcB0 : 0 ≤ cB b :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans
      (SparseIIDCoupling.one_le_cB (lt_trans Nat.zero_lt_one hb))
  have hcBStar : cB b ≤ cStar :=
    SparseIIDCoupling.cB_le_cStar (lt_trans Nat.zero_lt_one hb)
  have hcSq : cB b ^ 2 ≤ cStar ^ 2 := by
    nlinarith [cStar_pos]
  have hbase0 : 0 ≤ 3 * cB b ^ 2 * beta / eps := by positivity
  have hbase : 3 * cB b ^ 2 * beta / eps ≤ Cband / 10 := by
    calc
      3 * cB b ^ 2 * beta / eps ≤
          3 * cStar ^ 2 * (3 * Cband * eps / L) / eps := by
        apply (div_le_div_iff_of_pos_right heps0).2
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcSq (by norm_num)) hbeta
          (by positivity) (by positivity)
      _ = Cband / 10 := by
        rw [L]
        field_simp [ne_of_gt cStar_pos, ne_of_gt heps0]
        ring
  have hhalf : 3 * cB b ^ 2 * beta / eps ≤ (1 : ℝ) / 2 :=
    hbase.trans Cband_div_ten_lt_half.le
  have hpow : (3 * cB b ^ 2 * beta / eps) ^ (2 * q) ≤
      ((1 : ℝ) / 2) ^ (2 * q) :=
    pow_le_pow_left₀ hbase0 hhalf _
  have hhalfFour : ((1 : ℝ) / 2) ^ (2 * q) =
      ((1 : ℝ) / 4) ^ q := by
    rw [pow_mul]
    norm_num
  calc
    mu.prob {z | ¬ MatrixTail.IsSparseStackOSE F (toSample z) eps} ≤
        (d : ℝ) * (3 * cB b ^ 2 * beta / eps) ^ (2 * q) := by
      simpa [q, s, beta] using htail
    _ ≤ (d : ℝ) * (((1 : ℝ) / 2) ^ (2 * q)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (d : ℝ) * ((1 : ℝ) / 4) ^ q := by rw [hhalfFour]
    _ ≤ delta := by
      simpa [q] using four_pow_failureOrder_le hd hdelta0 hdelta1

/-- Operator-norm form of `enlarged_width_ose_failure_le_delta`. -/
theorem enlarged_width_operator_norm_failure_le_delta
    {n d b : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hbround : roundedB d (failureOrder d delta) eps ≤ b)
    (F : Frame n d)
    (mu : FiniteLaw
      (RawSample (roundedS (failureOrder d delta) eps) b n))
    (hmatch : MatchesUpTo mu
      (rawSampleLaw (roundedS (failureOrder d delta) eps) b n
        (by
          have hb0 : 2 ≤ roundedB d (failureOrder d delta) eps :=
            two_le_main_roundedB (d := d) (delta := delta) heps0 heps1
          omega))
      (4 * failureOrder d delta)) :
    mu.prob {z | eps < ‖gramError F (toSample z)‖} ≤ delta := by
  have hevent :
      {z : RawSample (roundedS (failureOrder d delta) eps) b n |
        eps < ‖gramError F (toSample z)‖} =
      {z | ¬ MatrixTail.IsSparseStackOSE F (toSample z) eps} := by
    ext z
    have hiff := MatrixTail.sparseStack_gramError_norm_le_iff_vector_ose
      F (toSample z) eps heps0.le
    simpa [not_le] using not_congr hiff
  rw [hevent]
  exact enlarged_width_ose_failure_le_delta
    hd hdelta0 hdelta1 heps0 heps1 hbround F mu hmatch

/-- The binary-field law at the rounded sparsity and degree `4q` satisfies
the Nelson--Nguyen operator-norm tail whenever its power-of-two width covers
the canonical width.  All remaining premises are finite encoding and site
capacity conditions. -/
theorem dyadicGenerated_operator_norm_failure_le_delta
    {n d u v : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d)
    (hu : u ≠ 0) (hv : 0 < v) (hvu : v ≤ u)
    (hcapacity : roundedS (failureOrder d delta) eps * n ≤ 2 ^ u)
    (hsites : 4 * failureOrder d delta ≤
      roundedS (failureOrder d delta) eps * n)
    (hbround : roundedB d (failureOrder d delta) eps ≤ 2 ^ (v - 1)) :
    (dyadicGeneratedLaw u v
      (roundedS (failureOrder d delta) eps) n
      (4 * failureOrder d delta) hu hv hvu hcapacity).prob
      {z | eps < ‖gramError F (toSample z)‖} ≤ delta := by
  let q := failureOrder d delta
  let s := roundedS q eps
  let mu := dyadicGeneratedLaw u v s n (4 * q) hu hv hvu (by
    simpa [q, s] using hcapacity)
  have hmatch : MatchesUpTo mu
      (rawSampleLaw s (2 ^ (v - 1)) n (pow_pos (by omega) _)) (4 * q) := by
    dsimp [mu]
    exact dyadicGeneratedLaw_matches_rawSampleLaw
      u v s n (4 * q) hu hv hvu (by simpa [q, s] using hcapacity)
        (by simpa [q, s] using hsites)
  have htail := enlarged_width_operator_norm_failure_le_delta
    hd hdelta0 hdelta1 heps0 heps1 (by simpa [q] using hbround) F mu hmatch
  simpa [q, s, mu] using htail

/-- If the chosen dyadic width is the next power of two (expressed by the
two explicit inequalities below), its total number of rows is less than
twice the canonical rounded row count. -/
theorem dyadic_rows_lt_two_roundedM
    {d q v : ℕ} {eps : ℝ}
    (heps0 : 0 < eps)
    (hbupper : 2 ^ (v - 1) < 2 * roundedB d q eps) :
    (roundedS q eps * 2 ^ (v - 1) : ℕ) < 2 * roundedM d q eps := by
  have hs : 0 < roundedS q eps := roundedS_pos heps0
  calc
    roundedS q eps * 2 ^ (v - 1) <
        roundedS q eps * (2 * roundedB d q eps) :=
      (Nat.mul_lt_mul_left hs).2 hbupper
    _ = 2 * roundedM d q eps := by
      rw [roundedM_eq_s_mul_b]
      ring

/-- Explicit factor-two row bound for a next-power-of-two width. -/
theorem dyadic_rows_lt_612912
    {d q v : ℕ} {eps : ℝ}
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hbupper : 2 ^ (v - 1) < 2 * roundedB d q eps) :
    ((roundedS q eps * 2 ^ (v - 1) : ℕ) : ℝ) <
      612912 * ((d : ℝ) + q) / eps ^ 2 := by
  have hrows : (roundedS q eps * 2 ^ (v - 1) : ℕ) <
      2 * roundedM d q eps :=
    dyadic_rows_lt_two_roundedM heps0 hbupper
  have hrowsR :
      ((roundedS q eps * 2 ^ (v - 1) : ℕ) : ℝ) <
        2 * (roundedM d q eps : ℝ) := by
    exact_mod_cast hrows
  have hcanonical := roundedM_lt_306456 hd hq heps0 heps1
  calc
    ((roundedS q eps * 2 ^ (v - 1) : ℕ) : ℝ) <
        2 * (roundedM d q eps : ℝ) := hrowsR
    _ < 2 * (306456 * ((d : ℝ) + q) / eps ^ 2) :=
      mul_lt_mul_of_pos_left hcanonical (by norm_num)
    _ = 612912 * ((d : ℝ) + q) / eps ^ 2 := by ring

/-- Packaged dyadic seeded corollary, including the unchanged sparsity bound
and the factor-two row bound. -/
theorem dyadicGenerated_tail_and_dimensions
    {n d u v : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d)
    (hu : u ≠ 0) (hv : 0 < v) (hvu : v ≤ u)
    (hcapacity : roundedS (failureOrder d delta) eps * n ≤ 2 ^ u)
    (hsites : 4 * failureOrder d delta ≤
      roundedS (failureOrder d delta) eps * n)
    (hbround : roundedB d (failureOrder d delta) eps ≤ 2 ^ (v - 1))
    (hbupper : 2 ^ (v - 1) <
      2 * roundedB d (failureOrder d delta) eps) :
    (dyadicGeneratedLaw u v
      (roundedS (failureOrder d delta) eps) n
      (4 * failureOrder d delta) hu hv hvu hcapacity).prob
        {z | eps < ‖gramError F (toSample z)‖} ≤ delta ∧
    (roundedS (failureOrder d delta) eps : ℝ) <
      1356 * (failureOrder d delta : ℝ) / eps ∧
    ((roundedS (failureOrder d delta) eps * 2 ^ (v - 1) : ℕ) : ℝ) <
      612912 * ((d : ℝ) + failureOrder d delta) / eps ^ 2 := by
  refine ⟨dyadicGenerated_operator_norm_failure_le_delta
      hd hdelta0 hdelta1 heps0 heps1 F hu hv hvu hcapacity hsites hbround,
    ?_, ?_⟩
  · exact roundedS_lt_1356 (one_le_failureOrder d delta) heps0 heps1
  · exact dyadic_rows_lt_612912 hd (one_le_failureOrder d delta)
      heps0 heps1 hbupper

/-- Exact binary seed exponent for the degree-`4q` generator. -/
theorem dyadic_seed_card_failure_order {u d : ℕ} {delta : ℝ}
    (hu : u ≠ 0) :
    letI : Fintype
        (Seed (BinaryField u) (4 * failureOrder d delta)) :=
      Fintype.ofEquiv
        (Fin (4 * failureOrder d delta) → BinaryField u)
        (Polynomial.degreeLTEquiv
          (BinaryField u) (4 * failureOrder d delta)).toEquiv.symm
    Fintype.card (Seed (BinaryField u) (4 * failureOrder d delta)) =
      2 ^ (u * (4 * failureOrder d delta)) := by
  exact binary_seed_card hu

end

end SparseStackDyadicSeeded

end SparseFock
