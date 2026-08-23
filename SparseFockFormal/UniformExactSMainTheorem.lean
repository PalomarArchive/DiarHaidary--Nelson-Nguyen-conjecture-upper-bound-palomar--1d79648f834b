import SparseFockFormal.UniformExactSTransfer
import SparseFockFormal.ConcreteLadderIteration
import SparseFockFormal.MainTheorem
import Mathlib.Tactic

/-!
# Uniform signed exact-s OSNAP theorem

This module turns the exact convex-order transfer into a matrix tail bound and
the literal two-sided OSE statement.  Its final theorem specializes to the
same rounded parameters and constants as the fully independent SparseStack
theorem: the sharper fill/thin estimate `exactScale ≤ cB` means no coarse
replacement by the constant `2` is needed.

All probabilities below are taken under `exactSampleLaw`, the explicit product
law of independent uniform signed supports of cardinality exactly `s`.
-/

open scoped BigOperators Matrix.Norms.L2Operator

namespace SparseFock.UniformExactS

open ParsevalFrame SparseIIDCoupling ProductFock VacuumMoment
open ConcreteLadder FiniteHilbert PaperParameters

noncomputable section

variable {b s n d : ℕ}

/-! ## Literal vector OSE and the operator-norm event -/

/-- The vector produced by the uniform exact-`s` sketch after Parseval-frame
analysis. -/
def exactSVector (F : Frame n d) (X : ExactSample (s * b) s n)
    (x : EVec d) : EuclideanSpace ℝ (Fin (s * b)) :=
  MatrixTail.applyRectMatrix (sketchMatrix X * rowMatrix F.u) x

/-- Literal two-sided squared-norm OSE property for a uniform exact-`s`
outcome. -/
def IsUniformExactSOSE (F : Frame n d) (X : ExactSample (s * b) s n)
    (eps : ℝ) : Prop :=
  ∀ x : EVec d,
    (1 - eps) * ‖x‖ ^ 2 ≤ ‖exactSVector F X x‖ ^ 2 ∧
      ‖exactSVector F X x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2

/-- The embedded exact-`s` Gram quadratic form is the squared norm of the
literal sketched vector. -/
theorem embeddedGram_quadraticForm (F : Frame n d)
    (X : ExactSample (s * b) s n) (x : EVec d) :
    MatrixTail.quadraticForm (embeddedGram F X) x =
      ‖exactSVector F X x‖ ^ 2 := by
  have hgram : embeddedGram F X =
      (sketchMatrix X * rowMatrix F.u).transpose *
        (sketchMatrix X * rowMatrix F.u) := by
    simp [embeddedGram, sketchGram, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hgram]
  exact MatrixTail.quadraticForm_transpose_mul_self
    (sketchMatrix X * rowMatrix F.u) x

/-- The generic Gram-OSE predicate agrees with the literal exact-`s` vector
property. -/
theorem isGramOSE_embeddedGram_iff_uniformExactSOSE
    (F : Frame n d) (X : ExactSample (s * b) s n) (eps : ℝ) :
    MatrixTail.IsGramOSE (embeddedGram F X) eps ↔
      IsUniformExactSOSE F X eps := by
  constructor <;> intro h x
  · simpa only [embeddedGram_quadraticForm F X x] using h x
  · simpa only [embeddedGram_quadraticForm F X x] using h x

/-- Exact deterministic equivalence between operator-norm control and the
two-sided vector OSE property. -/
theorem gramError_norm_le_iff_uniformExactSOSE
    (F : Frame n d) (X : ExactSample (s * b) s n)
    (eps : ℝ) (heps : 0 ≤ eps) :
    ‖gramError F X‖ ≤ eps ↔ IsUniformExactSOSE F X eps := by
  rw [show gramError F X = embeddedGram F X - 1 by rfl]
  rw [MatrixTail.gramError_norm_le_iff_isGramOSE
    (embeddedGram F X) (embeddedGram_isHermitian F X) eps heps]
  exact isGramOSE_embeddedGram_iff_uniformExactSOSE F X eps

/-! ## Finite-law Markov endpoint -/

/-- Matrix Markov inequality under the literal independent-column exact-`s`
law. -/
theorem uniformExactS_matrix_markov_tail
    (hb : 0 < b) (F : Frame n d) (q : ℕ) (hq : 0 < q)
    (eps : ℝ) (heps : 0 < eps) :
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).prob
        {X | eps ≤ ‖gramError F X‖} ≤
      (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
          (fun X => ((gramError F X) ^ (2 * q)).trace) /
        eps ^ (2 * q) := by
  exact MatrixTail.matrix_markov_tail
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb))
    (gramError F) (gramError_isHermitian F) q hq eps heps

/-- Failure of the literal vector OSE property obeys the same trace-moment
tail. -/
theorem uniformExactS_ose_failure_tail
    (hb : 0 < b) (F : Frame n d) (q : ℕ) (hq : 0 < q)
    (eps : ℝ) (heps : 0 < eps) :
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).prob
        {X | ¬ IsUniformExactSOSE F X eps} ≤
      (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
          (fun X => ((gramError F X) ^ (2 * q)).trace) /
        eps ^ (2 * q) := by
  calc
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).prob
        {X | ¬ IsUniformExactSOSE F X eps} ≤
        (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).prob
          {X | eps ≤ ‖gramError F X‖} := by
      apply FiniteLaw.prob_mono
      intro X hbad
      by_contra htail
      exact hbad ((gramError_norm_le_iff_uniformExactSOSE
        F X eps heps.le).mp (not_le.mp htail).le)
    _ ≤ (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
          (fun X => ((gramError F X) ^ (2 * q)).trace) /
        eps ^ (2 * q) :=
      uniformExactS_matrix_markov_tail hb F q hq eps heps

/-! ## Finite-Fock moment endgame -/

/-- The exact-`s` trace moment is bounded by the same concrete ladder
estimate, with the genuine coupling scale in place of `cB`. -/
theorem exactS_trace_moment_le_of_band_bounds
    (hs : 0 < s) (hb : 1 < b) (F : Frame n d)
    {q : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta)
    (hband : ∀ shift nu, nu ≤ 2 * q →
      ‖normalizedBand (s * b) F b shift *
        gradeProjection (d := d) nu‖ ≤ beta) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := s) (lt_trans Nat.zero_lt_one hb))).expect
        (fun X => ((gramError F X) ^ (2 * q)).trace) ≤
      (d : ℝ) *
        (3 * exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ 2 * beta) ^
          (2 * q) := by
  let hb0 : 0 < b := lt_trans Nat.zero_lt_one hb
  let scale := exactScale (s := s) hb0
  have htransfer := exactS_trace_moment_le_scaled_product hs hb F q
  have hiid := ConcreteLadderIteration.iid_trace_moment_le_of_band_bounds
    (m := s * b) hb F hbeta hband
  have hscale0 : 0 ≤ scale := by
    dsimp [scale, exactScale]
    exact (inv_pos.mpr (couplingA_pos hb0 hs)).le
  calc
    _ ≤ scale ^ (4 * q) *
        (iidLaw b hb (s * b) n).expect
          (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) :=
      htransfer
    _ ≤ scale ^ (4 * q) *
        ((d : ℝ) * (3 * beta) ^ (2 * q)) := by
      exact mul_le_mul_of_nonneg_left hiid (pow_nonneg hscale0 _)
    _ = (d : ℝ) * (3 * scale ^ 2 * beta) ^ (2 * q) := by
      have hpow : scale ^ (4 * q) = (scale ^ 2) ^ (2 * q) := by
        rw [← pow_mul]
        congr 1
        omega
      rw [hpow]
      calc
        (scale ^ 2) ^ (2 * q) * ((d : ℝ) * (3 * beta) ^ (2 * q)) =
            (d : ℝ) * ((scale ^ 2) ^ (2 * q) *
              (3 * beta) ^ (2 * q)) := by ring
        _ = (d : ℝ) * ((scale ^ 2) * (3 * beta)) ^ (2 * q) := by
          congr 1
          exact (mul_pow (scale ^ 2) (3 * beta) (2 * q)).symm
        _ = (d : ℝ) * (3 * scale ^ 2 * beta) ^ (2 * q) := by
          congr 2
          ring

/-- Markov tail after the concrete band estimate. -/
theorem uniformExactS_failure_tail_of_band_bounds
    (hs : 0 < s) (hb : 1 < b) (F : Frame n d)
    {q : ℕ} (hq : 0 < q) {beta : ℝ} (hbeta : 0 ≤ beta)
    (hband : ∀ shift nu, nu ≤ 2 * q →
      ‖normalizedBand (s * b) F b shift *
        gradeProjection (d := d) nu‖ ≤ beta)
    {eps : ℝ} (heps : 0 < eps) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := s) (lt_trans Nat.zero_lt_one hb))).prob
        {X | ¬ IsUniformExactSOSE F X eps} ≤
      (d : ℝ) *
        ((3 * exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ 2 * beta) /
          eps) ^ (2 * q) := by
  have hmarkov := uniformExactS_ose_failure_tail
    (s := s) (lt_trans Nat.zero_lt_one hb) F q hq eps heps
  have hmoment := exactS_trace_moment_le_of_band_bounds
    (n := n) hs hb F hbeta hband
  calc
    _ ≤ (exactSampleLaw (n := n)
        (exactS_le_rows (s := s) (lt_trans Nat.zero_lt_one hb))).expect
          (fun X => ((gramError F X) ^ (2 * q)).trace) /
        eps ^ (2 * q) := hmarkov
    _ ≤ ((d : ℝ) *
          (3 * exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ 2 * beta) ^
            (2 * q)) / eps ^ (2 * q) := by
      exact div_le_div_of_nonneg_right hmoment (pow_nonneg heps.le _)
    _ = (d : ℝ) *
        ((3 * exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ 2 * beta) /
          eps) ^ (2 * q) := by
      rw [div_pow]
      ring

/-! ## Canonical rounded parameters -/

/-- All scalar arithmetic is discharged once the rounded band envelope is
available.  The sharp inequality `exactScale ≤ cB ≤ cStar` gives exactly the
same final scalar bound as in the SparseStack theorem. -/
theorem uniformExactS_rounded_failure_le_delta_of_band_bounds
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d)
    (hband : ∀ shift nu,
      nu ≤ 2 * failureOrder d delta →
      ‖normalizedBand (roundedM d (failureOrder d delta) eps) F
          (roundedB d (failureOrder d delta) eps) shift *
        gradeProjection (d := d) nu‖ ≤
        betaEnvelope d (failureOrder d delta)
          (roundedM d (failureOrder d delta) eps)
          (roundedS (failureOrder d delta) eps)) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | ¬ IsUniformExactSOSE F X eps} ≤ delta := by
  let q := failureOrder d delta
  let s := roundedS q eps
  let b := roundedB d q eps
  let beta := betaEnvelope d q (roundedM d q eps) s
  have hq : 0 < q := Nat.zero_lt_of_lt (one_le_failureOrder d delta)
  have hs : 0 < s := by
    simpa [s, q] using roundedS_pos (q := failureOrder d delta) heps0
  have hbTwo : 2 ≤ b := by
    simpa [b, q] using two_le_main_roundedB
      (d := d) (delta := delta) heps0 heps1
  have hb : 1 < b := lt_of_lt_of_le (by omega) hbTwo
  have hm : (0 : ℝ) < roundedM d q eps := by
    rw [roundedM]
    positivity
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hbeta0 : 0 ≤ beta := betaEnvelope_nonneg hm hsR
  have hband' : ∀ shift nu, nu ≤ 2 * q →
      ‖normalizedBand (s * b) F b shift *
        gradeProjection (d := d) nu‖ ≤ beta := by
    intro shift nu hnu
    dsimp [q, s, b, beta]
    exact hband shift nu hnu
  have htail := uniformExactS_failure_tail_of_band_bounds
    (n := n) (s := s) (b := b) hs hb F hq hbeta0 hband' heps0
  let hb0 : 0 < b := lt_trans Nat.zero_lt_one hb
  let scale := exactScale (s := s) hb0
  have hscale0 : 0 ≤ scale := by
    exact (inv_pos.mpr (couplingA_pos hb0 hs)).le
  have hscaleStar : scale ≤ cStar := by
    exact exactScale_le_cStar hb0 hs
  have hscaleSq : scale ^ 2 ≤ cStar ^ 2 := by
    nlinarith [cStar_pos]
  have hbase0 : 0 ≤ 3 * scale ^ 2 * beta / eps := by positivity
  have hbase : 3 * scale ^ 2 * beta / eps ≤
      roundedMomentBase d q eps := by
    rw [roundedMomentBase]
    apply div_le_div_of_nonneg_right _ heps0.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscaleSq (by norm_num)) hbeta0
  have hpow : (3 * scale ^ 2 * beta / eps) ^ (2 * q) ≤
      (roundedMomentBase d q eps) ^ (2 * q) :=
    pow_le_pow_left₀ hbase0 hbase _
  calc
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | ¬ IsUniformExactSOSE F X eps} =
        (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb0)).prob
          {X | ¬ IsUniformExactSOSE F X eps} := by
      simp [s, b, q]
    _ ≤ (d : ℝ) * (3 * scale ^ 2 * beta / eps) ^ (2 * q) := htail
    _ ≤ (d : ℝ) * (roundedMomentBase d q eps) ^ (2 * q) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ delta := by
      simpa [q] using rounded_scalar_failure_le_delta
        hd hdelta0 hdelta1 heps0 heps1

/-- Canonical operator-norm tail, conditional only on the displayed band
envelope. -/
theorem uniformExactS_rounded_operator_norm_failure_le_delta_of_band_bounds
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d)
    (hband : ∀ shift nu,
      nu ≤ 2 * failureOrder d delta →
      ‖normalizedBand (roundedM d (failureOrder d delta) eps) F
          (roundedB d (failureOrder d delta) eps) shift *
        gradeProjection (d := d) nu‖ ≤
        betaEnvelope d (failureOrder d delta)
          (roundedM d (failureOrder d delta) eps)
          (roundedS (failureOrder d delta) eps)) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | eps < ‖gramError F X‖} ≤ delta := by
  have hevent :
      {X : ExactSample
          (roundedS (failureOrder d delta) eps *
            roundedB d (failureOrder d delta) eps)
          (roundedS (failureOrder d delta) eps) n |
        eps < ‖gramError F X‖} =
      {X | ¬ IsUniformExactSOSE F X eps} := by
    ext X
    have hiff := gramError_norm_le_iff_uniformExactSOSE F X eps heps0.le
    simpa [not_le] using not_congr hiff
  rw [hevent]
  exact uniformExactS_rounded_failure_le_delta_of_band_bounds
    hd hdelta0 hdelta1 heps0 heps1 F hband

/-- Canonical OSE success probability, conditional only on the displayed band
envelope. -/
theorem uniformExactS_rounded_success_probability_of_band_bounds
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d)
    (hband : ∀ shift nu,
      nu ≤ 2 * failureOrder d delta →
      ‖normalizedBand (roundedM d (failureOrder d delta) eps) F
          (roundedB d (failureOrder d delta) eps) shift *
        gradeProjection (d := d) nu‖ ≤
        betaEnvelope d (failureOrder d delta)
          (roundedM d (failureOrder d delta) eps)
          (roundedS (failureOrder d delta) eps)) :
    1 - delta ≤
      (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
        {X | IsUniformExactSOSE F X eps} := by
  let mu := exactSampleLaw (n := n)
    (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
      (MainTheoremAssembly.canonicalB_pos
        (d := d) (delta := delta) heps0 heps1))
  let good : Set (ExactSample
      (roundedS (failureOrder d delta) eps *
        roundedB d (failureOrder d delta) eps)
      (roundedS (failureOrder d delta) eps) n) :=
    {X | IsUniformExactSOSE F X eps}
  have hfail : mu.prob goodᶜ ≤ delta := by
    change mu.prob {X | ¬ IsUniformExactSOSE F X eps} ≤ delta
    exact uniformExactS_rounded_failure_le_delta_of_band_bounds
      hd hdelta0 hdelta1 heps0 heps1 F hband
  calc
    1 - delta ≤ 1 - mu.prob goodᶜ := sub_le_sub_left hfail 1
    _ = mu.prob good := by
      simpa using (FiniteLaw.prob_compl mu goodᶜ).symm
    _ = _ := rfl

/-- Hypothesis-free canonical operator-norm tail. -/
theorem uniformExactS_rounded_operator_norm_failure_le_delta
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | eps < ‖gramError F X‖} ≤ delta := by
  apply uniformExactS_rounded_operator_norm_failure_le_delta_of_band_bounds
    hd hdelta0 hdelta1 heps0 heps1 F
  intro shift nu hnu
  exact MainTheorem.rounded_band_bound heps0 heps1 F shift nu hnu

/-- Hypothesis-free canonical exact-`s` OSE success probability. -/
theorem uniformExactS_rounded_ose_success
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d) :
    1 - delta ≤
      (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
        {X | IsUniformExactSOSE F X eps} := by
  apply uniformExactS_rounded_success_probability_of_band_bounds
    hd hdelta0 hdelta1 heps0 heps1 F
  intro shift nu hnu
  exact MainTheorem.rounded_band_bound heps0 heps1 F shift nu hnu

/-- Every conclusion of the canonical uniform signed exact-`s` OSNAP
theorem for a fixed Parseval frame. -/
structure UniformExactSMainConclusions
    {n d : ℕ} (delta eps : ℝ) (F : Frame n d)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) : Prop where
  operatorFailure :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | eps < ‖gramError F X‖} ≤ delta
  oseSuccess :
    1 - delta ≤
      (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
        {X | IsUniformExactSOSE F X eps}
  exactColumnSparsity :
    ∀ (X : ExactSample
        (roundedS (failureOrder d delta) eps *
          roundedB d (failureOrder d delta) eps)
        (roundedS (failureOrder d delta) eps) n) (i : Fin n),
      Fintype.card
        {r : Fin (roundedS (failureOrder d delta) eps *
          roundedB d (failureOrder d delta) eps) //
          sketchMatrix X r i ≠ 0} =
        roundedS (failureOrder d delta) eps
  qAtLeastOne : 1 ≤ failureOrder d delta
  sparsityStrict :
    (roundedS (failureOrder d delta) eps : ℝ) <
      1356 * (failureOrder d delta : ℝ) / eps
  rowsStrict :
    (roundedM d (failureOrder d delta) eps : ℝ) <
      306456 * ((d : ℝ) + failureOrder d delta) / eps ^ 2
  bAtLeastTwo : 2 ≤ roundedB d (failureOrder d delta) eps
  rowsFactor :
    roundedM d (failureOrder d delta) eps =
      roundedS (failureOrder d delta) eps *
        roundedB d (failureOrder d delta) eps

/-- Hypothesis-free canonical theorem for independent uniform signed exact-`s`
columns. -/
theorem uniformExactS_main
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d) :
    UniformExactSMainConclusions delta eps F heps0 heps1 := by
  have hparams := main_parameter_package
    (d := d) (delta := delta) hd heps0 heps1
  rcases hparams with ⟨_hsLower, _hmLower, hsStrict, hmStrict, hbTwo⟩
  refine
    { operatorFailure :=
        uniformExactS_rounded_operator_norm_failure_le_delta
          hd hdelta0 hdelta1 heps0 heps1 F
      oseSuccess :=
        uniformExactS_rounded_ose_success
          hd hdelta0 hdelta1 heps0 heps1 F
      exactColumnSparsity := ?_
      qAtLeastOne := one_le_failureOrder d delta
      sparsityStrict := hsStrict
      rowsStrict := hmStrict
      bAtLeastTwo := hbTwo
      rowsFactor := roundedM_eq_s_mul_b d (failureOrder d delta) eps }
  intro X i
  exact exactly_s_nonzeros_per_column X
    (roundedS_pos (q := failureOrder d delta) heps0) i

/-! ## Literal source-matrix form -/

open MatrixFrameBridge

/-- Literal vector OSE property for an `n × d` matrix with orthonormal
columns. -/
def IsMatrixUniformExactSOSE
    (U : Matrix (Fin n) (Fin d) ℝ)
    (X : ExactSample (s * b) s n) (eps : ℝ) : Prop :=
  ∀ x : EVec d,
    (1 - eps) * ‖x‖ ^ 2 ≤
        ‖MatrixTail.applyRectMatrix (sketchMatrix X * U) x‖ ^ 2 ∧
      ‖MatrixTail.applyRectMatrix (sketchMatrix X * U) x‖ ^ 2 ≤
        (1 + eps) * ‖x‖ ^ 2

@[simp] theorem gramError_frameOfMatrix_exactS
    (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : U.transpose * U = (1 : Matrix (Fin d) (Fin d) ℝ))
    (X : ExactSample (s * b) s n) :
    gramError (frameOfMatrix U hU) X =
      U.transpose * (sketchGram X * U) - 1 := by
  simp [gramError, embeddedGram]

@[simp] theorem exactSVector_frameOfMatrix
    (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : U.transpose * U = (1 : Matrix (Fin d) (Fin d) ℝ))
    (X : ExactSample (s * b) s n) (x : EVec d) :
    exactSVector (frameOfMatrix U hU) X x =
      MatrixTail.applyRectMatrix (sketchMatrix X * U) x := by
  simp [exactSVector]

/-- Literal source-matrix operator-norm tail. -/
theorem uniformExactS_matrix_operator_failure
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : U.transpose * U = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | eps <
        ‖U.transpose * (sketchGram X * U) - 1‖} ≤ delta := by
  let F := frameOfMatrix U hU
  simpa [F] using
    (uniformExactS_rounded_operator_norm_failure_le_delta
      hd hdelta0 hdelta1 heps0 heps1 F)

/-- Literal source-matrix vector OSE success probability. -/
theorem uniformExactS_matrix_ose_success
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : U.transpose * U = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    1 - delta ≤
      (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
        {X | IsMatrixUniformExactSOSE U X eps} := by
  let F := frameOfMatrix U hU
  simpa [F, IsUniformExactSOSE, IsMatrixUniformExactSOSE] using
    (uniformExactS_rounded_ose_success
      hd hdelta0 hdelta1 heps0 heps1 F)

end

end SparseFock.UniformExactS
