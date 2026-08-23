import Mathlib

/-! # Palomar challenge: fully independent SparseStack

A Mathlib-only statement of the literal matrix form of the fully independent
SparseStack upper-bound theorem. -/

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace SparseFock
noncomputable section
namespace ParsevalFrame

/-- The real Euclidean space in dimension `d`. -/
abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

end ParsevalFrame
/-- A probability law on a finite type, represented by explicit real weights. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  /-- Probability mass assigned to an outcome. -/
  weight : α → ℝ
  /-- Every outcome has nonnegative mass. -/
  weight_nonneg : ∀ x, 0 ≤ weight x
  /-- The masses sum to one. -/
  sum_weight : ∑ x, weight x = 1

namespace FiniteLaw

/-- Expectation of a real observable under a finite probability law. -/
def expect {α : Type*} [Fintype α] (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

/-- The real-valued indicator of a set. -/
def indicator {α : Type*} (s : Set α) (x : α) : ℝ :=
  by
    classical
    exact if x ∈ s then 1 else 0

/-- Probability of an event under a finite law. -/
def prob {α : Type*} [Fintype α] (μ : FiniteLaw α) (s : Set α) : ℝ :=
  μ.expect (indicator s)

universe u_alpha_ip u_iota_ip

/-- The mutually independent product of identical-space finite laws. -/
def independentProduct {α : Type u_alpha_ip} {ι : Type u_iota_ip}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  weight_nonneg x := Finset.prod_nonneg fun i _hi => (μ i).weight_nonneg (x i)
  sum_weight := by
    rw [← Fintype.prod_sum]
    simp only [(μ _).sum_weight, Finset.prod_const_one]

end FiniteLaw
namespace SparseStackModel
open ParsevalFrame

/-- A Rademacher sign, with no zero-valued constructor. -/
inductive Sign where
  | plus
  | minus
  deriving DecidableEq

/-- The exact real value of a Rademacher sign. -/
def Sign.val : Sign → ℝ
  | .plus => 1
  | .minus => -1

/-- One explicit SparseStack outcome, indexed by block and input column. -/
structure Sample (s b n : ℕ) where
  /-- Hash location selected in each block and input column. -/
  h : Fin s × Fin n → Fin b
  /-- Rademacher sign selected in each block and input column. -/
  sign : Fin s × Fin n → Sign

/-- Hash location selected by a SparseStack sample. -/
def Sample.hash {s b n : ℕ} (Z : Sample s b n) (g : Fin s) (i : Fin n) : Fin b :=
  Z.h (g, i)

/-- Sign selected by a SparseStack sample. -/
def Sample.sgn {s b n : ℕ} (Z : Sample s b n) (g : Fin s) (i : Fin n) : Sign :=
  Z.sign (g, i)

/-- The signed standard-basis vector selected in one block and column. -/
def signedBasis {s b n : ℕ} (Z : Sample s b n) (g : Fin s) (i : Fin n) :
    EVec b :=
  WithLp.toLp 2 fun a ↦ if a = Z.hash g i then (Z.sgn g i).val else 0

/-- The normalization factor `s⁻¹ᐟ²`. -/
def invSqrt (s : ℕ) : ℝ := (Real.sqrt (s : ℝ))⁻¹

/-- The normalized stacked sketch matrix with `s` blocks of `b` rows. -/
def stackMatrix {s b n : ℕ} (Z : Sample s b n) :
    Matrix (Fin s × Fin b) (Fin n) ℝ :=
  fun r i ↦ invSqrt s * signedBasis Z r.1 i r.2

/-- The SparseStack sketch Gram matrix `ΠᵀΠ`. -/
def sketchGram {s b n : ℕ} (Z : Sample s b n) : Matrix (Fin n) (Fin n) ℝ :=
  (stackMatrix Z).transpose * stackMatrix Z

end SparseStackModel
namespace SparseStackDistribution
open SparseStackModel

/-- The finite enumeration of the two Rademacher signs. -/
instance : Fintype Sign where
  elems := {.plus, .minus}
  complete x := by cases x <;> simp

/-- There are exactly two Rademacher signs. -/
@[simp] theorem card_sign : Fintype.card Sign = 2 := by decide

/-- A primitive signed-hash selector. -/
abbrev SignedHash (b : ℕ) := Fin b × Sign

/-- The uniform law on a hash location and an independent Rademacher sign. -/
def selectorLaw (b : ℕ) (hb : 0 < b) : FiniteLaw (SignedHash b) where
  weight := fun _ => 1 / (((2 : ℕ) : ℝ) * (b : ℝ))
  weight_nonneg := by
    intro _
    exact div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg b))
  sum_weight := by
    simp [Fintype.card_prod]
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    field_simp

/-- The sample space containing every primitive selector. -/
abbrev RawSample (s b n : ℕ) := (Fin s × Fin n) → SignedHash b

/-- The fully independent product law on all primitive selectors. -/
def rawSampleLaw (s b n : ℕ) (hb : 0 < b) : FiniteLaw (RawSample s b n) :=
  FiniteLaw.independentProduct (fun _ : Fin s × Fin n => selectorLaw b hb)

/-- Convert paired primitive selectors to the deterministic SparseStack sample. -/
def toSample {s b n : ℕ} (z : RawSample s b n) : Sample s b n where
  h := fun p => (z p).1
  sign := fun p => (z p).2

end SparseStackDistribution
namespace PaperParameters

/-- The convex-order constant `(1 - exp (-1))⁻¹`. -/
def cStar : ℝ := (1 - Real.exp (-1))⁻¹

/-- The global parameter constant `90 cStar²`. -/
def L : ℝ := 90 * cStar ^ 2

/-- The base-two moment order used to obtain failure probability `delta`. -/
def failureOrder (d : ℕ) (delta : ℝ) : ℕ :=
  max 1 ⌈Real.logb ((2 : ℕ) : ℝ) ((d : ℝ) / delta)⌉₊

/-- The auxiliary dimension `d + 2q + 1`. -/
def Dq (d q : ℕ) : ℕ := d + 2 * q + 1

/-- The rounded column sparsity `ceil (L(2q+1)/epsilon)`. -/
def roundedS (q : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈L * ((2 * q + 1 : ℕ) : ℝ) / epsilon⌉₊

/-- The unrounded row target `L² Dq / epsilon²`. -/
def M0 (d q : ℕ) (epsilon : ℝ) : ℝ :=
  L ^ 2 * (Dq d q : ℝ) / epsilon ^ 2

/-- The rounded number of rows per block. -/
def roundedB (d q : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈M0 d q epsilon / roundedS q epsilon⌉₊

/-- The rounded total row count, exactly `roundedS * roundedB`. -/
def roundedM (d q : ℕ) (epsilon : ℝ) : ℕ :=
  roundedS q epsilon * roundedB d q epsilon

end PaperParameters
namespace MatrixTail

universe u_m u_n

/-- Apply a real rectangular matrix to a Euclidean vector. -/
def applyRectMatrix {m : Type u_m} {n : Type u_n} [Fintype m] [Fintype n]
    (K : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  WithLp.toLp (ENNReal.ofNNReal ((2 : ℕ) : NNReal))
    (K.mulVec (WithLp.ofLp x))

end MatrixTail
namespace MainTheoremAssembly
open PaperParameters

/-- Positivity of the canonical number of rows per SparseStack block. -/
theorem canonicalB_pos {d : ℕ} {delta eps : ℝ}
    (heps0 : 0 < eps) (_heps1 : eps ≤ 1) :
    0 < roundedB d (failureOrder d delta) eps := by
  have hgap : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_neg_one_lt_half]
  have hcStar : 0 < cStar := inv_pos.mpr hgap
  have hL : 0 < L := mul_pos (by norm_num) (sq_pos_of_pos hcStar)
  have hsArg :
      0 < L * ((2 * failureOrder d delta + 1 : ℕ) : ℝ) / eps :=
    div_pos (mul_pos hL (by positivity)) heps0
  have hsLower :
      L * ((2 * failureOrder d delta + 1 : ℕ) : ℝ) / eps ≤
        (roundedS (failureOrder d delta) eps : ℝ) := by
    simpa [roundedS] using
      (Nat.le_ceil
        (L * ((2 * failureOrder d delta + 1 : ℕ) : ℝ) / eps))
  have hsCast : (0 : ℝ) < roundedS (failureOrder d delta) eps :=
    hsArg.trans_le hsLower
  have hsNat : 0 < roundedS (failureOrder d delta) eps := by
    exact_mod_cast hsCast
  have hDqNat : 0 < Dq d (failureOrder d delta) := by simp [Dq]
  have hDq : (0 : ℝ) < (Dq d (failureOrder d delta) : ℕ) := by
    exact_mod_cast hDqNat
  have hM0 : 0 < M0 d (failureOrder d delta) eps := by
    exact div_pos (mul_pos (sq_pos_of_pos hL) hDq) (sq_pos_of_pos heps0)
  have hratio :
      0 < M0 d (failureOrder d delta) eps /
        roundedS (failureOrder d delta) eps :=
    div_pos hM0 (by exact_mod_cast hsNat)
  have hbLower :
      M0 d (failureOrder d delta) eps /
          (roundedS (failureOrder d delta) eps : ℝ) ≤
        (roundedB d (failureOrder d delta) eps : ℝ) := by
    simpa [roundedB] using
      (Nat.le_ceil
        (M0 d (failureOrder d delta) eps /
          (roundedS (failureOrder d delta) eps : ℝ)))
  have hbCast : (0 : ℝ) < roundedB d (failureOrder d delta) eps :=
    hratio.trans_le hbLower
  exact_mod_cast hbCast

end MainTheoremAssembly
namespace MainTheorem
open ParsevalFrame SparseStackModel SparseStackDistribution
open PaperParameters MainTheoremAssembly

/-- The vector-norm OSE event for a literal input matrix and SparseStack sample. -/
def IsMatrixSparseStackOSE {s b n d : ℕ}
    (U : Matrix (Fin n) (Fin d) ℝ) (Z : Sample s b n) (eps : ℝ) : Prop :=
  ∀ x : EVec d,
    (1 - eps) * ‖x‖ ^ 2 ≤
        ‖MatrixTail.applyRectMatrix (stackMatrix Z * U) x‖ ^ 2 ∧
      ‖MatrixTail.applyRectMatrix (stackMatrix Z * U) x‖ ^ 2 ≤
        (1 + eps) * ‖x‖ ^ 2

/-- All fixed-matrix conclusions of the fully independent SparseStack theorem. -/
structure MatrixMainConclusions {n d : ℕ} (delta eps : ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) : Prop where
  /-- The Gram-error operator-norm failure probability is at most `delta`. -/
  operatorFailure :
    (rawSampleLaw (roundedS (failureOrder d delta) eps)
        (roundedB d (failureOrder d delta) eps) n
        (canonicalB_pos (d := d) (delta := delta) heps0 heps1)).prob
      {z | eps < ‖U.transpose * (sketchGram (toSample z) * U) - 1‖} ≤ delta
  /-- The usual two-sided OSE inequalities hold with probability at least `1-delta`. -/
  oseSuccess :
    1 - delta ≤
      (rawSampleLaw (roundedS (failureOrder d delta) eps)
          (roundedB d (failureOrder d delta) eps) n
          (canonicalB_pos (d := d) (delta := delta) heps0 heps1)).prob
        {z | IsMatrixSparseStackOSE U (toSample z) eps}
  /-- Every realized sketch column has exactly the rounded sparsity. -/
  exactColumnSparsity :
    ∀ (z : RawSample (roundedS (failureOrder d delta) eps)
        (roundedB d (failureOrder d delta) eps) n) (i : Fin n),
      Fintype.card
        {r : Fin (roundedS (failureOrder d delta) eps) ×
            Fin (roundedB d (failureOrder d delta) eps) //
          stackMatrix (toSample z) r i ≠ 0} =
        roundedS (failureOrder d delta) eps
  /-- The chosen moment order is at least one. -/
  qAtLeastOne : 1 ≤ failureOrder d delta
  /-- Explicit strict upper bound for column sparsity. -/
  sparsityStrict :
    (roundedS (failureOrder d delta) eps : ℝ) <
      1356 * (failureOrder d delta : ℝ) / eps
  /-- Explicit strict upper bound for the number of sketch rows. -/
  rowsStrict :
    (roundedM d (failureOrder d delta) eps : ℝ) <
      306456 * ((d : ℝ) + failureOrder d delta) / eps ^ 2
  /-- Every block has at least two rows. -/
  bAtLeastTwo : 2 ≤ roundedB d (failureOrder d delta) eps
  /-- The rounded row count factors exactly as sparsity times block height. -/
  rowsFactor :
    roundedM d (failureOrder d delta) eps =
      roundedS (failureOrder d delta) eps *
        roundedB d (failureOrder d delta) eps

/-- Fully independent SparseStack satisfies the fixed-matrix upper bound. -/
theorem fully_independent_sparseStack_matrix
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : U.transpose * U = (1 : Matrix (Fin d) (Fin d) ℝ)) :
    MatrixMainConclusions delta eps U heps0 heps1 := by
  sorry

end MainTheorem
end
end SparseFock
