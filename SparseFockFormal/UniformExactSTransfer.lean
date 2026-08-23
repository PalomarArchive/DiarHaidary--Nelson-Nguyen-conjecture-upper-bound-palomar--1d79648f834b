import SparseFockFormal.UniformExactSBarycenter
import SparseFockFormal.MomentTransfer
import SparseFockFormal.TracePowerConvexity

/-!
# Convex-order transfer for uniform signed exact-s columns

This module lifts the one-column fill/thin martingale coupling independently
over all columns.  It keeps the actual exact-`s` law literal: every column has
a uniform support of cardinality `s`, uniform signs, and the columns are
independent.  The comparison side is reindexed, without approximation, to the
iid ternary array already used by the finite-Fock proof.

The central result of the module is `exactS_trace_moment_le_scaled_product`:
the `2q` trace moment of the actual exact-`s` Gram error is bounded by the
product-Fock iid moment with the genuine fill/thin scale
`exactScale^(4q)`.  No binomial-median theorem, asymptotic comparison,
measurability convention, or direct moment-equality hypothesis is hidden in
the statement.
-/

open scoped BigOperators InnerProductSpace Matrix

namespace SparseFock.UniformExactS

open ParsevalFrame SparseIIDCoupling SparseIIDTransfer
open SparseIIDUnconditional ProductFock VacuumMoment

noncomputable section

variable {b s n d : ℕ}

/-! ## Column-first iid presentation and exact reindexing -/

/-- The iid comparison sample, presented one whole nested column at a time. -/
abbrev IidColumnSample (b s n : ℕ) := Fin n → NestedY b s

/-- Independent nested iid columns. -/
def iidColumnSampleLaw {b : ℕ} (hb : 0 < b) (s n : ℕ) :
    FiniteLaw (IidColumnSample b s n) :=
  FiniteLaw.independentProduct (fun _ : Fin n => nestedYLaw hb s)

@[simp] theorem iidColumnSampleLaw_weight {b : ℕ} (hb : 0 < b)
    (s n : ℕ) (Y : IidColumnSample b s n) :
    (iidColumnSampleLaw hb s n).weight Y =
      ∏ i, (nestedYLaw hb s).weight (Y i) := rfl

/-- Reindex a column-first sample as the `(block,column)` array used by the
existing iid/Fock bridge. -/
def toYArray (Y : IidColumnSample b s n) : YArray b s n :=
  fun z => Y z.2 z.1

/-- Inverse reindexing from `(block,column)` arrays to whole columns. -/
def ofYArray (y : YArray b s n) : IidColumnSample b s n :=
  fun i g => y (g, i)

@[simp] theorem toYArray_ofYArray (y : YArray b s n) :
    toYArray (ofYArray y) = y := by
  funext z
  rcases z with ⟨g, i⟩
  rfl

@[simp] theorem ofYArray_toYArray (Y : IidColumnSample b s n) :
    ofYArray (toYArray Y) = Y := by
  funext i g
  rfl

/-- The two iid presentations are literally equivalent finite types. -/
def iidColumnSampleEquiv : IidColumnSample b s n ≃ YArray b s n where
  toFun := toYArray
  invFun := ofYArray
  left_inv := ofYArray_toYArray
  right_inv := toYArray_ofYArray

/-- Reindexing preserves the point mass of the iid law. -/
theorem iidColumnSampleLaw_weight_eq_iidArrayLaw_weight
    (hb : 0 < b) (Y : IidColumnSample b s n) :
    (iidColumnSampleLaw hb s n).weight Y =
      (iidArrayLaw hb s n).weight (toYArray Y) := by
  simp only [iidColumnSampleLaw_weight, nestedYLaw_weight,
    iidArrayLaw_weight, toYArray]
  calc
    (∏ i : Fin n, ∏ g : Fin s, (yVectorLaw b hb).weight (Y i g)) =
        ∏ g : Fin s, ∏ i : Fin n, (yVectorLaw b hb).weight (Y i g) := by
      rw [Finset.prod_comm]
    _ = ∏ z : Fin s × Fin n, (yVectorLaw b hb).weight (Y z.2 z.1) := by
      rw [Fintype.prod_prod_type]

/-- Consequently every real observable has exactly the same expectation in
the two iid presentations. -/
theorem iidColumnSampleLaw_expect_toYArray_eq_iidArrayLaw_expect
    (hb : 0 < b) (f : YArray b s n → ℝ) :
    (iidColumnSampleLaw hb s n).expect (fun Y => f (toYArray Y)) =
      (iidArrayLaw hb s n).expect f := by
  simp only [FiniteLaw.expect]
  apply Fintype.sum_equiv (iidColumnSampleEquiv (b := b) (s := s) (n := n))
  intro Y
  rw [iidColumnSampleLaw_weight_eq_iidArrayLaw_weight hb Y]
  rfl

/-! ## The iid comparison error at the fill/thin scale -/

/-- One nested iid column, flattened to its `s*b` physical coordinates. -/
def flatYVector (Y : NestedY b s) : EVec (s * b) :=
  WithLp.toLp 2 (fun r => flatYValue Y r)

/-- The flattened iid column multiplied by the exact fill/thin inverse
barycenter coefficient. -/
def exactScaledFlatYVector (hb : 0 < b) (Y : NestedY b s) : EVec (s * b) :=
  WithLp.toLp 2 (fun r => exactScale (s := s) hb * flatYValue Y r)

@[simp] theorem flatYVector_apply (Y : NestedY b s) (r : Fin (s * b)) :
    flatYVector Y r = flatYValue Y r := rfl

@[simp] theorem exactScaledFlatYVector_apply (hb : 0 < b)
    (Y : NestedY b s) (r : Fin (s * b)) :
    exactScaledFlatYVector hb Y r =
      exactScale (s := s) hb * flatYValue Y r := rfl

/-- The hollow iid Gram error with the genuine exact-`s` coupling scale on
each whole column.  It is expressed through the existing block-first error so
the already-proved iid/Fock bridge can be reused literally. -/
def exactScaledIIDError (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) : Matrix (Fin d) (Fin d) ℝ :=
  exactScale (s := s) hb ^ 2 • iidVectorError F (toYArray Y)

/-- A flattened inner product is the sum of its block inner products. -/
theorem flatYVector_inner_eq_sum_blocks (Y Z : NestedY b s) :
    inner ℝ (flatYVector Y) (flatYVector Z) =
      ∑ g, inner ℝ (unscaledYVector (Y g)) (unscaledYVector (Z g)) := by
  simp only [PiLp.inner_apply, Real.inner_apply, flatYVector_apply,
    unscaledYVector_apply, flatYValue]
  calc
    (∑ r : Fin (s * b),
        yValue (flatOutcome Y r) * yValue (flatOutcome Z r)) =
        ∑ ga : Fin s × Fin b,
          yValue (flatOutcome Y (finProdFinEquiv ga)) *
            yValue (flatOutcome Z (finProdFinEquiv ga)) := by
      exact (finProdFinEquiv.sum_comp (fun r : Fin (s * b) =>
        yValue (flatOutcome Y r) * yValue (flatOutcome Z r))).symm
    _ = ∑ g : Fin s, ∑ a : Fin b,
          yValue (Y g a) * yValue (Z g a) := by
      rw [Fintype.sum_prod_type]
      simp only [flatOutcome_pair]

/-- Scaling both flattened columns contributes `exactScale²`. -/
theorem exactScaledFlatYVector_inner (hb : 0 < b)
    (Y Z : NestedY b s) :
    inner ℝ (exactScaledFlatYVector hb Y) (exactScaledFlatYVector hb Z) =
      exactScale (s := s) hb ^ 2 * inner ℝ (flatYVector Y) (flatYVector Z) := by
  simp only [PiLp.inner_apply, Real.inner_apply,
    exactScaledFlatYVector_apply, flatYVector_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The column-first scaled error is exactly a scalar multiple of the existing
block-first iid error. -/
theorem exactScaledIIDError_eq_smul (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) :
    exactScaledIIDError hb F Y =
      exactScale (s := s) hb ^ 2 • iidVectorError F (toYArray Y) := by
  rfl

/-- The scaled iid comparison error is real symmetric. -/
theorem exactScaledIIDError_symmetric (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) :
    (exactScaledIIDError hb F Y).transpose = exactScaledIIDError hb F Y := by
  rw [exactScaledIIDError_eq_smul]
  ext a c
  simp only [Matrix.transpose_apply, Matrix.smul_apply]
  have h := congrFun (congrFun
    (iidVectorError_symmetric F (toYArray Y)) a) c
  simp only [Matrix.transpose_apply] at h
  rw [h]

/-- The exact hollow error, grouped into the same `s` blocks as the iid
comparison.  The following theorem proves this is only a reindexing of the
physical-row formula from `UniformExactSModel`. -/
def groupedExactError (F : Frame n d) (X : ExactSample (s * b) s n) :
    Matrix (Fin d) (Fin d) ℝ := fun a c =>
  (1 / (s : ℝ)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
    (∑ g, ∑ q, columnValue (X i) (finProdFinEquiv (g, q)) *
      columnValue (X j) (finProdFinEquiv (g, q))) * F.u i a * F.u j c

/-- Grouping physical rows into blocks changes no matrix entry. -/
theorem groupedExactError_eq_hollow (F : Frame n d)
    (X : ExactSample (s * b) s n) :
    groupedExactError F X = hollowGram F X := by
  ext a c
  simp only [groupedExactError, hollowGram]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hrows :
    (∑ g : Fin s, ∑ q : Fin b,
        columnValue (X i) (finProdFinEquiv (g, q)) *
          columnValue (X j) (finProdFinEquiv (g, q))) =
        ∑ z : Fin s × Fin b,
          columnValue (X i) (finProdFinEquiv z) *
            columnValue (X j) (finProdFinEquiv z) := by
      rw [Fintype.sum_prod_type]
  calc
    (∑ g : Fin s, ∑ q : Fin b,
        columnValue (X i) (finProdFinEquiv (g, q)) *
          columnValue (X j) (finProdFinEquiv (g, q))) * F.u i a * F.u j c =
        (∑ z : Fin s × Fin b,
          columnValue (X i) (finProdFinEquiv z) *
            columnValue (X j) (finProdFinEquiv z)) * F.u i a * F.u j c := by
      rw [hrows]
    _ = (∑ r : Fin (s * b),
          columnValue (X i) r * columnValue (X j) r) * F.u i a * F.u j c := by
      rw [finProdFinEquiv.sum_comp (fun r : Fin (s * b) =>
        columnValue (X i) r * columnValue (X j) r)]

/-- Entrywise block-grouped expansion of the scaled iid error. -/
theorem exactScaledIIDError_apply_grouped (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) (a c : Fin d) :
    exactScaledIIDError hb F Y a c =
      (1 / (s : ℝ)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (∑ g, exactScale (s := s) hb ^ 2 *
          inner ℝ (unscaledYVector (Y i g))
            (unscaledYVector (Y j g))) * F.u i a * F.u j c := by
  simp only [exactScaledIIDError, iidVectorError, Matrix.smul_apply,
    Matrix.sum_apply, ParsevalFrame.outer_apply, smul_eq_mul, toYArray]
  ring_nf
  have hreorder :
      (∑ g : Fin s, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g)) *
          F.u i a * F.u j c) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (∑ g : Fin s,
          inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g))) *
          F.u i a * F.u j c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hreorder]
  have hfactor :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (∑ g : Fin s, exactScale (s := s) hb ^ 2 *
            inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g))) *
          F.u i a * F.u j c) =
      exactScale (s := s) hb ^ 2 *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (∑ g : Fin s,
            inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g))) *
            F.u i a * F.u j c := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfactor]
  ring

/-! ## Independent-column disintegration -/

/-- Given the exact columns, the coupled iid columns are conditionally
independent. -/
def conditionalSampleLaw (hb : 0 < b) (hs : 0 < s)
    (X : ExactSample (s * b) s n) : FiniteLaw (IidColumnSample b s n) :=
  FiniteLaw.independentProduct (fun i => conditionalYLaw hb hs (X i))

@[simp] theorem conditionalSampleLaw_weight (hb : 0 < b) (hs : 0 < s)
    (X : ExactSample (s * b) s n) (Y : IidColumnSample b s n) :
    (conditionalSampleLaw hb hs X).weight Y =
      ∏ i, (conditionalYLaw hb hs (X i)).weight (Y i) := rfl

/-- First draw independent uniform exact-`s` columns and then their
conditionally independent iid partners. -/
def conditionalSampleMixtureLaw (hb : 0 < b) (hs : 0 < s) :
    FiniteLaw (IidColumnSample b s n) where
  weight Y := ∑ X,
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).weight X *
      (conditionalSampleLaw hb hs X).weight Y
  weight_nonneg Y := Finset.sum_nonneg fun X _ =>
    mul_nonneg
      ((exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).weight_nonneg X)
      ((conditionalSampleLaw hb hs X).weight_nonneg Y)
  sum_weight := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (conditionalSampleLaw hb hs _).sum_weight,
      mul_one]
    exact (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).sum_weight

@[simp] theorem conditionalSampleMixtureLaw_weight
    (hb : 0 < b) (hs : 0 < s) (Y : IidColumnSample b s n) :
    (conditionalSampleMixtureLaw (n := n) hb hs).weight Y =
      ∑ X, (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).weight X *
        (conditionalSampleLaw hb hs X).weight Y := rfl

/-- The independent-column conditional mixture is pointwise exactly the iid
column law. -/
theorem conditionalSampleMixtureLaw_weight_eq_iidColumnSampleLaw_weight
    (hb : 0 < b) (hs : 0 < s) (Y : IidColumnSample b s n) :
    (conditionalSampleMixtureLaw (n := n) hb hs).weight Y =
      (iidColumnSampleLaw hb s n).weight Y := by
  simp only [conditionalSampleMixtureLaw_weight,
    exactSampleLaw, FiniteLaw.independentProduct_weight,
    conditionalSampleLaw_weight, iidColumnSampleLaw_weight]
  simp_rw [← Finset.prod_mul_distrib]
  calc
    (∑ X : ExactSample (s * b) s n,
        ∏ i : Fin n,
          (exactColumnLaw (exactS_le_rows (s := s) hb)).weight (X i) *
            (conditionalYLaw hb hs (X i)).weight (Y i)) =
        ∏ i : Fin n, ∑ x : ExactColumn (s * b) s,
          (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
            (conditionalYLaw hb hs x).weight (Y i) := by
      exact (Fintype.prod_sum (fun i (x : ExactColumn (s * b) s) =>
        (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
          (conditionalYLaw hb hs x).weight (Y i))).symm
    _ = ∏ i : Fin n, (nestedYLaw hb s).weight (Y i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact conditionalYLaw_mixture hb hs (Y i)

/-- Expectation under the mixture is iterated expectation over exact columns
and then their conditional iid partners. -/
theorem conditionalSampleMixtureLaw_expect_eq_iterated
    (hb : 0 < b) (hs : 0 < s) (f : IidColumnSample b s n → ℝ) :
    (conditionalSampleMixtureLaw (n := n) hb hs).expect f =
      (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
        (fun X => (conditionalSampleLaw hb hs X).expect f) := by
  simp only [FiniteLaw.expect, conditionalSampleMixtureLaw_weight]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

/-- Every observable has its iid expectation under the explicit conditional
mixture. -/
theorem conditionalSampleMixtureLaw_expect_eq_iidColumnSampleLaw_expect
    (hb : 0 < b) (hs : 0 < s) (f : IidColumnSample b s n → ℝ) :
    (conditionalSampleMixtureLaw (n := n) hb hs).expect f =
      (iidColumnSampleLaw hb s n).expect f := by
  rw [FiniteLaw.expect, FiniteLaw.expect]
  apply Finset.sum_congr rfl
  intro Y _
  rw [conditionalSampleMixtureLaw_weight_eq_iidColumnSampleLaw_weight hb hs Y]

/-! ## Conditional matrix barycenter -/

/-- At two distinct columns, conditional independence and the one-column
barycenter identity recover the exact blockwise cross inner product. -/
theorem conditional_cross_inner_block
    (hb : 0 < b) (hs : 0 < s) (X : ExactSample (s * b) s n)
    {i j : Fin n} (hij : i ≠ j) (g : Fin s) :
    (conditionalSampleLaw hb hs X).expect (fun Y =>
      exactScale (s := s) hb ^ 2 *
        inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g))) =
      ∑ a : Fin b,
        columnValue (X i) (finProdFinEquiv (g, a)) *
          columnValue (X j) (finProdFinEquiv (g, a)) := by
  let scale := exactScale (s := s) hb
  calc
    (conditionalSampleLaw hb hs X).expect (fun Y =>
        scale ^ 2 *
          inner ℝ (unscaledYVector (Y i g)) (unscaledYVector (Y j g))) =
        (conditionalSampleLaw hb hs X).expect (fun Y =>
          ∑ a : Fin b,
            (scale * flatYValue (Y i) (finProdFinEquiv (g, a))) *
              (scale * flatYValue (Y j) (finProdFinEquiv (g, a)))) := by
      apply (conditionalSampleLaw hb hs X).expect_congr
      intro Y
      simp only [PiLp.inner_apply, Real.inner_apply,
        unscaledYVector_apply, flatYValue, flatOutcome_pair]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [scale]
      ring
    _ = ∑ a : Fin b,
        (conditionalSampleLaw hb hs X).expect (fun Y =>
          (scale * flatYValue (Y i) (finProdFinEquiv (g, a))) *
            (scale * flatYValue (Y j) (finProdFinEquiv (g, a)))) := by
      exact expect_fintype_sum (conditionalSampleLaw hb hs X) _
    _ = ∑ a : Fin b,
        (conditionalYLaw hb hs (X i)).expect (fun y =>
          scale * flatYValue y (finProdFinEquiv (g, a))) *
        (conditionalYLaw hb hs (X j)).expect (fun y =>
          scale * flatYValue y (finProdFinEquiv (g, a))) := by
      apply Finset.sum_congr rfl
      intro a _
      exact expect_two_coordinates
        (mu := fun k : Fin n => conditionalYLaw hb hs (X k)) hij
        (fun y => scale * flatYValue y (finProdFinEquiv (g, a)))
        (fun y => scale * flatYValue y (finProdFinEquiv (g, a)))
    _ = ∑ a : Fin b,
        columnValue (X i) (finProdFinEquiv (g, a)) *
          columnValue (X j) (finProdFinEquiv (g, a)) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [scale]
      rw [conditional_scaled_barycenter_coordinate hb hs,
        conditional_scaled_barycenter_coordinate hb hs]

/-- The conditional entrywise matrix expectation of the scaled iid error is
the grouped exact hollow error. -/
theorem conditional_matrix_transfer
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (X : ExactSample (s * b) s n) :
    matrixExpectation (conditionalSampleLaw hb hs X)
        (exactScaledIIDError hb F) = groupedExactError F X := by
  ext a c
  simp only [matrixExpectation, groupedExactError]
  simp_rw [exactScaledIIDError_apply_grouped hb F]
  rw [FiniteLaw.expect_smul]
  congr 1
  rw [expect_fintype_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [expect_mul_const]
  rw [expect_mul_const]
  rw [expect_fintype_sum]
  apply congrArg (fun z : ℝ => z * F.u i a * F.u j c)
  apply Finset.sum_congr rfl
  intro g _
  exact conditional_cross_inner_block hb hs X
    (Ne.symm (Finset.mem_erase.mp hj).1) g

/-- Therefore the scaled iid conditional barycenter is the actual exact-`s`
Gram error, using pointwise hollowness of the exact-s sketch. -/
theorem conditional_matrix_transfer_gramError
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (X : ExactSample (s * b) s n) :
    matrixExpectation (conditionalSampleLaw hb hs X)
        (exactScaledIIDError hb F) = gramError F X := by
  rw [conditional_matrix_transfer hb hs F X,
    groupedExactError_eq_hollow F X, gramError_eq_hollow F X hs]

/-! ## Symmetric-matrix wrappers for Jensen -/

/-- The actual exact-`s` Gram error as an element of the real vector space of
symmetric matrices. -/
def exactSymmetricError (F : Frame n d) (X : ExactSample (s * b) s n) :
    SymmetricMatrix d :=
  ⟨gramError F X,
    Matrix.isHermitian_iff_isSymm.mp (gramError_isHermitian F X)⟩

/-- The scaled iid comparison error in the same vector space. -/
def exactScaledIIDSymmetricError (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) : SymmetricMatrix d :=
  ⟨exactScaledIIDError hb F Y, exactScaledIIDError_symmetric hb F Y⟩

/-- The subtype barycenter is the entrywise matrix expectation. -/
theorem coe_barycenter_exactScaledIID
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (X : ExactSample (s * b) s n) :
    ((barycenter (conditionalSampleLaw hb hs X)
        (exactScaledIIDSymmetricError hb F) : SymmetricMatrix d) :
      Matrix (Fin d) (Fin d) ℝ) =
      matrixExpectation (conditionalSampleLaw hb hs X)
        (exactScaledIIDError hb F) := by
  ext a c
  simp only [barycenter, matrixExpectation, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, Matrix.sum_apply, Matrix.smul_apply,
    exactScaledIIDSymmetricError, FiniteLaw.expect, smul_eq_mul]

/-- The conditional symmetric-matrix barycenter is the actual exact-`s`
error. -/
theorem barycenter_exactScaledIID_eq_exact
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (X : ExactSample (s * b) s n) :
    barycenter (conditionalSampleLaw hb hs X)
        (exactScaledIIDSymmetricError hb F) = exactSymmetricError F X := by
  apply Subtype.ext
  rw [coe_barycenter_exactScaledIID hb hs F X]
  exact conditional_matrix_transfer_gramError hb hs F X

/-- Pointwise conditional Jensen on the genuine vector space of symmetric
matrices. -/
theorem conditional_convex_order
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (X : ExactSample (s * b) s n)
    (Phi : SymmetricMatrix d → ℝ) (hPhi : ConvexOn ℝ Set.univ Phi) :
    Phi (exactSymmetricError F X) ≤
      (conditionalSampleLaw hb hs X).expect
        (fun Y => Phi (exactScaledIIDSymmetricError hb F Y)) := by
  rw [← barycenter_exactScaledIID_eq_exact hb hs F X]
  exact finite_jensen (conditionalSampleLaw hb hs X)
    (exactScaledIIDSymmetricError hb F) Phi hPhi

/-- Unconditional convex order from independent uniform signed exact-`s`
columns to independent iid ternary columns. -/
theorem unconditional_convex_order
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d)
    (Phi : SymmetricMatrix d → ℝ) (hPhi : ConvexOn ℝ Set.univ Phi) :
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
        (fun X => Phi (exactSymmetricError F X)) ≤
      (iidColumnSampleLaw hb s n).expect
        (fun Y => Phi (exactScaledIIDSymmetricError hb F Y)) := by
  calc
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
        (fun X => Phi (exactSymmetricError F X)) ≤
        (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
          (fun X => (conditionalSampleLaw hb hs X).expect
            (fun Y => Phi (exactScaledIIDSymmetricError hb F Y))) := by
      apply FiniteLaw.expect_mono
      intro X
      exact conditional_convex_order hb hs F X Phi hPhi
    _ = (conditionalSampleMixtureLaw (n := n) hb hs).expect
        (fun Y => Phi (exactScaledIIDSymmetricError hb F Y)) :=
      (conditionalSampleMixtureLaw_expect_eq_iterated hb hs
        (fun Y => Phi (exactScaledIIDSymmetricError hb F Y))).symm
    _ = (iidColumnSampleLaw hb s n).expect
        (fun Y => Phi (exactScaledIIDSymmetricError hb F Y)) :=
      conditionalSampleMixtureLaw_expect_eq_iidColumnSampleLaw_expect
        hb hs (fun Y => Phi (exactScaledIIDSymmetricError hb F Y))

/-! ## Exact trace-moment bridge to the finite-Fock iid law -/

/-- Scaling both iid columns by `exactScale` contributes
`exactScale^(4q)` to the `2q` trace power. -/
theorem exactScaledIIDError_trace_even (hb : 0 < b) (F : Frame n d)
    (Y : IidColumnSample b s n) (q : ℕ) :
    ((exactScaledIIDError hb F Y) ^ (2 * q)).trace =
      exactScale (s := s) hb ^ (4 * q) *
        ((iidVectorError F (toYArray Y)) ^ (2 * q)).trace := by
  rw [exactScaledIIDError_eq_smul, MomentTransfer.trace_pow_smul]
  congr 1
  rw [← pow_mul]
  congr 1
  omega

/-- The unscaled column-first iid trace moment is exactly the existing
product-Fock trace moment. -/
theorem iidColumn_trace_moment_eq_product
    (hs : 0 < s) (hb : 1 < b) (F : Frame n d) (q : ℕ) :
    (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
        (fun Y => ((iidVectorError F (toYArray Y)) ^ (2 * q)).trace) =
      (iidLaw b hb (s * b) n).expect
        (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) := by
  calc
    (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
        (fun Y => ((iidVectorError F (toYArray Y)) ^ (2 * q)).trace) =
        (iidArrayLaw (lt_trans Nat.zero_lt_one hb) s n).expect
          (fun y => ((iidVectorError F y) ^ (2 * q)).trace) :=
      iidColumnSampleLaw_expect_toYArray_eq_iidArrayLaw_expect
        (lt_trans Nat.zero_lt_one hb)
        (fun y => ((iidVectorError F y) ^ (2 * q)).trace)
    _ = (iidLaw b hb (s * b) n).expect
        (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) :=
      MomentTransfer.iid_trace_moment_eq_product hs hb F q

/-- The scaled iid trace moment is exactly the product-Fock moment times the
genuine fill/thin coefficient. -/
theorem exactScaledIID_trace_moment_eq_product
    (hs : 0 < s) (hb : 1 < b) (F : Frame n d) (q : ℕ) :
    (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
        (fun Y => ((exactScaledIIDError (lt_trans Nat.zero_lt_one hb) F Y) ^
          (2 * q)).trace) =
      exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ (4 * q) *
        (iidLaw b hb (s * b) n).expect
          (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) := by
  calc
    (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
        (fun Y => ((exactScaledIIDError (lt_trans Nat.zero_lt_one hb) F Y) ^
          (2 * q)).trace) =
        (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
          (fun Y => exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^
            (4 * q) * ((iidVectorError F (toYArray Y)) ^ (2 * q)).trace) := by
      apply (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect_congr
      intro Y
      exact exactScaledIIDError_trace_even
        (lt_trans Nat.zero_lt_one hb) F Y q
    _ = exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ (4 * q) *
        (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
          (fun Y => ((iidVectorError F (toYArray Y)) ^ (2 * q)).trace) := by
      exact FiniteLaw.expect_smul _ _ _
    _ = exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ (4 * q) *
        (iidLaw b hb (s * b) n).expect
          (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) := by
      rw [iidColumn_trace_moment_eq_product hs hb F q]

/-- Convexity of the even trace power instantiates the unconditional exact-s
convex order. -/
theorem unconditional_trace_moment_order
    (hb : 0 < b) (hs : 0 < s) (F : Frame n d) (q : ℕ) :
    (exactSampleLaw (n := n) (exactS_le_rows (s := s) hb)).expect
        (fun X => ((gramError F X) ^ (2 * q)).trace) ≤
      (iidColumnSampleLaw hb s n).expect
        (fun Y => ((exactScaledIIDError hb F Y) ^ (2 * q)).trace) := by
  simpa [TracePowerConvexity.traceEvenPower, exactSymmetricError,
    exactScaledIIDSymmetricError] using
      (unconditional_convex_order hb hs F
        (TracePowerConvexity.traceEvenPower (d := d) q)
        (TracePowerConvexity.convexOn_traceEvenPower d q))

/-- Distribution-level exact-s trace-moment bridge to the product-Fock iid
law.  The premise is only `s>0`, `b>1`; all laws and independence are explicit. -/
theorem exactS_trace_moment_le_scaled_product
    (hs : 0 < s) (hb : 1 < b) (F : Frame n d) (q : ℕ) :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := s) (lt_trans Nat.zero_lt_one hb))).expect
        (fun X => ((gramError F X) ^ (2 * q)).trace) ≤
      exactScale (s := s) (lt_trans Nat.zero_lt_one hb) ^ (4 * q) *
        (iidLaw b hb (s * b) n).expect
          (fun omega => ((iidGramError b F omega) ^ (2 * q)).trace) := by
  calc
    _ ≤ (iidColumnSampleLaw (lt_trans Nat.zero_lt_one hb) s n).expect
        (fun Y => ((exactScaledIIDError (lt_trans Nat.zero_lt_one hb) F Y) ^
          (2 * q)).trace) :=
      unconditional_trace_moment_order
        (lt_trans Nat.zero_lt_one hb) hs F q
    _ = _ := exactScaledIID_trace_moment_eq_product hs hb F q

end

end SparseFock.UniformExactS
