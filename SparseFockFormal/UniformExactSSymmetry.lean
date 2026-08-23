import SparseFockFormal.UniformExactSCoupling
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Signed-permutation symmetry of the exact-s fill/thin coupling

Signed coordinate permutations act simultaneously on iid ternary columns and
on signed exact-support columns.  They preserve the iid mass, support size,
and the fill/thin compatibility relation.  This is the finite symmetry used
to identify the exact-column marginal without binomial-coefficient algebra.
-/

open scoped BigOperators

namespace SparseFock.UniformExactS

open SparseIIDCoupling SparseStackModel

noncomputable section

/-! ## The signed coordinate action -/

/-- Multiplication in the two-point sign group. -/
def signMul : Sign → Sign → Sign
  | .plus, e => e
  | .minus, .plus => .minus
  | .minus, .minus => .plus

@[simp] theorem signMul_plus_left (e : Sign) : signMul .plus e = e := rfl

@[simp] theorem signMul_plus_right (e : Sign) : signMul e .plus = e := by
  cases e <;> rfl

@[simp] theorem signMul_self (e : Sign) : signMul e e = .plus := by
  cases e <;> rfl

@[simp] theorem signMul_assoc (e f g : Sign) :
    signMul (signMul e f) g = signMul e (signMul f g) := by
  cases e <;> cases f <;> cases g <;> rfl

@[simp] theorem signMul_left_cancel_self (e f : Sign) :
    signMul e (signMul e f) = f := by
  cases e <;> cases f <;> rfl

@[simp] theorem signMul_right_cancel_self (e f : Sign) :
    signMul (signMul e f) f = e := by
  cases e <;> cases f <;> rfl

@[simp] theorem signMul_val (e f : Sign) :
    (signMul e f).val = e.val * f.val := by
  cases e <;> cases f <;> norm_num [signMul, Sign.val]

/-- The action of a sign on a ternary atom. -/
def actOutcome : Sign → EtaOutcome → EtaOutcome
  | .plus, z => z
  | .minus, z => negateOutcome z

@[simp] theorem actOutcome_plus (z : EtaOutcome) : actOutcome .plus z = z := rfl

@[simp] theorem actOutcome_involutive (e : Sign) (z : EtaOutcome) :
    actOutcome e (actOutcome e z) = z := by
  cases e <;> simp [actOutcome]

@[simp] theorem actOutcome_signMul (e f : Sign) (z : EtaOutcome) :
    actOutcome (signMul e f) z = actOutcome e (actOutcome f z) := by
  cases e <;> cases f <;> simp [signMul, actOutcome]

@[simp] theorem actOutcome_eq_zero_iff (e : Sign) (z : EtaOutcome) :
    actOutcome e z = .zero ↔ z = .zero := by
  cases e <;> cases z <;> simp [actOutcome, negateOutcome]

@[simp] theorem actOutcome_ne_zero_iff (e : Sign) (z : EtaOutcome) :
    actOutcome e z ≠ .zero ↔ z ≠ .zero := by
  rw [ne_eq, ne_eq, not_congr (actOutcome_eq_zero_iff e z)]

@[simp] theorem yValue_actOutcome (e : Sign) (z : EtaOutcome) :
    yValue (actOutcome e z) = e.val * yValue z := by
  cases e <;> cases z <;> norm_num [actOutcome, negateOutcome, yValue, Sign.val]

@[simp] theorem outcomeOfSign_signMul (e f : Sign) :
    outcomeOfSign (signMul e f) = actOutcome e (outcomeOfSign f) := by
  cases e <;> cases f <;> rfl

theorem mass_actOutcome (b : ℕ) (e : Sign) (z : EtaOutcome) :
    TernaryJacobi.mass b (actOutcome e z) = TernaryJacobi.mass b z := by
  cases e
  · rfl
  · exact mass_negateOutcome b z

/-! ## Simultaneous action on iid and exact columns -/

/-- Apply a signed coordinate permutation to a nested iid column. -/
def transformY {b s : ℕ} (pi : Equiv.Perm (Fin (s * b)))
    (eps : Fin (s * b) → Sign) (y : NestedY b s) : NestedY b s :=
  fun g a =>
    actOutcome (eps (finProdFinEquiv (g, a)))
      (flatOutcome y (pi.symm (finProdFinEquiv (g, a))))

@[simp] theorem flatOutcome_transformY {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) (r : Fin (s * b)) :
    flatOutcome (transformY pi eps y) r =
      actOutcome (eps r) (flatOutcome y (pi.symm r)) := by
  obtain ⟨g, a⟩ := finProdFinEquiv.surjective r
  subst r
  rw [flatOutcome_pair]
  rfl

/-- The inverse mask for a signed coordinate permutation. -/
def inverseMask {m : ℕ} (pi : Equiv.Perm (Fin m))
    (eps : Fin m → Sign) : Fin m → Sign :=
  fun r => eps (pi r)

@[simp] theorem transformY_inverse_left {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    transformY pi.symm (inverseMask pi eps) (transformY pi eps y) = y := by
  funext g a
  have h := flatOutcome_transformY pi.symm (inverseMask pi eps)
    (transformY pi eps y) (finProdFinEquiv (g, a))
  simpa [inverseMask] using h

@[simp] theorem transformY_inverse_right {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    transformY pi eps (transformY pi.symm (inverseMask pi eps) y) = y := by
  funext g a
  have h := flatOutcome_transformY pi eps
    (transformY pi.symm (inverseMask pi eps) y) (finProdFinEquiv (g, a))
  simpa [inverseMask] using h

/-- Signed coordinate permutations are equivalences of iid outcomes. -/
def transformYEquiv {b s : ℕ} (pi : Equiv.Perm (Fin (s * b)))
    (eps : Fin (s * b) → Sign) : NestedY b s ≃ NestedY b s where
  toFun := transformY pi eps
  invFun := transformY pi.symm (inverseMask pi eps)
  left_inv := transformY_inverse_left pi eps
  right_inv := transformY_inverse_right pi eps

/-- Apply the underlying coordinate permutation to an exact support. -/
def transformSupport {m s : ℕ} (pi : Equiv.Perm (Fin m))
    (S : ExactSupport m s) : ExactSupport m s :=
  ⟨(S : Finset (Fin m)).map pi.toEmbedding, by simpa using S.prop⟩

@[simp] theorem mem_transformSupport {m s : ℕ} (pi : Equiv.Perm (Fin m))
    (S : ExactSupport m s) (r : Fin m) :
    r ∈ (transformSupport pi S : Finset (Fin m)) ↔ pi.symm r ∈ (S : Finset (Fin m)) := by
  simp [transformSupport]

/-- Apply a signed coordinate permutation to an exact column. -/
def transformColumn {m s : ℕ} (pi : Equiv.Perm (Fin m))
    (eps : Fin m → Sign) (x : ExactColumn m s) : ExactColumn m s :=
  (transformSupport pi x.1, fun r => signMul (eps r) (x.2 (pi.symm r)))

@[simp] theorem columnValue_transformColumn {m s : ℕ}
    (pi : Equiv.Perm (Fin m)) (eps : Fin m → Sign)
    (x : ExactColumn m s) (r : Fin m) :
    columnValue (transformColumn pi eps x) r =
      (eps r).val * columnValue x (pi.symm r) := by
  classical
  by_cases hr : pi.symm r ∈ x.1
  · have hrt : r ∈ (transformColumn pi eps x).1 := by
      exact Set.powersetCard.mem_coe_iff.mp
        ((mem_transformSupport pi x.1 r).mpr
          (Set.powersetCard.mem_coe_iff.mpr hr))
    rw [columnValue_of_mem _ hrt, columnValue_of_mem x hr]
    exact signMul_val _ _
  · have hrt : r ∉ (transformColumn pi eps x).1 := by
      intro h
      apply hr
      exact Set.powersetCard.mem_coe_iff.mp
        ((mem_transformSupport pi x.1 r).mp
          (Set.powersetCard.mem_coe_iff.mpr h))
    rw [columnValue_of_notMem _ hrt, columnValue_of_notMem x hr]
    ring

@[simp] theorem transformColumn_inverse_left {m s : ℕ}
    (pi : Equiv.Perm (Fin m)) (eps : Fin m → Sign)
    (x : ExactColumn m s) :
    transformColumn pi.symm (inverseMask pi eps) (transformColumn pi eps x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    ext r
    simp [transformColumn, transformSupport]
  · funext r
    simp [transformColumn, inverseMask]

@[simp] theorem transformColumn_inverse_right {m s : ℕ}
    (pi : Equiv.Perm (Fin m)) (eps : Fin m → Sign)
    (x : ExactColumn m s) :
    transformColumn pi eps
      (transformColumn pi.symm (inverseMask pi eps) x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    ext r
    simp [transformColumn, transformSupport]
  · funext r
    simp [transformColumn, inverseMask]

/-- Signed coordinate permutations are equivalences of exact columns. -/
def transformColumnEquiv {m s : ℕ} (pi : Equiv.Perm (Fin m))
    (eps : Fin m → Sign) : ExactColumn m s ≃ ExactColumn m s where
  toFun := transformColumn pi eps
  invFun := transformColumn pi.symm (inverseMask pi eps)
  left_inv := transformColumn_inverse_left pi eps
  right_inv := transformColumn_inverse_right pi eps

/-! ## Preservation of the iid mass and fill/thin geometry -/

theorem nestedYLaw_weight_eq_flat_prod {b s : ℕ} (hb : 0 < b)
    (y : NestedY b s) :
    (nestedYLaw hb s).weight y =
      ∏ r : Fin (s * b), TernaryJacobi.mass b (flatOutcome y r) := by
  rw [nestedYLaw_weight]
  simp_rw [yVectorLaw_weight]
  calc
    (∏ g : Fin s, ∏ a : Fin b, TernaryJacobi.mass b (y g a)) =
        ∏ ga : Fin s × Fin b, TernaryJacobi.mass b (y ga.1 ga.2) :=
      (Fintype.prod_prod_type
        (fun ga : Fin s × Fin b => TernaryJacobi.mass b (y ga.1 ga.2))).symm
    _ = ∏ ga : Fin s × Fin b,
        TernaryJacobi.mass b (flatOutcome y (finProdFinEquiv ga)) := by
      apply Finset.prod_congr rfl
      intro ga _
      rw [flatOutcome_pair]
    _ = ∏ r : Fin (s * b), TernaryJacobi.mass b (flatOutcome y r) :=
      finProdFinEquiv.prod_comp
        (fun r : Fin (s * b) => TernaryJacobi.mass b (flatOutcome y r))

theorem nestedYLaw_weight_transformY {b s : ℕ} (hb : 0 < b)
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    (nestedYLaw hb s).weight (transformY pi eps y) =
      (nestedYLaw hb s).weight y := by
  rw [nestedYLaw_weight_eq_flat_prod hb, nestedYLaw_weight_eq_flat_prod hb]
  simp_rw [flatOutcome_transformY, mass_actOutcome]
  exact pi.symm.prod_comp
    (fun r : Fin (s * b) => TernaryJacobi.mass b (flatOutcome y r))

theorem flatSupport_transformY {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    flatSupport (transformY pi eps y) =
      (flatSupport y).map pi.toEmbedding := by
  ext r
  simp [flatSupport, flatOutcome_transformY]

@[simp] theorem totalSupport_transformY {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    totalSupport (transformY pi eps y) = totalSupport y := by
  rw [totalSupport, totalSupport, flatSupport_transformY]
  simp

/-- Compatibility is invariant under simultaneous signed permutations. -/
theorem compatible_transform_iff {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) (x : ExactColumn (s * b) s) :
    Compatible (transformY pi eps y) (transformColumn pi eps x) ↔
      Compatible y x := by
  classical
  rw [Compatible, Compatible, totalSupport_transformY]
  split_ifs with hlarge
  · constructor
    · rintro ⟨hsub, hsign⟩
      constructor
      · intro r hr
        have hmap : pi r ∈
            ((transformColumn pi eps x).1 : Finset (Fin (s * b))) := by
          simpa [transformColumn] using hr
        have hy := hsub hmap
        simpa [flatSupport_transformY] using hy
      · intro r hr
        have hmap : pi r ∈
            ((transformColumn pi eps x).1 : Finset (Fin (s * b))) := by
          simpa [transformColumn] using hr
        have hs := hsign (pi r) hmap
        have hs' := congrArg (actOutcome (eps (pi r))) hs
        simpa [flatOutcome_transformY, transformColumn] using hs'
    · rintro ⟨hsub, hsign⟩
      constructor
      · intro r hr
        have hr' : pi.symm r ∈ (x.1 : Finset (Fin (s * b))) := by
          simpa [transformColumn] using hr
        have hy := hsub hr'
        simpa [flatSupport_transformY] using hy
      · intro r hr
        have hr' : pi.symm r ∈ (x.1 : Finset (Fin (s * b))) := by
          simpa [transformColumn] using hr
        have hs := hsign (pi.symm r) hr'
        simpa [flatOutcome_transformY, transformColumn] using
          congrArg (actOutcome (eps r)) hs
  · constructor
    · rintro ⟨hsub, hsign⟩
      constructor
      · intro r hr
        have hmap : pi r ∈ flatSupport (transformY pi eps y) := by
          simpa [flatSupport_transformY] using hr
        have hx := hsub hmap
        simpa [transformColumn] using hx
      · intro r hr
        have hmap : pi r ∈ flatSupport (transformY pi eps y) := by
          simpa [flatSupport_transformY] using hr
        have hs := hsign (pi r) hmap
        have hs' := congrArg (actOutcome (eps (pi r))) hs
        simpa [flatOutcome_transformY, transformColumn] using hs'
    · rintro ⟨hsub, hsign⟩
      constructor
      · intro r hr
        have hr' : pi.symm r ∈ flatSupport y := by
          simpa [flatSupport_transformY] using hr
        have hx := hsub hr'
        simpa [transformColumn] using hx
      · intro r hr
        have hr' : pi.symm r ∈ flatSupport y := by
          simpa [flatSupport_transformY] using hr
        have hs := hsign (pi.symm r) hr'
        simpa [flatOutcome_transformY, transformColumn] using
          congrArg (actOutcome (eps r)) hs

/-! ## Kernel weights and induced fiber equivalences -/

/-- Since `Subtype.val` is injective, a pushed uniform compatible-choice law
has exactly one preimage at a compatible column. -/
theorem selectionKernel_weight_of_compatible {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (y : NestedY b s) (x : ExactColumn (s * b) s)
    (hxy : Compatible y x) :
    (selectionKernel hb hs y).weight x =
      1 / (Nat.card (ChoiceColumn y) : ℝ) := by
  classical
  letI : Nonempty (ChoiceColumn y) := choiceColumn_nonempty hb hs y
  let c : ChoiceColumn y := ⟨x, hxy⟩
  rw [selectionKernel, FiniteLaw.map_weight,
    Finset.sum_eq_single c]
  · rw [if_pos (by rfl)]
    change 1 / (Fintype.card (ChoiceColumn y) : ℝ) =
        1 / (Nat.card (ChoiceColumn y) : ℝ)
    rw [Fintype.card_eq_nat_card]
  · intro z _ hz
    have hne : (z : ExactColumn (s * b) s) ≠ x := by
      intro h
      apply hz
      apply Subtype.ext
      exact h
    simp [hne]
  · simp

/-- An incompatible column has no preimage under the compatible-choice map. -/
theorem selectionKernel_weight_of_not_compatible {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (y : NestedY b s) (x : ExactColumn (s * b) s)
    (hxy : ¬ Compatible y x) :
    (selectionKernel hb hs y).weight x = 0 := by
  classical
  letI : Nonempty (ChoiceColumn y) := choiceColumn_nonempty hb hs y
  rw [selectionKernel, FiniteLaw.map_weight]
  apply Finset.sum_eq_zero
  intro z _
  have hne : (z : ExactColumn (s * b) s) ≠ x := by
    intro h
    apply hxy
    simpa [h] using z.prop
  simp [hne]

/-- Simultaneous signed permutation gives an equivalence of compatible-choice
fibers. -/
def transformChoiceEquiv {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    ChoiceColumn y ≃ ChoiceColumn (transformY pi eps y) where
  toFun c := ⟨transformColumn pi eps c.1,
    (compatible_transform_iff pi eps y c.1).2 c.2⟩
  invFun c := ⟨transformColumn pi.symm (inverseMask pi eps) c.1, by
    have hc := (compatible_transform_iff pi.symm (inverseMask pi eps)
      (transformY pi eps y) c.1).2 c.2
    simpa using hc⟩
  left_inv c := by
    apply Subtype.ext
    exact transformColumn_inverse_left pi eps c.1
  right_inv c := by
    apply Subtype.ext
    exact transformColumn_inverse_right pi eps c.1

theorem choiceColumn_card_transform {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) :
    Nat.card (ChoiceColumn (transformY pi eps y)) =
      Nat.card (ChoiceColumn y) := by
  exact (Nat.card_congr (transformChoiceEquiv pi eps y)).symm

theorem selectionKernel_weight_transform {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) (x : ExactColumn (s * b) s) :
    (selectionKernel hb hs (transformY pi eps y)).weight
        (transformColumn pi eps x) =
      (selectionKernel hb hs y).weight x := by
  by_cases hxy : Compatible y x
  · have ht : Compatible (transformY pi eps y)
        (transformColumn pi eps x) :=
      (compatible_transform_iff pi eps y x).2 hxy
    rw [selectionKernel_weight_of_compatible hb hs _ _ ht,
      selectionKernel_weight_of_compatible hb hs _ _ hxy,
      choiceColumn_card_transform]
  · have ht : ¬ Compatible (transformY pi eps y)
        (transformColumn pi eps x) := by
      simpa [compatible_transform_iff pi eps y x] using hxy
    rw [selectionKernel_weight_of_not_compatible hb hs _ _ ht,
      selectionKernel_weight_of_not_compatible hb hs _ _ hxy]

theorem jointColumnLaw_weight_transform {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) (x : ExactColumn (s * b) s) :
    (jointColumnLaw hb hs).weight
        (transformY pi eps y, transformColumn pi eps x) =
      (jointColumnLaw hb hs).weight (y, x) := by
  change (nestedYLaw hb s).weight (transformY pi eps y) *
      (selectionKernel hb hs (transformY pi eps y)).weight
        (transformColumn pi eps x) =
      (nestedYLaw hb s).weight y * (selectionKernel hb hs y).weight x
  rw [nestedYLaw_weight_transformY hb,
    selectionKernel_weight_transform hb hs]

/-! ## Uniform exact-column marginal -/

theorem exactS_le_rows {b s : ℕ} (hb : 0 < b) : s ≤ s * b := by
  nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb)]

/-- Any two literal exact columns are related by a signed row permutation,
including their redundant off-support signs. -/
theorem exists_transformColumn_eq {m s : ℕ}
    (x z : ExactColumn m s) :
    ∃ (pi : Equiv.Perm (Fin m)) (eps : Fin m → Sign),
      transformColumn pi eps x = z := by
  classical
  obtain ⟨pi, hpi⟩ := Equiv.Perm.exists_map_finset_eq
    (x.1 : Finset (Fin m)) (z.1 : Finset (Fin m)) (by
      rw [x.1.prop, z.1.prop])
  let eps : Fin m → Sign := fun r => signMul (z.2 r) (x.2 (pi.symm r))
  refine ⟨pi, eps, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    exact hpi
  · funext r
    simp [transformColumn, eps]

/-- The second-coordinate fiber mass of the joint one-column law. -/
def xMarginal {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) : ℝ :=
  ∑ y, (jointColumnLaw hb hs).weight (y, x)

theorem xMarginal_transform {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (x : ExactColumn (s * b) s) :
    xMarginal hb hs (transformColumn pi eps x) = xMarginal hb hs x := by
  calc
    xMarginal hb hs (transformColumn pi eps x) =
        ∑ y, (jointColumnLaw hb hs).weight
          (y, transformColumn pi eps x) := rfl
    _ = ∑ y, (jointColumnLaw hb hs).weight
          (transformY pi eps y, transformColumn pi eps x) := by
      exact ((transformYEquiv pi eps).sum_comp
        (fun y => (jointColumnLaw hb hs).weight
          (y, transformColumn pi eps x))).symm
    _ = ∑ y, (jointColumnLaw hb hs).weight (y, x) := by
      apply Finset.sum_congr rfl
      intro y _
      exact jointColumnLaw_weight_transform hb hs pi eps y x
    _ = xMarginal hb hs x := rfl

theorem xMarginal_constant {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (x z : ExactColumn (s * b) s) :
    xMarginal hb hs x = xMarginal hb hs z := by
  obtain ⟨pi, eps, h⟩ := exists_transformColumn_eq x z
  rw [← h, xMarginal_transform]

theorem sum_xMarginal {b s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    ∑ x, xMarginal hb hs x = 1 := by
  calc
    (∑ x, xMarginal hb hs x) =
        ∑ y, ∑ x, (jointColumnLaw hb hs).weight (y, x) := by
      simp only [xMarginal]
      exact Finset.sum_comm
    _ = ∑ z : NestedY b s × ExactColumn (s * b) s,
        (jointColumnLaw hb hs).weight z := by
      rw [Fintype.sum_prod_type]
    _ = 1 := (jointColumnLaw hb hs).sum_weight

/-- The fill/thin coupling has the literal uniform signed exact-s marginal. -/
theorem xMarginal_eq_exactColumnWeight {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (x : ExactColumn (s * b) s) :
    xMarginal hb hs x =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x := by
  classical
  letI : Nonempty (ExactColumn (s * b) s) :=
    exactColumnNonempty (exactS_le_rows (s := s) hb)
  have hconst : ∀ z : ExactColumn (s * b) s,
      xMarginal hb hs z = xMarginal hb hs x :=
    fun z => xMarginal_constant hb hs z x
  have hsum : (Fintype.card (ExactColumn (s * b) s) : ℝ) *
      xMarginal hb hs x = 1 := by
    calc
      (Fintype.card (ExactColumn (s * b) s) : ℝ) * xMarginal hb hs x =
          ∑ _z : ExactColumn (s * b) s, xMarginal hb hs x := by simp
      _ = ∑ z : ExactColumn (s * b) s, xMarginal hb hs z := by
        apply Finset.sum_congr rfl
        intro z _
        exact (hconst z).symm
      _ = 1 := sum_xMarginal hb hs
  rw [exactColumnLaw]
  change xMarginal hb hs x = 1 / (Fintype.card (ExactColumn (s * b) s) : ℝ)
  apply (eq_div_iff (by positivity :
    (Fintype.card (ExactColumn (s * b) s) : ℝ) ≠ 0)).2
  nlinarith

/-- The first-coordinate marginal is the nested iid law, directly from the
fact that every selection kernel has total mass one. -/
theorem jointColumn_y_marginal {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (y : NestedY b s) :
    (∑ x, (jointColumnLaw hb hs).weight (y, x)) =
      (nestedYLaw hb s).weight y := by
  change (∑ x, (nestedYLaw hb s).weight y *
    (selectionKernel hb hs y).weight x) = _
  rw [← Finset.mul_sum, (selectionKernel hb hs y).sum_weight, mul_one]

end

end SparseFock.UniformExactS
