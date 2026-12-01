/-!
# Formal Resolution of Mathematical Obstructions in Non-BPS Brane SUSY-Breaking Cosmological Constant Scenarios (ARXP-30037)

Formalizes and proves the mathematical necessity conditions, classical compactification obstructions,
one-loop supergravity supertrace / AdS no-go theorems, Kaluza-Klein tower amplification bounds,
discrete 1D Schrödinger toy-model sign analysis, and short-distance gravity exclusion bounds for **ARXP-30037**:
Christof Schmidhuber, *"Brane Supersymmetry Breaking and the Cosmological Constant: Open Problems"*,
CERN-TH/2001-087, `arXiv:hep-th/0104131v1`.

Zero external imports (pure Lean 4.36.0 core), zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace BraneCC

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total x 0 with
  | inl h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  | inr h => exact Int.mul_nonneg h h

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := by
  change ((a * b : Nat) : Int) = (a : Int) * (b : Int)
  exact Int.natCast_mul a b

private theorem list_len_pos {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons _ _ => simp

/-! ## Section 1: Exact Rational Arithmetic (`Q`), List Sums, Lagrange Identity, and Finite Jensen -/

structure Q where
  num : Int
  den : Int
  hpos : 0 < den
  deriving DecidableEq, Repr

namespace Q

def zero : Q := ⟨0, 1, by omega⟩
def one : Q := ⟨1, 1, by omega⟩
def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b => inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.hpos⟩

def sub (a b : Q) : Q :=
  add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def sq (a : Q) : Q := mul a a

def pow (a : Q) : Nat → Q
  | 0 => one
  | k + 1 => mul a (pow a k)

def divPos (a b : Q) (hb : lt zero b) : Q :=
  ⟨a.num * b.den, a.den * b.num, by
    have hbnum : 0 < b.num := by
      unfold lt zero at hb
      simp only at hb
      omega
    exact Int.mul_pos a.hpos hbnum⟩

def abs (a : Q) : Q :=
  if le zero a then a else neg a

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
infix:50 " ≈q " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

@[simp] theorem zero_num : zero.num = 0 := rfl
@[simp] theorem zero_den : zero.den = 1 := rfl
@[simp] theorem one_num : one.num = 1 := rfl
@[simp] theorem one_den : one.den = 1 := rfl
@[simp] theorem ofInt_num (n : Int) : (ofInt n).num = n := rfl
@[simp] theorem ofInt_den (n : Int) : (ofInt n).den = 1 := rfl
@[simp] theorem ofNat_num (n : Nat) : (ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_den (n : Nat) : (ofNat n).den = 1 := rfl
@[simp] theorem add_num (a b : Q) : (a +q b).num = a.num * b.den + b.num * a.den := rfl
@[simp] theorem add_den (a b : Q) : (a +q b).den = a.den * b.den := rfl
@[simp] theorem neg_num (a : Q) : (neg a).num = -a.num := rfl
@[simp] theorem neg_den (a : Q) : (neg a).den = a.den := rfl
@[simp] theorem sub_num (a b : Q) : (a -q b).num = a.num * b.den + (-b.num) * a.den := rfl
@[simp] theorem sub_den (a b : Q) : (a -q b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : Q) : (a *q b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : Q) : (a *q b).den = a.den * b.den := rfl
@[simp] theorem sq_num (a : Q) : a.sq.num = a.num * a.num := rfl
@[simp] theorem sq_den (a : Q) : a.sq.den = a.den * a.den := rfl
@[simp] theorem divPos_num (a b : Q) (hb : zero <q b) : (divPos a b hb).num = a.num * b.den := rfl
@[simp] theorem divPos_den (a b : Q) (hb : zero <q b) : (divPos a b hb).den = a.den * b.num := rfl

theorem eqv_refl (a : Q) : a ≈q a := rfl
theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈q b) (hbc : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.hpos
  have h1 : a.num * c.den * b.den = b.num * a.den * c.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = b.num * a.den * c.den := by ac_rfl
  have h2 : c.num * a.den * b.den = b.num * a.den * c.den := by
    calc c.num * a.den * b.den = (c.num * b.den) * a.den := by ac_rfl
      _ = (b.num * c.den) * a.den := by rw [← hbc]
      _ = b.num * a.den * c.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb (h1.trans h2.symm)

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _

theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤q b := by unfold eqv at h; unfold le; omega

theorem eqv_of_le_antisymm {a b : Q} (hab : a ≤q b) (hba : b ≤q a) : a ≈q b := by
  unfold le at *; unfold eqv; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 b.hpos

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.hpos
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ < c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.hpos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ < b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_trans {a b c : Q} (hab : a <q b) (hbc : b <q c) : a <q c :=
  lt_of_lt_of_le hab (Int.le_of_lt hbc)

instance : Trans eqv eqv eqv where trans := eqv_trans
instance : Trans le le le where trans := le_trans
instance : Trans lt lt lt where trans := lt_trans
instance : Trans le lt lt where trans := lt_of_le_of_lt
instance : Trans lt le lt where trans := lt_of_lt_of_le

theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h
theorem lt_irrefl (a : Q) : ¬(a <q a) := by unfold lt; omega
theorem ne_eqv_of_lt {a b : Q} (h : a <q b) : ¬(a ≈q b) := by unfold lt eqv at *; omega
theorem ne_eqv_of_gt {a b : Q} (h : b <q a) : ¬(a ≈q b) := by unfold lt eqv at *; omega
theorem nonneg_iff_num_nonneg (a : Q) : zero ≤q a ↔ 0 ≤ a.num := by unfold le; simp
theorem pos_iff_num_pos (a : Q) : zero <q a ↔ 0 < a.num := by unfold lt; simp
theorem eqv_zero_iff (a : Q) : a ≈q zero ↔ a.num = 0 := by unfold eqv; simp

theorem add_congr {a b c d : Q} (hab : a ≈q b) (hcd : c ≈q d) : (a +q c) ≈q (b +q d) := by
  unfold eqv at *; simp only [add_num, add_den]
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
          simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
    _ = (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by rw [hab, hcd]
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by
          simp only [Int.add_mul, Int.mul_assoc]; ac_rfl

theorem neg_congr {a b : Q} (hab : a ≈q b) : neg a ≈q neg b := by
  unfold eqv at *; simp only [neg_num, neg_den, Int.neg_mul]; exact congrArg Int.neg hab

theorem sub_congr {a b c d : Q} (hab : a ≈q b) (hcd : c ≈q d) : (a -q c) ≈q (b -q d) :=
  add_congr hab (neg_congr hcd)

theorem mul_congr {a b c d : Q} (hab : a ≈q b) (hcd : c ≈q d) : (a *q c) ≈q (b *q d) := by
  unfold eqv at *; simp only [mul_num, mul_den]
  calc (a.num * c.num) * (b.den * d.den)
      = (a.num * b.den) * (c.num * d.den) := by ac_rfl
    _ = (b.num * a.den) * (d.num * c.den) := by rw [hab, hcd]
    _ = (b.num * d.num) * (a.den * c.den) := by ac_rfl

theorem sq_congr {a b : Q} (hab : a ≈q b) : a.sq ≈q b.sq := mul_congr hab hab

theorem divPos_congr {a b c d : Q} (hab : a ≈q b) (hcd : c ≈q d)
    (hc : zero <q c) (hd : zero <q d) : divPos a c hc ≈q divPos b d hd := by
  unfold eqv at *; simp only [divPos_num, divPos_den]
  calc (a.num * c.den) * (b.den * d.num)
      = (a.num * b.den) * (d.num * c.den) := by ac_rfl
    _ = (b.num * a.den) * (c.num * d.den) := by rw [hab, ← hcd]
    _ = (b.num * d.den) * (a.den * c.num) := by ac_rfl

theorem add_comm (a b : Q) : (a +q b) ≈q (b +q a) := by unfold eqv; simp; ac_rfl

theorem add_assoc (a b c : Q) : ((a +q b) +q c) ≈q (a +q (b +q c)) := by
  unfold eqv; simp only [add_num, add_den, Int.add_mul, Int.mul_assoc]; ac_rfl

theorem add_zero (a : Q) : (a +q zero) ≈q a := by unfold eqv; simp
theorem zero_add (a : Q) : (zero +q a) ≈q a := by unfold eqv; simp

theorem add_neg_self (a : Q) : (a +q neg a) ≈q zero := by
  unfold eqv; simp only [add_num, add_den, neg_num, neg_den, zero_num, zero_den]
  rw [Int.mul_one, Int.zero_mul, Int.neg_mul]; omega

theorem sub_self (a : Q) : (a -q a) ≈q zero := add_neg_self a
theorem sub_zero (a : Q) : (a -q zero) ≈q a := by unfold eqv; simp
theorem zero_sub (a : Q) : (zero -q a) ≈q neg a := by unfold eqv; simp
theorem mul_comm (a b : Q) : (a *q b) ≈q (b *q a) := by unfold eqv; simp; ac_rfl
theorem mul_assoc (a b c : Q) : ((a *q b) *q c) ≈q (a *q (b *q c)) := by unfold eqv; simp; ac_rfl
theorem mul_one (a : Q) : (a *q one) ≈q a := by unfold eqv; simp
theorem one_mul (a : Q) : (one *q a) ≈q a := by unfold eqv; simp
theorem mul_zero (a : Q) : (a *q zero) ≈q zero := by unfold eqv; simp
theorem zero_mul (a : Q) : (zero *q a) ≈q zero := by unfold eqv; simp

theorem left_distrib (a b c : Q) : (a *q (b +q c)) ≈q (a *q b +q a *q c) := by
  unfold eqv; simp only [mul_num, mul_den, add_num, add_den, Int.mul_add, Int.add_mul, Int.mul_assoc]; ac_rfl

theorem right_distrib (a b c : Q) : ((a +q b) *q c) ≈q (a *q c +q b *q c) := by
  unfold eqv; simp only [mul_num, mul_den, add_num, add_den, Int.mul_add, Int.add_mul, Int.mul_assoc]; ac_rfl

theorem mul_neg (a b : Q) : (a *q neg b) ≈q neg (a *q b) := by unfold eqv; simp [Int.mul_neg]
theorem neg_mul (a b : Q) : (neg a *q b) ≈q neg (a *q b) := by unfold eqv; simp [Int.neg_mul]
theorem neg_neg (a : Q) : neg (neg a) ≈q a := by unfold eqv; simp

theorem left_distrib_sub (a b c : Q) : (a *q (b -q c)) ≈q (a *q b -q a *q c) :=
  eqv_trans (left_distrib a b (neg c)) (add_congr (eqv_refl _) (mul_neg a c))

theorem right_distrib_sub (a b c : Q) : ((a -q b) *q c) ≈q (a *q c -q b *q c) :=
  eqv_trans (right_distrib a (neg b) c) (add_congr (eqv_refl _) (neg_mul b c))

theorem sub_eqv_zero_iff {a b : Q} : (a -q b) ≈q zero ↔ a ≈q b := by
  unfold eqv; simp only [sub_num, sub_den, zero_num, zero_den, Int.mul_one, Int.zero_mul, Int.neg_mul]; omega

theorem divPos_mul_cancel (a b : Q) (hb : zero <q b) : (divPos a b hb *q b) ≈q a := by
  unfold eqv; simp; ac_rfl

theorem mul_divPos_cancel (a b : Q) (hb : zero <q b) : (b *q divPos a b hb) ≈q a :=
  eqv_trans (mul_comm b (divPos a b hb)) (divPos_mul_cancel a b hb)

theorem divPos_eqv_iff {a b c : Q} (hc : zero <q c) : divPos a c hc ≈q b ↔ a ≈q b *q c := by
  constructor
  · intro h
    exact eqv_trans (eqv_symm (divPos_mul_cancel a c hc)) (mul_congr h (eqv_refl c))
  · intro h
    have h1 := divPos_congr h (eqv_refl c) hc hc
    have h2 : divPos (b *q c) c hc ≈q b := by unfold eqv; simp; ac_rfl
    exact eqv_trans h1 h2

theorem divPos_add {a b c : Q} (hc : zero <q c) :
    divPos (a +q b) c hc ≈q divPos a c hc +q divPos b c hc := by
  unfold eqv; simp only [divPos_num, divPos_den, add_num, add_den, Int.add_mul, Int.mul_add, Int.mul_assoc]; ac_rfl

theorem divPos_sub {a b c : Q} (hc : zero <q c) :
    divPos (a -q b) c hc ≈q divPos a c hc -q divPos b c hc := by
  unfold eqv; simp only [divPos_num, divPos_den, sub_num, sub_den, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_assoc]; ac_rfl

theorem ofNat_pos {n : Nat} (hn : 0 < n) : zero <q ofNat n := by
  unfold lt; simp; omega

theorem le_of_eqv_left {a b c : Q} (hab : a ≈q b) (hbc : b ≤q c) : a ≤q c :=
  le_trans (le_of_eqv hab) hbc

theorem le_of_eqv_right {a b c : Q} (hab : a ≤q b) (hbc : b ≈q c) : a ≤q c :=
  le_trans hab (le_of_eqv hbc)

theorem lt_of_eqv_left {a b c : Q} (hab : a ≈q b) (hbc : b <q c) : a <q c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc

theorem lt_of_eqv_right {a b c : Q} (hab : a <q b) (hbc : b ≈q c) : a <q c :=
  lt_of_lt_of_le hab (le_of_eqv hbc)

theorem add_le_add {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : (a +q c) ≤q (b +q d) := by
  unfold le at *; simp only [add_num, add_den]
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.hpos b.hpos))
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  omega

theorem add_lt_add_of_le_of_lt {a b c d : Q} (hab : a ≤q b) (hcd : c <q d) : (a +q c) <q (b +q d) := by
  unfold le lt at *; simp only [add_num, add_den]
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : c.num * d.den * (a.den * b.den) < d.num * c.den * (a.den * b.den) :=
    Int.mul_lt_mul_of_pos_right hcd (Int.mul_pos a.hpos b.hpos)
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  omega

theorem add_lt_add_of_lt_of_le {a b c d : Q} (hab : a <q b) (hcd : c ≤q d) : (a +q c) <q (b +q d) :=
  lt_of_eqv_left (add_comm a c) (lt_of_eqv_right (add_lt_add_of_le_of_lt hcd hab) (add_comm d b))

theorem sub_nonneg_iff {a b : Q} : zero ≤q (a -q b) ↔ b ≤q a := by
  unfold le; simp only [zero_num, zero_den, sub_num, sub_den, Int.zero_mul, Int.mul_one, Int.neg_mul]; omega

theorem sub_pos_iff {a b : Q} : zero <q (a -q b) ↔ b <q a := by
  unfold lt; simp only [zero_num, zero_den, sub_num, sub_den, Int.zero_mul, Int.mul_one, Int.neg_mul]; omega

theorem le_iff_sub_nonneg {a b : Q} : a ≤q b ↔ zero ≤q (b -q a) := sub_nonneg_iff.symm
theorem lt_iff_sub_pos {a b : Q} : a <q b ↔ zero <q (b -q a) := sub_pos_iff.symm

theorem mul_nonneg {a b : Q} (ha : zero ≤q a) (hb : zero ≤q b) : zero ≤q (a *q b) := by
  rw [nonneg_iff_num_nonneg] at *; exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q (a *q b) := by
  rw [pos_iff_num_pos] at *; exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (c *q a) ≤q (c *q b) := by
  rw [le_iff_sub_nonneg] at hab ⊢
  exact le_of_eqv_right (mul_nonneg hc hab) (left_distrib_sub c b a)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (a *q c) ≤q (b *q c) :=
  le_of_eqv_left (mul_comm a c) (le_of_eqv_right (mul_le_mul_of_nonneg_left hab hc) (mul_comm c b))

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a <q b) (hc : zero <q c) :
    (c *q a) <q (c *q b) := by
  rw [lt_iff_sub_pos] at hab ⊢
  exact lt_of_eqv_right (mul_pos hc hab) (left_distrib_sub c b a)

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a <q b) (hc : zero <q c) :
    (a *q c) <q (b *q c) :=
  lt_of_eqv_left (mul_comm a c) (lt_of_eqv_right (mul_lt_mul_of_pos_left hab hc) (mul_comm c b))

theorem lt_of_mul_lt_mul_pos_left {a b c : Q} (hc : zero <q c) (h : (c *q a) <q (c *q b)) : a <q b := by
  rw [pos_iff_num_pos] at hc
  unfold lt at *; simp only [mul_num, mul_den] at h
  have h1 : (a.num * b.den) * (c.num * c.den) < (b.num * a.den) * (c.num * c.den) := by
    calc (a.num * b.den) * (c.num * c.den) = (c.num * a.num) * (c.den * b.den) := by ac_rfl
      _ < (c.num * b.num) * (c.den * a.den) := h
      _ = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (Int.mul_pos hc c.hpos))

theorem le_of_mul_le_mul_pos_left {a b c : Q} (hc : zero <q c) (h : (c *q a) ≤q (c *q b)) : a ≤q b := by
  rw [pos_iff_num_pos] at hc
  unfold le at *; simp only [mul_num, mul_den] at h
  have h1 : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) := by
    calc (a.num * b.den) * (c.num * c.den) = (c.num * a.num) * (c.den * b.den) := by ac_rfl
      _ ≤ (c.num * b.num) * (c.den * a.den) := h
      _ = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos hc c.hpos)

theorem eqv_of_mul_eqv_mul_pos_left {a b c : Q} (hc : zero <q c) (h : (c *q a) ≈q (c *q b)) : a ≈q b :=
  eqv_of_le_antisymm
    (le_of_mul_le_mul_pos_left hc (le_of_eqv h))
    (le_of_mul_le_mul_pos_left hc (le_of_eqv (eqv_symm h)))

theorem eqv_of_mul_eqv_mul_ne_zero {a b c : Q} (hc : ¬(c ≈q zero)) (h : (c *q a) ≈q (c *q b)) : a ≈q b := by
  rw [eqv_zero_iff] at hc
  unfold eqv at h ⊢; simp only [mul_num, mul_den] at h
  have hc_den : c.den ≠ 0 := Int.ne_of_gt c.hpos
  have h2 : (a.num * b.den * c.num) * c.den = (b.num * a.den * c.num) * c.den := by
    calc (a.num * b.den * c.num) * c.den = (c.num * a.num) * (c.den * b.den) := by ac_rfl
      _ = (c.num * b.num) * (c.den * a.den) := h
      _ = (b.num * a.den * c.num) * c.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hc (Int.eq_of_mul_eq_mul_right hc_den h2)

theorem sq_nonneg (a : Q) : zero ≤q a.sq := by
  unfold le; simp; exact int_mul_self_nonneg a.num

theorem sq_pos_of_ne_zero {a : Q} (ha : ¬(a ≈q zero)) : zero <q a.sq := by
  rw [eqv_zero_iff] at ha
  unfold lt; simp
  have hnn := int_mul_self_nonneg a.num
  have hne : a.num * a.num ≠ 0 := Int.mul_ne_zero ha ha
  omega

theorem mul_ne_zero {a b : Q} (ha : ¬(a ≈q zero)) (hb : ¬(b ≈q zero)) : ¬((a *q b) ≈q zero) := by
  rw [eqv_zero_iff] at ha hb
  unfold eqv; simp only [mul_num, zero_num, zero_den, Int.mul_one, Int.zero_mul]
  exact Int.mul_ne_zero ha hb

theorem divPos_pos {a b : Q} (ha : zero <q a) (hb : zero <q b) : zero <q divPos a b hb := by
  rw [pos_iff_num_pos] at ha ⊢; simp; exact Int.mul_pos ha b.hpos

theorem divPos_le_iff {a b c : Q} (hc : zero <q c) : divPos a c hc ≤q b ↔ a ≤q (b *q c) := by
  constructor
  · intro h
    exact le_of_eqv_left (eqv_symm (divPos_mul_cancel a c hc)) (mul_le_mul_of_nonneg_right h (le_of_lt hc))
  · intro h
    apply le_of_mul_le_mul_pos_left hc
    exact le_of_eqv_left (mul_divPos_cancel a c hc) (le_of_eqv_right h (mul_comm b c))

theorem le_divPos_iff {a b c : Q} (hc : zero <q c) : a ≤q divPos b c hc ↔ (a *q c) ≤q b := by
  constructor
  · intro h
    exact le_of_eqv_right (mul_le_mul_of_nonneg_right h (le_of_lt hc)) (divPos_mul_cancel b c hc)
  · intro h
    apply le_of_mul_le_mul_pos_left hc
    exact le_of_eqv_left (mul_comm c a) (le_of_eqv_right h (eqv_symm (mul_divPos_cancel b c hc)))

theorem lt_divPos_iff {a b c : Q} (hc : zero <q c) : a <q divPos b c hc ↔ (a *q c) <q b := by
  constructor
  · intro h
    exact lt_of_eqv_right (mul_lt_mul_of_pos_right h hc) (divPos_mul_cancel b c hc)
  · intro h
    apply lt_of_mul_lt_mul_pos_left hc
    exact lt_of_eqv_left (mul_comm c a) (lt_of_eqv_right h (eqv_symm (mul_divPos_cancel b c hc)))

theorem divPos_lt_iff {a b c : Q} (hc : zero <q c) : divPos a c hc <q b ↔ a <q (b *q c) := by
  constructor
  · intro h
    exact lt_of_eqv_left (eqv_symm (divPos_mul_cancel a c hc)) (mul_lt_mul_of_pos_right h hc)
  · intro h
    apply lt_of_mul_lt_mul_pos_left hc
    exact lt_of_eqv_left (mul_divPos_cancel a c hc) (lt_of_eqv_right h (mul_comm b c))

theorem abs_nonneg (a : Q) : zero ≤q a.abs := by
  unfold abs
  by_cases h : zero ≤q a
  · simp [h]
  · simp [h]; unfold le at h ⊢; simp at h ⊢; omega

theorem abs_congr {a b : Q} (h : a ≈q b) : a.abs ≈q b.abs := by
  unfold abs
  by_cases ha : zero ≤q a <;> by_cases hb : zero ≤q b <;> simp [ha, hb]
  · exact h
  · unfold eqv at h; unfold le at ha hb; simp at ha hb
    have ha0 : 0 ≤ a.num := ha
    have hb0 : b.num < 0 := by omega
    exfalso
    have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha0 (Int.le_of_lt b.hpos)
    have h2 : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hb0 a.hpos
    omega
  · unfold eqv at h; unfold le at ha hb; simp at ha hb
    have ha0 : a.num < 0 := by omega
    have hb0 : 0 ≤ b.num := hb
    exfalso
    have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha0 b.hpos
    have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb0 (Int.le_of_lt a.hpos)
    omega
  · exact neg_congr h

theorem abs_mul_nonneg {a b : Q} (ha : zero ≤q a) : (a *q b).abs ≈q a *q b.abs := by
  rw [nonneg_iff_num_nonneg] at ha
  unfold abs
  by_cases hab : zero ≤q (a *q b) <;> by_cases hb : zero ≤q b <;> simp [hab, hb]
  · exact eqv_refl _
  · unfold le at hab hb; simp at hab hb
    have hbneg : b.num < 0 := by omega
    have ha0 : a.num = 0 := by
      by_cases h0 : a.num = 0
      · exact h0
      · have hpos : 0 < a.num := by omega
        have : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg hpos hbneg
        omega
    unfold eqv; simp [ha0]
  · unfold le at hab hb; simp at hab hb
    have : 0 ≤ a.num * b.num := Int.mul_nonneg ha hb
    omega
  · unfold eqv; simp [Int.mul_neg]

theorem neg_sub (a b : Q) : neg (a -q b) ≈q b -q a := by
  unfold eqv; simp only [neg_num, neg_den, sub_num, sub_den, Int.neg_add, Int.neg_mul, Int.neg_neg]
  rw [Int.add_comm]; ac_rfl

theorem self_le_abs (a : Q) : a ≤q a.abs := by
  unfold abs
  by_cases ha : zero ≤q a
  · simp [ha]; exact le_refl a
  · simp [ha]
    unfold le at ha ⊢; simp at ha ⊢
    have hnum : a.num ≤ -a.num := by omega
    exact Int.mul_le_mul_of_nonneg_right hnum (Int.le_of_lt a.hpos)

theorem neg_le_abs (a : Q) : neg a ≤q a.abs := by
  unfold abs
  by_cases ha : zero ≤q a
  · simp [ha]
    unfold le at ha ⊢; simp [Int.neg_mul] at ha ⊢
    have hnum : -a.num ≤ a.num := by omega
    rw [← Int.neg_mul]
    exact Int.mul_le_mul_of_nonneg_right hnum (Int.le_of_lt a.hpos)
  · simp [ha]; exact le_refl (neg a)

theorem abs_tri_diff (a b : Q) : (a.abs -q b.abs) ≤q (a -q b).abs := by
  have h1 : a ≤q (a -q b).abs +q b.abs := by
    have ha : a ≈q (a -q b) +q b := by
      have hsub : (a -q b) +q b ≈q a +q (neg b +q b) := add_assoc a (neg b) b
      have hbb : neg b +q b ≈q zero := eqv_trans (add_comm _ _) (add_neg_self b)
      exact eqv_symm (eqv_trans hsub (eqv_trans (add_congr (eqv_refl a) hbb) (add_zero a)))
    exact le_of_eqv_left ha (add_le_add (self_le_abs (a -q b)) (self_le_abs b))
  have h2 : neg a ≤q (a -q b).abs +q b.abs := by
    have ha : neg a ≈q neg (a -q b) +q neg b := by
      have hns : neg (a -q b) +q neg b ≈q (b -q a) +q neg b := add_congr (neg_sub a b) (eqv_refl (neg b))
      have hassoc : (b -q a) +q neg b ≈q (b +q neg b) +q neg a := by
        unfold eqv; simp only [sub_num, sub_den, add_num, add_den, neg_num, neg_den,
          Int.add_mul, Int.neg_mul, Int.mul_assoc]; ac_rfl
      have h0 : (b +q neg b) +q neg a ≈q neg a :=
        eqv_trans (add_congr (add_neg_self b) (eqv_refl _)) (zero_add _)
      exact eqv_symm (eqv_trans hns (eqv_trans hassoc h0))
    exact le_of_eqv_left ha (add_le_add (neg_le_abs (a -q b)) (neg_le_abs b))
  have habs : a.abs ≤q (a -q b).abs +q b.abs := by
    unfold abs
    by_cases ha : zero ≤q a
    · simp [ha]; exact h1
    · simp [ha]; exact h2
  have hsub := add_le_add habs (le_refl (neg b.abs))
  have hr : ((a -q b).abs +q b.abs -q b.abs) ≈q (a -q b).abs :=
    eqv_trans (add_assoc _ _ _) (eqv_trans (add_congr (eqv_refl _) (add_neg_self _)) (add_zero _))
  exact le_of_eqv_right hsub hr

theorem neg_le_neg {a b : Q} (h : a ≤q b) : neg b ≤q neg a := by
  unfold le at *; simp [Int.neg_mul]; omega

end Q

open Q

/-! ### List Sums and Lagrange's Exact Identity -/

def qsum : List Q → Q
  | [] => Q.zero
  | x :: xs => x +q qsum xs

def sumSq : List Q → Q
  | [] => Q.zero
  | x :: xs => x.sq +q sumSq xs

def pairSqSum : List Q → Q
  | [] => Q.zero
  | x :: xs => qsum (xs.map (fun y => (x -q y).sq)) +q pairSqSum xs

theorem qsum_nonneg {xs : List Q} (h : ∀ x ∈ xs, Q.zero ≤q x) : Q.zero ≤q qsum xs := by
  induction xs with
  | nil => exact Q.le_refl _
  | cons x xs ih =>
    simp only [qsum]
    exact Q.le_of_eqv_left (Q.eqv_symm (Q.zero_add Q.zero))
      (Q.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy))))

theorem qsum_pos_of_nonneg_of_mem_pos {xs : List Q}
    (hnn : ∀ x ∈ xs, Q.zero ≤q x) {a : Q} (ha : a ∈ xs) (hpos : Q.zero <q a) :
    Q.zero <q qsum xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [qsum]
    have hxs_nn : Q.zero ≤q qsum xs := qsum_nonneg (fun y hy => hnn y (List.Mem.tail _ hy))
    cases ha with
    | head =>
      exact Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add Q.zero)) (Q.add_lt_add_of_lt_of_le hpos hxs_nn)
    | tail _ hmem =>
      exact Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add Q.zero))
        (Q.add_lt_add_of_le_of_lt (hnn x (List.Mem.head _)) (ih (fun y hy => hnn y (List.Mem.tail _ hy)) hmem))

theorem qsum_eqv_zero {xs : List Q} (h : ∀ x ∈ xs, x ≈q Q.zero) : qsum xs ≈q Q.zero := by
  induction xs with
  | nil => exact Q.eqv_refl _
  | cons x xs ih =>
    simp only [qsum]
    exact Q.eqv_trans (Q.add_congr (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy))))
      (Q.zero_add Q.zero)

theorem qsum_congr_map {α : Type} (xs : List α) (f g : α → Q) (h : ∀ x ∈ xs, f x ≈q g x) :
    qsum (xs.map f) ≈q qsum (xs.map g) := by
  induction xs with
  | nil => exact Q.eqv_refl _
  | cons x xs ih =>
    simp only [List.map_cons, qsum]
    exact Q.add_congr (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem qsum_map_add {α : Type} (xs : List α) (f g : α → Q) :
    qsum (xs.map (fun x => f x +q g x)) ≈q qsum (xs.map f) +q qsum (xs.map g) := by
  induction xs with
  | nil => exact Q.eqv_symm (Q.zero_add Q.zero)
  | cons x xs ih =>
    simp only [List.map_cons, qsum]
    calc (f x +q g x) +q qsum (xs.map (fun y => f y +q g y))
        ≈q (f x +q g x) +q (qsum (xs.map f) +q qsum (xs.map g)) := Q.add_congr (Q.eqv_refl _) ih
      _ ≈q (f x +q qsum (xs.map f)) +q (g x +q qsum (xs.map g)) := by
           unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl

theorem qsum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Q) :
    qsum (xs.map (fun x => qsum (ys.map (fun y => f x y)))) ≈q
      qsum (ys.map (fun y => qsum (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, qsum]
    exact Q.eqv_symm (qsum_eqv_zero (fun z hz => by
      rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact Q.eqv_refl _))
  | cons x xs ih =>
    simp only [List.map_cons, qsum]
    have hadd := qsum_map_add ys (fun y => f x y) (fun y => qsum (xs.map (fun x' => f x' y)))
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl _) ih) (Q.eqv_symm hadd)

theorem qsum_const {xs : List Q} {c : Q} (h : ∀ x ∈ xs, x ≈q c) :
    qsum xs ≈q Q.ofNat xs.length *q c := by
  induction xs with
  | nil => exact Q.eqv_symm (Q.zero_mul c)
  | cons x xs ih =>
    simp only [qsum, List.length_cons]
    have hlen : Q.ofNat (xs.length + 1) *q c ≈q Q.ofNat xs.length *q c +q c := by
      have ha : Q.ofNat (xs.length + 1) ≈q Q.ofNat xs.length +q Q.one := by
        unfold Q.eqv; simp
      exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl _))
        (Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.eqv_refl _) (Q.one_mul _)))
    exact Q.eqv_trans (Q.add_congr (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy))))
      (Q.eqv_trans (Q.add_comm _ _) (Q.eqv_symm hlen))

theorem sumSq_const {xs : List Q} {c : Q} (h : ∀ x ∈ xs, x ≈q c) :
    sumSq xs ≈q Q.ofNat xs.length *q c.sq := by
  induction xs with
  | nil => exact Q.eqv_symm (Q.zero_mul c.sq)
  | cons x xs ih =>
    simp only [sumSq, List.length_cons]
    have hlen : Q.ofNat (xs.length + 1) *q c.sq ≈q Q.ofNat xs.length *q c.sq +q c.sq := by
      have ha : Q.ofNat (xs.length + 1) ≈q Q.ofNat xs.length +q Q.one := by
        unfold Q.eqv; simp
      exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl _))
        (Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.eqv_refl _) (Q.one_mul _)))
    exact Q.eqv_trans
      (Q.add_congr (Q.sq_congr (h x (List.Mem.head _))) (ih (fun y hy => h y (List.Mem.tail _ hy))))
      (Q.eqv_trans (Q.add_comm _ _) (Q.eqv_symm hlen))

theorem sq_add_expand (a b : Q) : (a +q b).sq ≈q a.sq +q Q.ofNat 2 *q a *q b +q b.sq := by
  have h1 : (a +q b).sq ≈q (a *q a +q a *q b) +q (b *q a +q b *q b) := by
    unfold Q.sq
    exact Q.eqv_trans (Q.left_distrib (a +q b) a b)
      (Q.eqv_trans (Q.add_congr (Q.right_distrib a b a) (Q.right_distrib a b b))
        (by unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl))
  have hmid : a *q b +q b *q a ≈q Q.ofNat 2 *q a *q b := by
    have h1' : a *q b +q b *q a ≈q a *q b +q a *q b := Q.add_congr (Q.eqv_refl _) (Q.mul_comm b a)
    have h2 : Q.ofNat 2 *q a *q b ≈q (Q.one +q Q.one) *q (a *q b) := by
      have ha : Q.ofNat 2 ≈q Q.one +q Q.one := by unfold Q.eqv; simp
      exact Q.eqv_trans (Q.mul_assoc _ _ _) (Q.mul_congr ha (Q.eqv_refl _))
    have h3 : (Q.one +q Q.one) *q (a *q b) ≈q a *q b +q a *q b :=
      Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.one_mul _) (Q.one_mul _))
    exact Q.eqv_trans h1' (Q.eqv_symm (Q.eqv_trans h2 h3))
  calc (a +q b).sq
      ≈q (a *q a +q a *q b) +q (b *q a +q b *q b) := h1
    _ ≈q a.sq +q (a *q b +q b *q a) +q b.sq := by
         unfold Q.sq Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    _ ≈q a.sq +q Q.ofNat 2 *q a *q b +q b.sq :=
         Q.add_congr (Q.add_congr (Q.eqv_refl _) hmid) (Q.eqv_refl _)

theorem sq_sub_add_two_mul (x y : Q) : (x -q y).sq +q Q.ofNat 2 *q x *q y ≈q x.sq +q y.sq := by
  have h0 : (x -q y).sq ≈q (x *q x -q y *q x) -q (x *q y -q y *q y) := by
    unfold Q.sq
    exact Q.eqv_trans (Q.left_distrib_sub (x -q y) x y)
      (Q.sub_congr (Q.right_distrib_sub x y x) (Q.right_distrib_sub x y y))
  have hsub_sub : (x *q x -q y *q x) -q (x *q y -q y *q y) ≈q (x.sq +q y.sq) -q (x *q y +q y *q x) := by
    have hns : (x *q x -q y *q x) -q (x *q y -q y *q y) ≈q
        (x *q x +q Q.neg (y *q x)) +q (y *q y +q Q.neg (x *q y)) := by
      apply Q.add_congr (Q.eqv_refl _)
      exact Q.eqv_trans (Q.neg_sub (x *q y) (y *q y)) (Q.eqv_refl _)
    have hre : (x *q x +q Q.neg (y *q x)) +q (y *q y +q Q.neg (x *q y)) ≈q
        (x.sq +q y.sq) +q (Q.neg (x *q y) +q Q.neg (y *q x)) := by
      unfold Q.sq Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    have hneg_sum : Q.neg (x *q y) +q Q.neg (y *q x) ≈q Q.neg (x *q y +q y *q x) := by
      unfold Q.eqv; simp only [Q.add_num, Q.add_den, Q.neg_num, Q.neg_den, Int.neg_add, Int.neg_mul]
    exact Q.eqv_trans hns (Q.eqv_trans hre (Q.add_congr (Q.eqv_refl _) hneg_sum))
  have ha : Q.ofNat 2 ≈q Q.one +q Q.one := by unfold Q.eqv; simp
  have htwo : Q.ofNat 2 *q x *q y ≈q x *q y +q y *q x :=
    Q.eqv_trans (Q.mul_assoc _ _ _)
      (Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl _))
        (Q.eqv_trans (Q.right_distrib _ _ _)
          (Q.add_congr (Q.one_mul _) (Q.eqv_trans (Q.one_mul _) (Q.mul_comm x y)))))
  have hfin : ((x.sq +q y.sq) -q (x *q y +q y *q x)) +q (x *q y +q y *q x) ≈q x.sq +q y.sq := by
    have h1 := Q.add_assoc (x.sq +q y.sq) (Q.neg (x *q y +q y *q x)) (x *q y +q y *q x)
    have h2 : Q.neg (x *q y +q y *q x) +q (x *q y +q y *q x) ≈q Q.zero :=
      Q.eqv_trans (Q.add_comm _ _) (Q.add_neg_self _)
    exact Q.eqv_trans h1 (Q.eqv_trans (Q.add_congr (Q.eqv_refl _) h2) (Q.add_zero _))
  exact Q.eqv_trans (Q.add_congr (Q.eqv_trans h0 hsub_sub) htwo) hfin

theorem sum_diff_sq_expand (x : Q) (xs : List Q) :
    qsum (xs.map (fun y => (x -q y).sq)) +q Q.ofNat 2 *q x *q qsum xs ≈q
      Q.ofNat xs.length *q x.sq +q sumSq xs := by
  induction xs with
  | nil =>
    simp only [List.map_nil, qsum, sumSq, List.length_nil]
    exact Q.eqv_trans (Q.eqv_trans (Q.zero_add _) (Q.mul_zero _))
      (Q.eqv_symm (Q.eqv_trans (Q.add_zero _) (Q.zero_mul _)))
  | cons y ys ih =>
    simp only [List.map_cons, qsum, sumSq, List.length_cons]
    have hsq_id := sq_sub_add_two_mul x y
    have hlen : Q.ofNat (ys.length + 1) *q x.sq ≈q Q.ofNat ys.length *q x.sq +q x.sq := by
      have ha : Q.ofNat (ys.length + 1) ≈q Q.ofNat ys.length +q Q.one := by unfold Q.eqv; simp
      exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl _))
        (Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.eqv_refl _) (Q.one_mul _)))
    have hdist := Q.left_distrib (Q.ofNat 2 *q x) y (qsum ys)
    have hl : ((x -q y).sq +q qsum (ys.map (fun z => (x -q z).sq))) +q Q.ofNat 2 *q x *q (y +q qsum ys)
        ≈q ((x -q y).sq +q Q.ofNat 2 *q x *q y) +q
           (qsum (ys.map (fun z => (x -q z).sq)) +q Q.ofNat 2 *q x *q qsum ys) := by
      have h1 := Q.add_congr (Q.eqv_refl ((x -q y).sq +q qsum (ys.map (fun z => (x -q z).sq)))) hdist
      calc ((x -q y).sq +q qsum (ys.map (fun z => (x -q z).sq))) +q Q.ofNat 2 *q x *q (y +q qsum ys)
          ≈q ((x -q y).sq +q qsum (ys.map (fun z => (x -q z).sq))) +q
             (Q.ofNat 2 *q x *q y +q Q.ofNat 2 *q x *q qsum ys) := h1
        _ ≈q ((x -q y).sq +q Q.ofNat 2 *q x *q y) +q
             (qsum (ys.map (fun z => (x -q z).sq)) +q Q.ofNat 2 *q x *q qsum ys) := by
             unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    have hm := Q.add_congr hsq_id ih
    have hr : (x.sq +q y.sq) +q (Q.ofNat ys.length *q x.sq +q sumSq ys)
        ≈q Q.ofNat (ys.length + 1) *q x.sq +q (y.sq +q sumSq ys) := by
      calc (x.sq +q y.sq) +q (Q.ofNat ys.length *q x.sq +q sumSq ys)
          ≈q (Q.ofNat ys.length *q x.sq +q x.sq) +q (y.sq +q sumSq ys) := by
             unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
        _ ≈q Q.ofNat (ys.length + 1) *q x.sq +q (y.sq +q sumSq ys) :=
             Q.add_congr (Q.eqv_symm hlen) (Q.eqv_refl _)
    exact Q.eqv_trans hl (Q.eqv_trans hm hr)

/-- Lagrange's exact identity on `List Q`:
`n * ∑ x_i^2 = (∑ x_i)^2 + ∑_{i < j} (x_i - x_j)^2`. -/
theorem lagrange_sum_sq_identity (xs : List Q) :
    Q.ofNat xs.length *q sumSq xs ≈q (qsum xs).sq +q pairSqSum xs := by
  induction xs with
  | nil =>
    simp only [List.length_nil, sumSq, qsum, pairSqSum]
    exact Q.eqv_trans (Q.zero_mul _) (Q.eqv_symm (Q.eqv_trans (Q.add_zero _) (Q.zero_mul _)))
  | cons x xs ih =>
    simp only [List.length_cons, sumSq, qsum, pairSqSum]
    let S := qsum xs
    let D := qsum (xs.map (fun y => (x -q y).sq))
    let C := Q.ofNat 2 *q x *q S
    have hD : D +q C ≈q Q.ofNat xs.length *q x.sq +q sumSq xs := sum_diff_sq_expand x xs
    have hSq : (x +q S).sq ≈q x.sq +q C +q S.sq := sq_add_expand x S
    have hlen : Q.ofNat (xs.length + 1) *q (x.sq +q sumSq xs)
        ≈q (Q.ofNat xs.length *q x.sq +q x.sq) +q (sumSq xs +q Q.ofNat xs.length *q sumSq xs) := by
      have ha : Q.ofNat (xs.length + 1) ≈q Q.ofNat xs.length +q Q.one := by unfold Q.eqv; simp
      calc Q.ofNat (xs.length + 1) *q (x.sq +q sumSq xs)
          ≈q (Q.ofNat xs.length +q Q.one) *q (x.sq +q sumSq xs) := Q.mul_congr ha (Q.eqv_refl _)
        _ ≈q (Q.ofNat xs.length *q x.sq +q Q.ofNat xs.length *q sumSq xs) +q (x.sq +q sumSq xs) :=
             Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.left_distrib _ _ _) (Q.one_mul _))
        _ ≈q (Q.ofNat xs.length *q x.sq +q x.sq) +q (sumSq xs +q Q.ofNat xs.length *q sumSq xs) := by
             unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    have hrhs_mid : (x +q S).sq +q (D +q pairSqSum xs)
        ≈q (x.sq +q (D +q C)) +q (S.sq +q pairSqSum xs) := by
      calc (x +q S).sq +q (D +q pairSqSum xs)
          ≈q (x.sq +q C +q S.sq) +q (D +q pairSqSum xs) := Q.add_congr hSq (Q.eqv_refl _)
        _ ≈q (x.sq +q (D +q C)) +q (S.sq +q pairSqSum xs) := by
             unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    have hrhs_sub : (x.sq +q (D +q C)) +q (S.sq +q pairSqSum xs)
        ≈q (x.sq +q (Q.ofNat xs.length *q x.sq +q sumSq xs)) +q (Q.ofNat xs.length *q sumSq xs) :=
      Q.add_congr (Q.add_congr (Q.eqv_refl _) hD) (Q.eqv_symm ih)
    have hrhs_fin : (x.sq +q (Q.ofNat xs.length *q x.sq +q sumSq xs)) +q (Q.ofNat xs.length *q sumSq xs)
        ≈q (Q.ofNat xs.length *q x.sq +q x.sq) +q (sumSq xs +q Q.ofNat xs.length *q sumSq xs) := by
      unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
    exact Q.eqv_trans hlen (Q.eqv_symm (Q.eqv_trans hrhs_mid (Q.eqv_trans hrhs_sub hrhs_fin)))

theorem pairSqSum_nonneg (xs : List Q) : Q.zero ≤q pairSqSum xs := by
  induction xs with
  | nil => exact Q.le_refl _
  | cons x xs ih =>
    simp only [pairSqSum]
    have hmap : Q.zero ≤q qsum (xs.map (fun y => (x -q y).sq)) :=
      qsum_nonneg (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨y, _, rfl⟩; exact Q.sq_nonneg _)
    exact Q.le_of_eqv_left (Q.eqv_symm (Q.zero_add _)) (Q.add_le_add hmap ih)

theorem pairSqSum_pos_of_ne {xs : List Q} {a b : Q} (ha : a ∈ xs) (hb : b ∈ xs)
    (hne : ¬(a ≈q b)) : Q.zero <q pairSqSum xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [pairSqSum]
    have hmap_nn : Q.zero ≤q qsum (xs.map (fun y => (x -q y).sq)) :=
      qsum_nonneg (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨y, _, rfl⟩; exact Q.sq_nonneg _)
    have htail_nn : Q.zero ≤q pairSqSum xs := pairSqSum_nonneg xs
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne (Q.eqv_refl a))
      | tail _ hbm =>
        have hpos_elem : Q.zero <q (a -q b).sq := Q.sq_pos_of_ne_zero (fun hz => hne (Q.sub_eqv_zero_iff.mp hz))
        have hmem_sq : (a -q b).sq ∈ xs.map (fun y => (a -q y).sq) := List.mem_map.mpr ⟨b, hbm, rfl⟩
        have hmap_pos := qsum_pos_of_nonneg_of_mem_pos
          (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨y, _, rfl⟩; exact Q.sq_nonneg _) hmem_sq hpos_elem
        exact Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add _)) (Q.add_lt_add_of_lt_of_le hmap_pos htail_nn)
    | tail _ ham =>
      cases hb with
      | head =>
        have hpos_elem : Q.zero <q (b -q a).sq := Q.sq_pos_of_ne_zero (fun hz => hne (Q.eqv_symm (Q.sub_eqv_zero_iff.mp hz)))
        have hmem_sq : (b -q a).sq ∈ xs.map (fun y => (b -q y).sq) := List.mem_map.mpr ⟨a, ham, rfl⟩
        have hmap_pos := qsum_pos_of_nonneg_of_mem_pos
          (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨y, _, rfl⟩; exact Q.sq_nonneg _) hmem_sq hpos_elem
        exact Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add _)) (Q.add_lt_add_of_lt_of_le hmap_pos htail_nn)
      | tail _ hbm =>
        exact Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add _)) (Q.add_lt_add_of_le_of_lt hmap_nn (ih ham hbm))

/-! ### Finite Strict Jensen's Inequality -/

def StrictConvexOn (φ : Q → Q) (lo hi : Q) : Prop :=
  (∀ a b, a ≈q b → φ a ≈q φ b) ∧
  (∀ x y t, lo ≤q x → x ≤q hi → lo ≤q y → y ≤q hi →
    ¬(x ≈q y) → Q.zero <q t → t <q Q.one →
    φ ((Q.one -q t) *q x +q t *q y) <q (Q.one -q t) *q φ x +q t *q φ y)

theorem weak_convex_of_strict {φ : Q → Q} {lo hi : Q} (hφ : StrictConvexOn φ lo hi)
    {x y t : Q} (hxlo : lo ≤q x) (hxhi : x ≤q hi) (hylo : lo ≤q y) (hyhi : y ≤q hi)
    (ht0 : Q.zero <q t) (ht1 : t <q Q.one) :
    φ ((Q.one -q t) *q x +q t *q y) ≤q (Q.one -q t) *q φ x +q t *q φ y := by
  by_cases hxy : x ≈q y
  · have hsum1 : (Q.one -q t) +q t ≈q Q.one := by
      unfold Q.eqv; simp only [Q.add_num, Q.add_den, Q.sub_num, Q.sub_den, Q.one_num, Q.one_den,
        Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one]; omega
    have hcomb : ((Q.one -q t) *q x +q t *q y) ≈q x :=
      Q.eqv_trans (Q.add_congr (Q.eqv_refl ((Q.one -q t) *q x)) (Q.mul_congr (Q.eqv_refl t) (Q.eqv_symm hxy)))
        (Q.eqv_trans (Q.eqv_symm (Q.right_distrib (Q.one -q t) t x))
          (Q.eqv_trans (Q.mul_congr hsum1 (Q.eqv_refl x)) (Q.one_mul x)))
    have hr : (Q.one -q t) *q φ x +q t *q φ y ≈q φ x :=
      Q.eqv_trans (Q.add_congr (Q.eqv_refl ((Q.one -q t) *q φ x)) (Q.mul_congr (Q.eqv_refl t) (Q.eqv_symm (hφ.1 x y hxy))))
        (Q.eqv_trans (Q.eqv_symm (Q.right_distrib (Q.one -q t) t (φ x)))
          (Q.eqv_trans (Q.mul_congr hsum1 (Q.eqv_refl (φ x))) (Q.one_mul (φ x))))
    exact Q.le_of_eqv (Q.eqv_trans (hφ.1 _ _ hcomb) (Q.eqv_symm hr))
  · exact Q.le_of_lt (hφ.2 x y t hxlo hxhi hylo hyhi hxy ht0 ht1)

theorem avg_in_bounds {xs : List Q} {lo hi : Q} (hne : xs ≠ [])
    (hb : ∀ x ∈ xs, lo ≤q x ∧ x ≤q hi) :
    let npos := Q.ofNat_pos (list_len_pos hne)
    lo ≤q Q.divPos (qsum xs) (Q.ofNat xs.length) npos ∧
    Q.divPos (qsum xs) (Q.ofNat xs.length) npos ≤q hi := by
  have hbounds : Q.ofNat xs.length *q lo ≤q qsum xs ∧ qsum xs ≤q Q.ofNat xs.length *q hi := by
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons x ys ih =>
      simp only [List.length_cons, qsum]
      have hx := hb x (List.Mem.head _)
      have hlen : Q.ofNat (ys.length + 1) ≈q Q.one +q Q.ofNat ys.length := by
        unfold Q.eqv; simp; omega
      cases ys with
      | nil =>
        simp only [List.length_nil, qsum]
        have h1lo : Q.ofNat (0 + 1) *q lo ≈q lo := by unfold Q.eqv; simp
        have h1hi : hi ≈q Q.ofNat (0 + 1) *q hi := by unfold Q.eqv; simp
        exact ⟨Q.le_of_eqv_left h1lo (Q.le_of_eqv_right hx.1 (Q.eqv_symm (Q.add_zero x))),
               Q.le_of_eqv_left (Q.add_zero x) (Q.le_of_eqv_right hx.2 h1hi)⟩
      | cons y zs =>
        have ih_b := ih (by simp) (fun z hz => hb z (List.Mem.tail _ hz))
        have hlo1 : Q.ofNat ((y :: zs).length + 1) *q lo ≈q lo +q Q.ofNat (y :: zs).length *q lo :=
          Q.eqv_trans (Q.mul_congr hlen (Q.eqv_refl lo))
            (Q.eqv_trans (Q.right_distrib Q.one (Q.ofNat (y :: zs).length) lo)
              (Q.add_congr (Q.one_mul lo) (Q.eqv_refl (Q.ofNat (y :: zs).length *q lo))))
        have hhi1 : Q.ofNat ((y :: zs).length + 1) *q hi ≈q hi +q Q.ofNat (y :: zs).length *q hi :=
          Q.eqv_trans (Q.mul_congr hlen (Q.eqv_refl hi))
            (Q.eqv_trans (Q.right_distrib Q.one (Q.ofNat (y :: zs).length) hi)
              (Q.add_congr (Q.one_mul hi) (Q.eqv_refl (Q.ofNat (y :: zs).length *q hi))))
        exact ⟨Q.le_of_eqv_left hlo1 (Q.add_le_add hx.1 ih_b.1),
               Q.le_of_eqv_right (Q.add_le_add hx.2 ih_b.2) (Q.eqv_symm hhi1)⟩
  have hnpos := Q.ofNat_pos (list_len_pos hne)
  exact ⟨(Q.le_divPos_iff hnpos).mpr (Q.le_of_eqv_left (Q.mul_comm _ _) hbounds.1),
         (Q.divPos_le_iff hnpos).mpr (Q.le_of_eqv_right hbounds.2 (Q.mul_comm _ _))⟩

private theorem jensen_step_identity (x : Q) (ys : List Q) (hyn : ys ≠ []) :
    let hys_pos := Q.ofNat_pos (list_len_pos hyn)
    let hxy_pos := Q.ofNat_pos (list_len_pos (List.cons_ne_nil x ys))
    let t := Q.divPos Q.one (Q.ofNat (ys.length + 1)) hxy_pos
    let avg_ys := Q.divPos (qsum ys) (Q.ofNat ys.length) hys_pos
    let avg_all := Q.divPos (qsum (x :: ys)) (Q.ofNat (x :: ys).length) hxy_pos
    Q.zero <q t ∧ t <q Q.one ∧
    (Q.one -q t) *q avg_ys +q t *q x ≈q avg_all := by
  intro hys_pos hxy_pos t avg_ys avg_all
  have ht0 : Q.zero <q t := Q.divPos_pos (by unfold Q.lt; simp) hxy_pos
  have ht1 : t <q Q.one := by
    refine (Q.divPos_lt_iff hxy_pos).mpr ?_
    have hlen : 1 ≤ ys.length := list_len_pos hyn
    unfold Q.lt; simp; omega
  refine ⟨ht0, ht1, ?_⟩
  have h1mt : Q.one -q t ≈q Q.divPos (Q.ofNat ys.length) (Q.ofNat (ys.length + 1)) hxy_pos := by
    apply Q.eqv_symm
    refine (Q.divPos_eqv_iff hxy_pos).mpr ?_
    have h1 : (Q.one -q t) *q Q.ofNat (ys.length + 1) ≈q Q.ofNat (ys.length + 1) -q Q.one := by
      have hm := Q.right_distrib_sub Q.one t (Q.ofNat (ys.length + 1))
      have ht_c : t *q Q.ofNat (ys.length + 1) ≈q Q.one := Q.divPos_mul_cancel Q.one _ hxy_pos
      exact Q.eqv_trans hm (Q.sub_congr (Q.one_mul _) ht_c)
    have h2 : Q.ofNat (ys.length + 1) -q Q.one ≈q Q.ofNat ys.length := by
      unfold Q.eqv; simp; omega
    exact Q.eqv_symm (Q.eqv_trans h1 h2)
  have hleft : (Q.one -q t) *q avg_ys ≈q Q.divPos (qsum ys) (Q.ofNat (ys.length + 1)) hxy_pos := by
    have h1 := Q.mul_congr h1mt (Q.eqv_refl avg_ys)
    have h2 : Q.divPos (Q.ofNat ys.length) (Q.ofNat (ys.length + 1)) hxy_pos *q avg_ys ≈q
        Q.divPos (qsum ys) (Q.ofNat (ys.length + 1)) hxy_pos := by
      unfold Q.eqv; simp [avg_ys]; ac_rfl
    exact Q.eqv_trans h1 h2
  have hright : t *q x ≈q Q.divPos x (Q.ofNat (ys.length + 1)) hxy_pos := by
    unfold Q.eqv; simp [t]; ac_rfl
  calc (Q.one -q t) *q avg_ys +q t *q x
      ≈q Q.divPos (qsum ys) (Q.ofNat (ys.length + 1)) hxy_pos +q Q.divPos x (Q.ofNat (ys.length + 1)) hxy_pos :=
         Q.add_congr hleft hright
    _ ≈q Q.divPos (qsum ys +q x) (Q.ofNat (ys.length + 1)) hxy_pos := Q.eqv_symm (Q.divPos_add hxy_pos)
    _ ≈q avg_all := Q.divPos_congr (Q.add_comm (qsum ys) x) (Q.eqv_refl _) hxy_pos hxy_pos

private theorem jensen_coeff_identity (A B : Q) (k : Nat)
    (hk_pos : Q.zero <q Q.ofNat (k + 1)) :
    Q.ofNat (k + 1) *q
      ((Q.one -q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos) *q A +q
        Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos *q B) ≈q
      B +q Q.ofNat k *q A := by
  have hc1 : Q.ofNat (k + 1) *q (Q.one -q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos) ≈q Q.ofNat k := by
    have h1 : Q.ofNat (k + 1) *q (Q.one -q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos) ≈q
        Q.ofNat (k + 1) -q Q.one :=
      Q.eqv_trans (Q.left_distrib_sub _ _ _) (Q.sub_congr (Q.mul_one _) (Q.mul_divPos_cancel Q.one _ hk_pos))
    have h2 : Q.ofNat (k + 1) -q Q.one ≈q Q.ofNat k := by unfold Q.eqv; simp; omega
    exact Q.eqv_trans h1 h2
  have hc2 : Q.ofNat (k + 1) *q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos ≈q Q.one :=
    Q.mul_divPos_cancel Q.one _ hk_pos
  calc Q.ofNat (k + 1) *q
        ((Q.one -q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos) *q A +q
          Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos *q B)
      ≈q (Q.ofNat (k + 1) *q (Q.one -q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos)) *q A +q
         (Q.ofNat (k + 1) *q Q.divPos Q.one (Q.ofNat (k + 1)) hk_pos) *q B :=
         Q.eqv_trans (Q.left_distrib _ _ _)
           (Q.add_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.eqv_symm (Q.mul_assoc _ _ _)))
    _ ≈q Q.ofNat k *q A +q Q.one *q B :=
         Q.add_congr (Q.mul_congr hc1 (Q.eqv_refl _)) (Q.mul_congr hc2 (Q.eqv_refl _))
    _ ≈q B +q Q.ofNat k *q A :=
         Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (Q.one_mul _)) (Q.add_comm _ _)

theorem weak_jensen_finite {φ : Q → Q} {lo hi : Q} (hφ : StrictConvexOn φ lo hi)
    (xs : List Q) (hne : xs ≠ []) (hb : ∀ x ∈ xs, lo ≤q x ∧ x ≤q hi) :
    let hpos := Q.ofNat_pos (list_len_pos hne)
    Q.ofNat xs.length *q φ (Q.divPos (qsum xs) (Q.ofNat xs.length) hpos) ≤q qsum (xs.map φ) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x ys ih =>
    cases ys with
    | nil =>
      intro hpos
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, qsum]
      have havg : Q.divPos (x +q Q.zero) (Q.ofNat 1) hpos ≈q x := by unfold Q.eqv; simp
      exact Q.le_of_eqv (Q.eqv_trans (Q.eqv_trans (Q.one_mul _) (hφ.1 _ _ havg)) (Q.eqv_symm (Q.add_zero _)))
    | cons y zs =>
      intro hxy_pos
      have hyn : y :: zs ≠ [] := List.cons_ne_nil y zs
      have hys_pos := Q.ofNat_pos (list_len_pos hyn)
      have ih_le := ih hyn (fun z hz => hb z (List.Mem.tail _ hz))
      have hstep := jensen_step_identity x (y :: zs) hyn
      have hx_b := hb x (List.Mem.head _)
      have hys_b := avg_in_bounds hyn (fun z hz => hb z (List.Mem.tail _ hz))
      have hwc := weak_convex_of_strict hφ hys_b.1 hys_b.2 hx_b.1 hx_b.2 hstep.1 hstep.2.1
      have hphi_eq := hφ.1 _ _ (Q.eqv_symm hstep.2.2)
      have hle_comb := Q.le_of_eqv_left hphi_eq hwc
      have hmul := Q.mul_le_mul_of_nonneg_left hle_comb (Q.le_of_lt hxy_pos)
      have hstep_le := Q.le_of_eqv_right hmul
        (jensen_coeff_identity (φ (Q.divPos (qsum (y :: zs)) (Q.ofNat (y :: zs).length) hys_pos)) (φ x)
          (y :: zs).length hxy_pos)
      exact Q.le_trans hstep_le (Q.add_le_add (Q.le_refl _) ih_le)

/-- Finite strict Jensen's inequality: for any strictly convex `φ` on `[lo, hi]`
and any nonempty list `xs` in `[lo, hi]` containing two unequal elements,
`n * φ(avg xs) < ∑ φ(x_i)`. -/
theorem strict_jensen_finite {φ : Q → Q} {lo hi : Q} (hφ : StrictConvexOn φ lo hi)
    (xs : List Q) (hne : xs ≠ []) (hb : ∀ x ∈ xs, lo ≤q x ∧ x ≤q hi)
    (hsplit : ∃ a ∈ xs, ∃ b ∈ xs, ¬(a ≈q b)) :
    let hpos := Q.ofNat_pos (list_len_pos hne)
    Q.ofNat xs.length *q φ (Q.divPos (qsum xs) (Q.ofNat xs.length) hpos) <q qsum (xs.map φ) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x ys ih =>
    rcases hsplit with ⟨a, ha, b, hb_mem, hne_ab⟩
    cases ys with
    | nil =>
      cases ha with
      | head => cases hb_mem with | head => exact False.elim (hne_ab (Q.eqv_refl x)) | tail _ h => cases h
      | tail _ h => cases h
    | cons y zs =>
      intro hxy_pos
      have hyn : y :: zs ≠ [] := List.cons_ne_nil y zs
      have hys_pos := Q.ofNat_pos (list_len_pos hyn)
      have hstep := jensen_step_identity x (y :: zs) hyn
      have hx_b := hb x (List.Mem.head _)
      have hys_b := avg_in_bounds hyn (fun z hz => hb z (List.Mem.tail _ hz))
      have hphi_eq := hφ.1 _ _ (Q.eqv_symm hstep.2.2)
      by_cases htail_split : ∃ u ∈ (y :: zs), ∃ v ∈ (y :: zs), ¬(u ≈q v)
      · have ih_lt := ih hyn (fun z hz => hb z (List.Mem.tail _ hz)) htail_split
        have hwc := weak_convex_of_strict hφ hys_b.1 hys_b.2 hx_b.1 hx_b.2 hstep.1 hstep.2.1
        have hstep_le := Q.le_of_eqv_right
          (Q.mul_le_mul_of_nonneg_left (Q.le_of_eqv_left hphi_eq hwc) (Q.le_of_lt hxy_pos))
          (jensen_coeff_identity (φ (Q.divPos (qsum (y :: zs)) (Q.ofNat (y :: zs).length) hys_pos)) (φ x)
            (y :: zs).length hxy_pos)
        exact Q.lt_of_le_of_lt hstep_le (Q.add_lt_add_of_le_of_lt (Q.le_refl _) ih_lt)
      · have hall_eq_y : ∀ u ∈ (y :: zs), u ≈q y := by
          intro u hu
          exact Classical.byContradiction (fun hnu => htail_split ⟨u, hu, y, List.Mem.head _, hnu⟩)
        have havg_eq_y : Q.divPos (qsum (y :: zs)) (Q.ofNat (y :: zs).length) hys_pos ≈q y :=
          (Q.divPos_eqv_iff hys_pos).mpr (Q.eqv_trans (qsum_const hall_eq_y) (Q.mul_comm _ _))
        have hne_avg_x : ¬(Q.divPos (qsum (y :: zs)) (Q.ofNat (y :: zs).length) hys_pos ≈q x) := by
          intro heq
          have hyx : y ≈q x := Q.eqv_trans (Q.eqv_symm havg_eq_y) heq
          have hall_x : ∀ u ∈ (x :: y :: zs), u ≈q x := by
            intro u hu; cases hu with
            | head => exact Q.eqv_refl x
            | tail _ hum => exact Q.eqv_trans (hall_eq_y u hum) hyx
          exact hne_ab (Q.eqv_trans (hall_x a ha) (Q.eqv_symm (hall_x b hb_mem)))
        have hsc := hφ.2 _ x _ hys_b.1 hys_b.2 hx_b.1 hx_b.2 hne_avg_x hstep.1 hstep.2.1
        have hstep_lt := Q.lt_of_eqv_right
          (Q.mul_lt_mul_of_pos_left (Q.lt_of_eqv_left hphi_eq hsc) hxy_pos)
          (jensen_coeff_identity (φ (Q.divPos (qsum (y :: zs)) (Q.ofNat (y :: zs).length) hys_pos)) (φ x)
            (y :: zs).length hxy_pos)
        have hweak_tail := weak_jensen_finite hφ (y :: zs) hyn (fun z hz => hb z (List.Mem.tail _ hz))
        exact Q.lt_of_lt_of_le hstep_lt (Q.add_le_add (Q.le_refl _) hweak_tail)

/-! ## Section 2: Classical (4+n)D Warped Compactification & 6D Rugby-Ball Obstructions -/

/-- Exact 4D Ricci trace induced by `(4+n)D` stress-energy `(T4, Tn)`:
`R^(4)_μ^μ = κ² (T4 - 4/(n+2) (T4 + Tn))`. -/
def ricci4Trace (n : Nat) (kappaSq T4 Tn : Q) : Q :=
  let den := Q.ofNat (n + 2)
  let hden : Q.zero <q den := Q.ofNat_pos (by omega)
  kappaSq *q (T4 -q Q.divPos (Q.ofNat 4 *q (T4 +q Tn)) den hden)

/-- Simplified algebraic form `κ² * ((n - 2) * T4 - 4 * Tn) / (n + 2)`. -/
theorem ricci4Trace_exact_form (n : Nat) (kappaSq T4 Tn : Q) :
    let den := Q.ofNat (n + 2)
    let hden : Q.zero <q den := Q.ofNat_pos (by omega)
    ricci4Trace n kappaSq T4 Tn ≈q
      kappaSq *q Q.divPos (Q.ofInt (Int.ofNat n - 2) *q T4 -q Q.ofNat 4 *q Tn) den hden := by
  intro den hden
  unfold ricci4Trace
  apply Q.mul_congr (Q.eqv_refl _)
  have hT4 : T4 ≈q Q.divPos (T4 *q den) den hden :=
    Q.eqv_symm ((Q.divPos_eqv_iff hden).mpr (Q.eqv_refl _))
  have hsub : T4 -q Q.divPos (Q.ofNat 4 *q (T4 +q Tn)) den hden ≈q
      Q.divPos (T4 *q den -q Q.ofNat 4 *q (T4 +q Tn)) den hden :=
    Q.eqv_trans (Q.sub_congr hT4 (Q.eqv_refl _)) (Q.eqv_symm (Q.divPos_sub hden))
  refine Q.eqv_trans hsub (Q.divPos_congr ?_ (Q.eqv_refl _) hden hden)
  have hden_sub : (den -q Q.ofNat 4) ≈q Q.ofInt (Int.ofNat n - 2) := by
    unfold Q.eqv; simp [den]; omega
  calc T4 *q den -q Q.ofNat 4 *q (T4 +q Tn)
      ≈q den *q T4 -q (Q.ofNat 4 *q T4 +q Q.ofNat 4 *q Tn) :=
         Q.sub_congr (Q.mul_comm _ _) (Q.left_distrib _ _ _)
    _ ≈q (den *q T4 -q Q.ofNat 4 *q T4) -q Q.ofNat 4 *q Tn := by
         unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den,
           Int.add_mul, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl
    _ ≈q (den -q Q.ofNat 4) *q T4 -q Q.ofNat 4 *q Tn :=
         Q.sub_congr (Q.eqv_symm (Q.right_distrib_sub _ _ _)) (Q.eqv_refl _)
    _ ≈q Q.ofInt (Int.ofNat n - 2) *q T4 -q Q.ofNat 4 *q Tn :=
         Q.sub_congr (Q.mul_congr hden_sub (Q.eqv_refl _)) (Q.eqv_refl _)

/-- 4D Ricci trace coefficient of a localized 3-brane tension `σ` (`T4 = -4σ, Tn = 0`):
`c_brane(n) = 4 * (2 - n) / (n + 2)`. -/
def braneCoeff (n : Nat) : Q :=
  Q.divPos (Q.ofInt (4 * (2 - Int.ofNat n))) (Q.ofNat (n + 2)) (Q.ofNat_pos (by omega))

theorem ricci4Trace_localized_brane (n : Nat) (kappaSq sigma : Q) :
    ricci4Trace n kappaSq (Q.ofInt (-4) *q sigma) Q.zero ≈q
      kappaSq *q braneCoeff n *q sigma := by
  let den := Q.ofNat (n + 2)
  have hden : Q.zero <q den := Q.ofNat_pos (by omega)
  have h1 := ricci4Trace_exact_form n kappaSq (Q.ofInt (-4) *q sigma) Q.zero
  have hnum : Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q sigma) -q Q.ofNat 4 *q Q.zero ≈q
      Q.ofInt (4 * (2 - Int.ofNat n)) *q sigma := by
    have hsub : Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q sigma) -q Q.ofNat 4 *q Q.zero ≈q
        Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q sigma) :=
      Q.eqv_trans (Q.sub_congr (Q.eqv_refl _) (Q.mul_zero _)) (Q.sub_zero _)
    have hc : Q.ofInt (Int.ofNat n - 2) *q Q.ofInt (-4) ≈q Q.ofInt (4 * (2 - Int.ofNat n)) := by
      unfold Q.eqv; simp; omega
    exact Q.eqv_trans hsub
      (Q.eqv_trans (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.mul_congr hc (Q.eqv_refl _)))
  have hdiv : Q.divPos (Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q sigma) -q Q.ofNat 4 *q Q.zero) den hden ≈q
      braneCoeff n *q sigma := by
    have hmul : Q.divPos (Q.ofInt (4 * (2 - Int.ofNat n)) *q sigma) den hden ≈q
        braneCoeff n *q sigma := by
      unfold braneCoeff Q.eqv; simp [den]; ac_rfl
    exact Q.eqv_trans (Q.divPos_congr hnum (Q.eqv_refl _) hden hden) hmul
  exact Q.eqv_trans h1 (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hdiv) (Q.eqv_symm (Q.mul_assoc _ _ _)))

/-- Exact localized-brane vanishing theorem: `c_brane(n) = 0 ↔ n = 2`. -/
theorem braneCoeff_eq_zero_iff (n : Nat) : braneCoeff n ≈q Q.zero ↔ n = 2 := by
  unfold braneCoeff Q.eqv; simp; omega

theorem braneCoeff_n1_exact : braneCoeff 1 ≈q Q.divPos (Q.ofNat 4) (Q.ofNat 3) (Q.ofNat_pos (by omega)) := by
  unfold braneCoeff Q.eqv; simp

theorem braneCoeff_n1_pos : Q.zero <q braneCoeff 1 := by
  unfold braneCoeff Q.lt; simp

/-- For all codimensions `n ≥ 3`, localized 3-brane tension contributes strictly negatively
(`c_brane(n) < 0`) to `R^(4)_μ^μ`, disproving the expectation that `n ≥ 3` automatically avoids
tension-induced curvature feedback. -/
theorem braneCoeff_ge3_neg (n : Nat) (hn : 3 ≤ n) : braneCoeff n <q Q.zero := by
  unfold braneCoeff Q.lt; simp; omega

/-- Pure bulk cosmological constant `(T4 = -4ρ, Tn = -nρ)` produces `R^(4)_μ^μ = 8/(n+2) κ² ρ`. -/
theorem bulkLambdaTrace_exact (n : Nat) (kappaSq rho : Q) :
    let den := Q.ofNat (n + 2)
    let hden : Q.zero <q den := Q.ofNat_pos (by omega)
    ricci4Trace n kappaSq (Q.ofInt (-4) *q rho) (Q.neg (Q.ofNat n *q rho)) ≈q
      Q.divPos (Q.ofNat 8) den hden *q kappaSq *q rho := by
  intro den hden
  have h1 := ricci4Trace_exact_form n kappaSq (Q.ofInt (-4) *q rho) (Q.neg (Q.ofNat n *q rho))
  have hnum : Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q rho) -q Q.ofNat 4 *q Q.neg (Q.ofNat n *q rho) ≈q
      Q.ofNat 8 *q rho := by
    have ha : Q.ofInt (Int.ofNat n - 2) *q Q.ofInt (-4) ≈q Q.ofInt (-4 * Int.ofNat n + 8) := by
      unfold Q.eqv; simp; omega
    have hb : Q.ofNat 4 *q Q.neg (Q.ofNat n *q rho) ≈q Q.neg (Q.ofInt (4 * Int.ofNat n) *q rho) := by
      unfold Q.eqv; simp [Int.mul_neg, Int.neg_mul, Int.mul_assoc]
    have hc : (Q.ofInt (-4 * Int.ofNat n + 8) +q Q.ofInt (4 * Int.ofNat n)) ≈q Q.ofNat 8 := by
      unfold Q.eqv; simp; omega
    calc Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q rho) -q Q.ofNat 4 *q Q.neg (Q.ofNat n *q rho)
        ≈q (Q.ofInt (Int.ofNat n - 2) *q Q.ofInt (-4)) *q rho -q Q.neg (Q.ofInt (4 * Int.ofNat n) *q rho) :=
           Q.sub_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) hb
      _ ≈q Q.ofInt (-4 * Int.ofNat n + 8) *q rho +q Q.ofInt (4 * Int.ofNat n) *q rho :=
           Q.add_congr (Q.mul_congr ha (Q.eqv_refl _)) (Q.neg_neg _)
      _ ≈q (Q.ofInt (-4 * Int.ofNat n + 8) +q Q.ofInt (4 * Int.ofNat n)) *q rho :=
           Q.eqv_symm (Q.right_distrib _ _ _)
      _ ≈q Q.ofNat 8 *q rho := Q.mul_congr hc (Q.eqv_refl _)
  have hdiv : Q.divPos (Q.ofInt (Int.ofNat n - 2) *q (Q.ofInt (-4) *q rho) -q
        Q.ofNat 4 *q Q.neg (Q.ofNat n *q rho)) den hden ≈q
      Q.divPos (Q.ofNat 8) den hden *q rho := by
    have hmul : Q.divPos (Q.ofNat 8 *q rho) den hden ≈q Q.divPos (Q.ofNat 8) den hden *q rho := by
      unfold Q.eqv; simp; ac_rfl
    exact Q.eqv_trans (Q.divPos_congr hnum (Q.eqv_refl _) hden hden) hmul
  calc ricci4Trace n kappaSq (Q.ofInt (-4) *q rho) (Q.neg (Q.ofNat n *q rho))
      ≈q kappaSq *q (Q.divPos (Q.ofNat 8) den hden *q rho) := Q.eqv_trans h1 (Q.mul_congr (Q.eqv_refl _) hdiv)
    _ ≈q Q.divPos (Q.ofNat 8) den hden *q kappaSq *q rho := by unfold Q.eqv; simp; ac_rfl

/-- Concrete finite symmetric graph model of a closed compact transverse manifold `M`,
proving that any discrete Laplacian / divergence term sums identically to zero without boundary terms. -/
structure FiniteWarpedGraph (m : Nat) where
  w : Nat → Nat → Q
  hsym : ∀ u v, w u v ≈q w v u

def FiniteWarpedGraph.laplacianAt {m : Nat} (G : FiniteWarpedGraph m) (f : Nat → Q) (u : Nat) : Q :=
  qsum ((List.range m).map (fun v => G.w u v *q (f v -q f u)))

theorem FiniteWarpedGraph.discrete_divergence_zero {m : Nat} (G : FiniteWarpedGraph m) (f : Nat → Q) :
    qsum ((List.range m).map (G.laplacianAt f)) ≈q Q.zero := by
  let S := qsum ((List.range m).map (G.laplacianAt f))
  have hswap : S ≈q qsum ((List.range m).map (fun v => qsum ((List.range m).map (fun u => G.w u v *q (f v -q f u))))) :=
    qsum_map_swap (List.range m) (List.range m) (fun u v => G.w u v *q (f v -q f u))
  have hanti : ∀ u v, G.w u v *q (f v -q f u) +q G.w v u *q (f u -q f v) ≈q Q.zero := by
    intro u v
    have h1 : G.w v u *q (f u -q f v) ≈q G.w u v *q (f u -q f v) :=
      Q.mul_congr (Q.eqv_symm (G.hsym u v)) (Q.eqv_refl _)
    have h2 : (f v -q f u) +q (f u -q f v) ≈q Q.zero :=
      Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.neg_sub (f v) (f u))))
        (Q.add_neg_self (f v -q f u))
    calc G.w u v *q (f v -q f u) +q G.w v u *q (f u -q f v)
        ≈q G.w u v *q (f v -q f u) +q G.w u v *q (f u -q f v) := Q.add_congr (Q.eqv_refl _) h1
      _ ≈q G.w u v *q ((f v -q f u) +q (f u -q f v)) := Q.eqv_symm (Q.left_distrib _ _ _)
      _ ≈q G.w u v *q Q.zero := Q.mul_congr (Q.eqv_refl _) h2
      _ ≈q Q.zero := Q.mul_zero _
  have h2S_eq : S +q S ≈q qsum ((List.range m).map (fun u =>
      qsum ((List.range m).map (fun v => G.w u v *q (f v -q f u) +q G.w v u *q (f u -q f v))))) := by
    have houter : S +q S ≈q qsum ((List.range m).map (fun u =>
        qsum ((List.range m).map (fun v => G.w u v *q (f v -q f u))) +q
        qsum ((List.range m).map (fun v => G.w v u *q (f u -q f v))))) := by
      have hmap := qsum_map_add (List.range m)
        (fun u => qsum ((List.range m).map (fun v => G.w u v *q (f v -q f u))))
        (fun u => qsum ((List.range m).map (fun v => G.w v u *q (f u -q f v))))
      exact Q.eqv_trans (Q.add_congr (Q.eqv_refl _) hswap) (Q.eqv_symm hmap)
    refine Q.eqv_trans houter (qsum_congr_map _ _ _ (fun u _ => ?_))
    exact Q.eqv_symm (qsum_map_add (List.range m) (fun v => G.w u v *q (f v -q f u)) (fun v => G.w v u *q (f u -q f v)))
  have h2S_zero : S +q S ≈q Q.zero := by
    refine Q.eqv_trans h2S_eq (qsum_eqv_zero (fun z hz => ?_))
    rw [List.mem_map] at hz; rcases hz with ⟨u, _, rfl⟩
    exact qsum_eqv_zero (fun z' hz' => by rw [List.mem_map] at hz'; rcases hz' with ⟨v, _, rfl⟩; exact hanti u v)
  have h2_mul : Q.ofNat 2 *q S ≈q S +q S := by
    have ha : Q.ofNat 2 ≈q Q.one +q Q.one := by unfold Q.eqv; simp
    exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl S))
      (Q.eqv_trans (Q.right_distrib Q.one Q.one S) (Q.add_congr (Q.one_mul S) (Q.one_mul S)))
  exact Q.eqv_of_mul_eqv_mul_pos_left (Q.ofNat_pos (by omega))
    (Q.eqv_trans h2_mul (Q.eqv_trans h2S_zero (Q.eqv_symm (Q.mul_zero (Q.ofNat 2)))))

/-- Integrated warped Einstein equation (Schmidhuber eq. (2.2) integrated over `M_eps`):
`k^2 * I2 + (2/(n+2)) * I_lam = phi_bdy`, where `I2 = ∫ e^{2α} √g̃ > 0`. -/
structure WarpedIntegrability where
  n : Nat
  hn : 1 ≤ n
  k2 : Q
  I2 : Q
  I_lam : Q
  phi_bdy : Q
  hI2 : Q.zero <q I2
  heq : k2 *q I2 +q Q.divPos (Q.ofNat 2 *q I_lam) (Q.ofNat (n + 2)) (Q.ofNat_pos (by omega)) ≈q phi_bdy

/-- Smooth compactification (`phi_bdy = 0`) uniquely fixes `k^2`: `k^2` is NOT a free modulus. -/
theorem smooth_compact_k2_uniquely_fixed (W : WarpedIntegrability) (hbdy : W.phi_bdy ≈q Q.zero) :
    W.k2 ≈q Q.divPos (Q.neg (Q.divPos (Q.ofNat 2 *q W.I_lam) (Q.ofNat (W.n + 2)) (Q.ofNat_pos (by omega)))) W.I2 W.hI2 := by
  apply Q.eqv_symm
  rw [Q.divPos_eqv_iff W.hI2]
  have h1 : W.k2 *q W.I2 +q Q.divPos (Q.ofNat 2 *q W.I_lam) (Q.ofNat (W.n + 2)) (Q.ofNat_pos (by omega)) ≈q Q.zero :=
    Q.eqv_trans W.heq hbdy
  let term := Q.divPos (Q.ofNat 2 *q W.I_lam) (Q.ofNat (W.n + 2)) (Q.ofNat_pos (by omega))
  have h1' : W.k2 *q W.I2 +q term ≈q Q.zero := h1
  have hadd := Q.add_congr h1' (Q.eqv_refl (Q.neg term))
  have hl : (W.k2 *q W.I2 +q term) +q Q.neg term ≈q W.k2 *q W.I2 :=
    Q.eqv_trans (Q.add_assoc _ _ _) (Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (Q.add_neg_self term)) (Q.add_zero _))
  have hr : Q.zero +q Q.neg term ≈q Q.neg term := Q.zero_add _
  exact Q.eqv_symm (Q.eqv_trans (Q.eqv_symm hl) (Q.eqv_trans hadd hr))

/-- Under smooth compactification (`phi_bdy = 0`), sign-definite `I_lam ≠ 0` forbids `k^2 = 0` for all `n ≥ 1`. -/
theorem no_flat_solution_sign_definite_lambda (W : WarpedIntegrability)
    (hbdy : W.phi_bdy ≈q Q.zero) (hlam : ¬(W.I_lam ≈q Q.zero)) :
    ¬(W.k2 ≈q Q.zero) := by
  intro hk0
  have h1 : W.k2 *q W.I2 ≈q Q.zero := Q.eqv_trans (Q.mul_congr hk0 (Q.eqv_refl _)) (Q.zero_mul _)
  have h2 : Q.divPos (Q.ofNat 2 *q W.I_lam) (Q.ofNat (W.n + 2)) (Q.ofNat_pos (by omega)) ≈q Q.zero := by
    have hsum := Q.eqv_trans W.heq hbdy
    have h3 : Q.zero +q Q.divPos (Q.ofNat 2 *q W.I_lam) (Q.ofNat (W.n + 2)) (Q.ofNat_pos (by omega)) ≈q Q.zero :=
      Q.eqv_trans (Q.add_congr (Q.eqv_symm h1) (Q.eqv_refl _)) hsum
    exact Q.eqv_trans (Q.eqv_symm (Q.zero_add _)) h3
  have hden := Q.ofNat_pos (n := W.n + 2) (by omega)
  have h3 : Q.ofNat 2 *q W.I_lam ≈q Q.zero := by
    rw [Q.divPos_eqv_iff hden] at h2
    exact Q.eqv_trans h2 (Q.zero_mul _)
  exact hlam (Q.eqv_of_mul_eqv_mul_pos_left (Q.ofNat_pos (by omega)) (Q.eqv_trans h3 (Q.eqv_symm (Q.mul_zero _))))

/-- Tension-shift flatness criterion: keeping bulk sources fixed and `phi_bdy = 0`, shifting localized
brane tension by `Δσ ≠ 0` (with warp weight `w0 > 0`, `κ² > 0`) preserves `k^2 = 0` if and only if `n = 2`. -/
theorem brane_tension_shift_flatness_iff_n_eq_2 (n : Nat) (kappaSq dSigma w0 dk2 : Q)
    (hkap : Q.zero <q kappaSq) (hds : ¬(dSigma ≈q Q.zero)) (hw0 : Q.zero <q w0)
    (hshift : dk2 ≈q kappaSq *q braneCoeff n *q dSigma *q w0) :
    dk2 ≈q Q.zero ↔ n = 2 := by
  constructor
  · intro hdk
    have hprod : kappaSq *q braneCoeff n *q dSigma *q w0 ≈q Q.zero := Q.eqv_trans (Q.eqv_symm hshift) hdk
    have h3 : kappaSq *q braneCoeff n *q dSigma ≈q Q.zero :=
      Q.eqv_of_mul_eqv_mul_ne_zero (Q.ne_eqv_of_gt hw0)
        (Q.eqv_trans (Q.mul_comm _ _) (Q.eqv_trans hprod (Q.eqv_symm (Q.mul_zero w0))))
    have h2 : kappaSq *q braneCoeff n ≈q Q.zero :=
      Q.eqv_of_mul_eqv_mul_ne_zero hds
        (Q.eqv_trans (Q.mul_comm _ _) (Q.eqv_trans h3 (Q.eqv_symm (Q.mul_zero dSigma))))
    have h1 : braneCoeff n ≈q Q.zero :=
      Q.eqv_of_mul_eqv_mul_ne_zero (Q.ne_eqv_of_gt hkap) (Q.eqv_trans h2 (Q.eqv_symm (Q.mul_zero kappaSq)))
    exact (braneCoeff_eq_zero_iff n).mp h1
  · intro hn2
    have hbc : braneCoeff n ≈q Q.zero := (braneCoeff_eq_zero_iff n).mpr hn2
    have hprod : kappaSq *q braneCoeff n *q dSigma *q w0 ≈q Q.zero :=
      Q.eqv_trans (Q.mul_congr (Q.mul_congr (Q.mul_congr (Q.eqv_refl _) hbc) (Q.eqv_refl _)) (Q.eqv_refl _))
        (Q.eqv_trans (Q.mul_congr (Q.mul_congr (Q.mul_zero _) (Q.eqv_refl _)) (Q.eqv_refl _))
          (Q.eqv_trans (Q.mul_congr (Q.zero_mul _) (Q.eqv_refl _)) (Q.zero_mul _)))
    exact Q.eqv_trans hshift hprod

/-- Flat 6D Gauss-Bonnet sum rule obstruction: if `∑ T_i` is fixed by topology (`κ₆² ∑ T_i = target`),
shifting one tension by `ΔT ≠ 0` violates the sum rule unless the remaining tensions shift by `-ΔT`. -/
theorem flat_bulk_gauss_bonnet_no_single_shift (kappa6Sq sumRest T0 dT target : Q)
    (hkap : ¬(kappa6Sq ≈q Q.zero))
    (hbefore : kappa6Sq *q (T0 +q sumRest) ≈q target)
    (hafter : kappa6Sq *q ((T0 +q dT) +q sumRest) ≈q target) :
    dT ≈q Q.zero := by
  have hsum := Q.eqv_of_mul_eqv_mul_ne_zero hkap (Q.eqv_trans hbefore (Q.eqv_symm hafter))
  have hdiff : ((T0 +q dT) +q sumRest) -q (T0 +q sumRest) ≈q Q.zero :=
    Q.sub_eqv_zero_iff.mpr (Q.eqv_symm hsum)
  have heq : ((T0 +q dT) +q sumRest) -q (T0 +q sumRest) ≈q dT := by
    have h1 : ((T0 +q dT) +q sumRest) -q (T0 +q sumRest) ≈q (T0 -q T0) +q (sumRest -q sumRest) +q dT := by
      unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den, Q.neg_num, Q.neg_den,
        Int.add_mul, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl
    exact Q.eqv_trans h1
      (Q.eqv_trans (Q.add_congr (Q.eqv_trans (Q.add_congr (Q.sub_self _) (Q.sub_self _)) (Q.zero_add _)) (Q.eqv_refl _))
        (Q.zero_add _))
  exact Q.eqv_trans (Q.eqv_symm heq) hdiff

/-- 6D Einstein-Maxwell ("rugby-ball") codimension-2 compactification equations. -/
structure RugbyBall6D where
  kappa6Sq : Q
  rho6 : Q
  e : Q
  aSq : Q
  B : Q
  beta : Q
  lambda4 : Q
  N : Nat
  hN : 1 ≤ N
  hkap : Q.zero <q kappa6Sq
  hrho : Q.zero <q rho6
  he : Q.zero <q e
  haSq : Q.zero <q aSq
  hB : Q.zero <q B
  hbeta : Q.zero <q beta
  h4d : Q.ofNat 4 *q lambda4 ≈q kappa6Sq *q (Q.ofNat 2 *q rho6 -q B *q B)
  h2d : Q.ofNat 2 ≈q aSq *q kappa6Sq *q (rho6 +q Q.divPos (Q.ofNat 3) (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q (B *q B))
  hflux : Q.ofNat 2 *q e *q beta *q aSq *q B ≈q Q.ofNat N

theorem rugby_ball_flat_iff (R : RugbyBall6D) :
    R.lambda4 ≈q Q.zero ↔ R.B *q R.B ≈q Q.ofNat 2 *q R.rho6 := by
  constructor
  · intro hlam
    have h4 := Q.eqv_trans (Q.mul_congr (Q.eqv_refl (Q.ofNat 4)) hlam) (Q.mul_zero _)
    have hdiff := Q.eqv_of_mul_eqv_mul_pos_left R.hkap
      (Q.eqv_trans (Q.eqv_symm R.h4d) (Q.eqv_trans h4 (Q.eqv_symm (Q.mul_zero _))))
    exact Q.eqv_symm (Q.sub_eqv_zero_iff.mp hdiff)
  · intro hB2
    have h4 := Q.eqv_trans R.h4d (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.sub_eqv_zero_iff.mpr (Q.eqv_symm hB2))) (Q.mul_zero _))
    exact Q.eqv_of_mul_eqv_mul_pos_left (Q.ofNat_pos (by omega)) (Q.eqv_trans h4 (Q.eqv_symm (Q.mul_zero _)))

/-- When `λ4 = 0`, 2D curvature + Dirac flux quantization uniquely lock `β²` to `(N² * κ₆⁴ * ρ₆) / (2 * e²)`. -/
theorem rugby_ball_flat_forces_quantized_beta_sq (R : RugbyBall6D) (hflat : R.lambda4 ≈q Q.zero) :
    Q.ofNat 2 *q R.e.sq *q R.beta.sq ≈q
      Q.ofNat (R.N * R.N) *q R.kappa6Sq.sq *q R.rho6 := by
  have hB2 : R.B *q R.B ≈q Q.ofNat 2 *q R.rho6 := (rugby_ball_flat_iff R).mp hflat
  have h2d_sub : R.rho6 +q Q.divPos (Q.ofNat 3) (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q (R.B *q R.B) ≈q
      Q.ofNat 4 *q R.rho6 := by
    have h32 : Q.divPos (Q.ofNat 3) (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q (Q.ofNat 2 *q R.rho6) ≈q
        Q.ofNat 3 *q R.rho6 := by
      unfold Q.eqv; simp; ac_rfl
    have h1 := Q.add_congr (Q.eqv_refl R.rho6) (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hB2) h32)
    have h2 : R.rho6 +q Q.ofNat 3 *q R.rho6 ≈q Q.ofNat 4 *q R.rho6 := by
      have ha : Q.one +q Q.ofNat 3 ≈q Q.ofNat 4 := by unfold Q.eqv; simp
      exact Q.eqv_trans (Q.add_congr (Q.eqv_symm (Q.one_mul R.rho6)) (Q.eqv_refl (Q.ofNat 3 *q R.rho6)))
        (Q.eqv_trans (Q.eqv_symm (Q.right_distrib Q.one (Q.ofNat 3) R.rho6)) (Q.mul_congr ha (Q.eqv_refl R.rho6)))
    exact Q.eqv_trans h1 h2
  have ha_inv : Q.ofNat 2 *q R.aSq *q R.kappa6Sq *q R.rho6 ≈q Q.one := by
    have h2' := Q.eqv_trans R.h2d (Q.mul_congr (Q.eqv_refl _) h2d_sub)
    have h4 : Q.ofNat 2 *q (Q.ofNat 2 *q R.aSq *q R.kappa6Sq *q R.rho6) ≈q Q.ofNat 2 *q Q.one := by
      unfold Q.eqv at h2' ⊢; simp at h2' ⊢
      calc 2 * (2 * R.aSq.num * R.kappa6Sq.num * R.rho6.num)
          = R.aSq.num * R.kappa6Sq.num * (4 * R.rho6.num) := by ac_rfl
        _ = 2 * (R.aSq.den * R.kappa6Sq.den * R.rho6.den) := h2'.symm
    exact Q.eqv_of_mul_eqv_mul_pos_left (Q.ofNat_pos (by omega)) h4
  have hflux_sq : Q.ofNat 4 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q (R.B *q R.B) ≈q Q.ofNat (R.N * R.N) := by
    have hsq := Q.sq_congr R.hflux
    have hl : (Q.ofNat 2 *q R.e *q R.beta *q R.aSq *q R.B).sq ≈q
        Q.ofNat 4 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q (R.B *q R.B) := by
      unfold Q.eqv; simp; ac_rfl
    have hr : (Q.ofNat R.N).sq ≈q Q.ofNat (R.N * R.N) := by
      unfold Q.eqv; simp [int_ofNat_mul]
    exact Q.eqv_trans (Q.eqv_symm hl) (Q.eqv_trans hsq hr)
  have ha_sq_inv : Q.ofNat 4 *q R.aSq.sq *q R.kappa6Sq.sq *q R.rho6.sq ≈q Q.one := by
    have hsq := Q.sq_congr ha_inv
    have hl : (Q.ofNat 2 *q R.aSq *q R.kappa6Sq *q R.rho6).sq ≈q
        Q.ofNat 4 *q R.aSq.sq *q R.kappa6Sq.sq *q R.rho6.sq := by
      unfold Q.eqv; simp; ac_rfl
    exact Q.eqv_trans (Q.eqv_symm hl) (Q.eqv_trans hsq (Q.mul_one Q.one))
  have h1 : Q.ofNat 8 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q R.rho6 ≈q Q.ofNat (R.N * R.N) := by
    have hsub : Q.ofNat 4 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q (R.B *q R.B) ≈q
        Q.ofNat 8 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q R.rho6 := by
      have hm := Q.mul_congr (Q.eqv_refl (Q.ofNat 4 *q R.e.sq *q R.beta.sq *q R.aSq.sq)) hB2
      have hre : Q.ofNat 4 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q (Q.ofNat 2 *q R.rho6) ≈q
          Q.ofNat 8 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q R.rho6 := by
        unfold Q.eqv; simp; ac_rfl
      exact Q.eqv_trans hm hre
    exact Q.eqv_trans (Q.eqv_symm hsub) hflux_sq
  have h2 := Q.mul_congr h1 (Q.eqv_refl (R.kappa6Sq.sq *q R.rho6))
  have hl2 : (Q.ofNat 8 *q R.e.sq *q R.beta.sq *q R.aSq.sq *q R.rho6) *q (R.kappa6Sq.sq *q R.rho6) ≈q
      (Q.ofNat 2 *q R.e.sq *q R.beta.sq) *q (Q.ofNat 4 *q R.aSq.sq *q R.kappa6Sq.sq *q R.rho6.sq) := by
    unfold Q.eqv; simp; ac_rfl
  have hl3 : (Q.ofNat 2 *q R.e.sq *q R.beta.sq) *q (Q.ofNat 4 *q R.aSq.sq *q R.kappa6Sq.sq *q R.rho6.sq) ≈q
      Q.ofNat 2 *q R.e.sq *q R.beta.sq :=
    Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) ha_sq_inv) (Q.mul_one _)
  have hr_assoc : Q.ofNat (R.N * R.N) *q (R.kappa6Sq.sq *q R.rho6) ≈q
      Q.ofNat (R.N * R.N) *q R.kappa6Sq.sq *q R.rho6 := Q.eqv_symm (Q.mul_assoc _ _ _)
  exact Q.eqv_trans (Q.eqv_symm hl3) (Q.eqv_trans (Q.eqv_symm hl2) (Q.eqv_trans h2 hr_assoc))

/-- Changing the brane deficit angle `β` (`β₁ ≠ β₂`) at fixed `(κ₆², ρ₆, e, N)` cannot preserve `λ4 = 0`. -/
theorem rugby_ball_tension_shift_destroys_flatness (R1 R2 : RugbyBall6D)
    (hkap : R1.kappa6Sq ≈q R2.kappa6Sq) (hrho : R1.rho6 ≈q R2.rho6)
    (he : R1.e ≈q R2.e) (hN : R1.N = R2.N) (hbeta_ne : ¬(R1.beta ≈q R2.beta))
    (hflat1 : R1.lambda4 ≈q Q.zero) (hflat2 : R2.lambda4 ≈q Q.zero) : False := by
  have hq1 := rugby_ball_flat_forces_quantized_beta_sq R1 hflat1
  have hq2 := rugby_ball_flat_forces_quantized_beta_sq R2 hflat2
  have hsame_rhs : Q.ofNat (R1.N * R1.N) *q R1.kappa6Sq.sq *q R1.rho6 ≈q
      Q.ofNat (R2.N * R2.N) *q R2.kappa6Sq.sq *q R2.rho6 := by
    rw [hN]; exact Q.mul_congr (Q.mul_congr (Q.eqv_refl _) (Q.sq_congr hkap)) hrho
  have hprod : (Q.ofNat 2 *q R1.e.sq) *q R1.beta.sq ≈q (Q.ofNat 2 *q R1.e.sq) *q R2.beta.sq := by
    have h1 := Q.eqv_trans hq1 hsame_rhs
    have h2 : (Q.ofNat 2 *q R2.e.sq) *q R2.beta.sq ≈q (Q.ofNat 2 *q R1.e.sq) *q R2.beta.sq :=
      Q.mul_congr (Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.sq_congr he))) (Q.eqv_refl _)
    exact Q.eqv_trans h1 (Q.eqv_trans (Q.eqv_symm hq2) h2)
  have h2e_pos : Q.zero <q Q.ofNat 2 *q R1.e.sq :=
    Q.mul_pos (Q.ofNat_pos (by omega)) (Q.sq_pos_of_ne_zero (Q.ne_eqv_of_gt R1.he))
  have hbeta_sq : R1.beta.sq ≈q R2.beta.sq := Q.eqv_of_mul_eqv_mul_pos_left h2e_pos hprod
  have hsum_pos : Q.zero <q R1.beta +q R2.beta :=
    Q.lt_of_eqv_left (Q.eqv_symm (Q.zero_add _)) (Q.add_lt_add_of_lt_of_le R1.hbeta (Q.le_of_lt R2.hbeta))
  have hdiff_sq : (R1.beta -q R2.beta) *q (R1.beta +q R2.beta) ≈q Q.zero := by
    have hfac : (R1.beta -q R2.beta) *q (R1.beta +q R2.beta) ≈q R1.beta.sq -q R2.beta.sq := by
      unfold Q.sq
      calc (R1.beta -q R2.beta) *q (R1.beta +q R2.beta)
          ≈q (R1.beta -q R2.beta) *q R1.beta +q (R1.beta -q R2.beta) *q R2.beta := Q.left_distrib _ _ _
        _ ≈q (R1.beta *q R1.beta -q R2.beta *q R1.beta) +q (R1.beta *q R2.beta -q R2.beta *q R2.beta) :=
             Q.add_congr (Q.right_distrib_sub _ _ _) (Q.right_distrib_sub _ _ _)
        _ ≈q (R1.beta *q R1.beta -q R2.beta *q R2.beta) +q (R1.beta *q R2.beta -q R2.beta *q R1.beta) := by
             unfold Q.eqv; simp only [Q.add_num, Q.add_den, Q.sub_num, Q.sub_den,
               Int.add_mul, Int.neg_mul, Int.mul_assoc]; ac_rfl
        _ ≈q (R1.beta *q R1.beta -q R2.beta *q R2.beta) +q Q.zero :=
             Q.add_congr (Q.eqv_refl _) (Q.sub_eqv_zero_iff.mpr (Q.mul_comm _ _))
        _ ≈q R1.beta *q R1.beta -q R2.beta *q R2.beta := Q.add_zero _
    exact Q.eqv_trans hfac (Q.sub_eqv_zero_iff.mpr hbeta_sq)
  have hdiff := Q.eqv_of_mul_eqv_mul_pos_left hsum_pos
    (Q.eqv_trans (Q.mul_comm _ _) (Q.eqv_trans hdiff_sq (Q.eqv_symm (Q.mul_zero _))))
  exact hbeta_ne (Q.sub_eqv_zero_iff.mp hdiff)

/-! ## Section 3: Exact 4-Step τ-Hierarchy, Str M² = 0 Necessity, & Strict-Convexity AdS No-Go -/

theorem hierarchy_quartic_scale (tau mPl : Q) :
    Q.pow (tau *q mPl) 4 ≈q Q.pow tau 4 *q Q.pow mPl 4 := by
  simp [Q.pow, Q.eqv]; ac_rfl

theorem hierarchy_quadratic_scale (tau mPl : Q) :
    (tau *q mPl).sq *q (tau *q tau *q mPl).sq ≈q Q.pow tau 6 *q Q.pow mPl 4 := by
  simp [Q.pow, Q.eqv]; ac_rfl

theorem hierarchy_quartic_mass_scale (tau mPl : Q) :
    Q.pow (tau *q tau *q mPl) 4 ≈q Q.pow tau 8 *q Q.pow mPl 4 := by
  simp [Q.pow, Q.eqv]; ac_rfl

/-- `Str M^2 = 0` necessity theorem (Schmidhuber eq. (3.5)):
If `|Str M^2| ≥ c2 * m_bulk^2` and `|F_fin| ≤ c4 * m_bulk^4` with `τ^2 * c4 < c2 / 2`,
then `|Λ^2 Str M^2 - F_fin| > (c2 / 2) * τ^6 * m_Pl^4` (solar-system scale overshoot). -/
theorem str_m2_zero_necessary (tau mPl strM2 fFin c2 c4 : Q)
    (htau : Q.zero <q tau) (hmPl : Q.zero <q mPl)
    (hstr : c2 *q (tau *q tau *q mPl).sq ≤q strM2.abs)
    (hfin : fFin.abs ≤q c4 *q Q.pow (tau *q tau *q mPl) 4)
    (hgap : tau.sq *q c4 <q Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega))) :
    let Lambda := tau *q mPl
    Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q Q.pow tau 6 *q Q.pow mPl 4 <q
      (Lambda.sq *q strM2 -q fFin).abs := by
  intro Lambda
  have hone : Q.zero <q Q.one := by unfold Q.lt; simp
  have hS_pos : Q.zero <q Q.pow tau 6 *q Q.pow mPl 4 := by
    have ht6 : Q.zero <q Q.pow tau 6 :=
      Q.mul_pos htau (Q.mul_pos htau (Q.mul_pos htau (Q.mul_pos htau (Q.mul_pos htau (Q.mul_pos htau hone)))))
    have hm4 : Q.zero <q Q.pow mPl 4 :=
      Q.mul_pos hmPl (Q.mul_pos hmPl (Q.mul_pos hmPl (Q.mul_pos hmPl hone)))
    exact Q.mul_pos ht6 hm4
  have h1 : c2 *q (Q.pow tau 6 *q Q.pow mPl 4) ≤q (Lambda.sq *q strM2).abs := by
    have hmul := Q.mul_le_mul_of_nonneg_left hstr (Q.sq_nonneg Lambda)
    have hl : c2 *q (Q.pow tau 6 *q Q.pow mPl 4) ≈q Lambda.sq *q (c2 *q (tau *q tau *q mPl).sq) := by
      simp [Lambda, Q.pow, Q.eqv]; ac_rfl
    exact Q.le_of_eqv_left hl (Q.le_of_eqv_right hmul (Q.eqv_symm (Q.abs_mul_nonneg (Q.sq_nonneg Lambda))))
  have h2 : fFin.abs ≤q (tau.sq *q c4) *q (Q.pow tau 6 *q Q.pow mPl 4) := by
    have hr : c4 *q Q.pow (tau *q tau *q mPl) 4 ≈q (tau.sq *q c4) *q (Q.pow tau 6 *q Q.pow mPl 4) := by
      simp [Q.pow, Q.eqv]; ac_rfl
    exact Q.le_of_eqv_right hfin hr
  have hc_sub : Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) <q c2 -q tau.sq *q c4 := by
    rw [Q.lt_iff_sub_pos] at hgap ⊢
    have hc2_split : c2 ≈q Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) +q
        Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) := by
      have h2 := Q.divPos_add (a := c2) (b := c2) (Q.ofNat_pos (n := 2) (by omega))
      have h2c : c2 +q c2 ≈q c2 *q Q.ofNat 2 := by
        have ha : Q.one +q Q.one ≈q Q.ofNat 2 := by unfold Q.eqv; simp
        exact Q.eqv_trans (Q.add_congr (Q.eqv_symm (Q.mul_one c2)) (Q.eqv_symm (Q.mul_one c2)))
          (Q.eqv_trans (Q.eqv_symm (Q.left_distrib c2 Q.one Q.one)) (Q.mul_congr (Q.eqv_refl c2) ha))
      have hd : Q.divPos (c2 +q c2) (Q.ofNat 2) (Q.ofNat_pos (by omega)) ≈q c2 :=
        (Q.divPos_eqv_iff (Q.ofNat_pos (n := 2) (by omega))).mpr h2c
      exact Q.eqv_symm (Q.eqv_trans (Q.eqv_symm h2) hd)
    have hdiff : (c2 -q tau.sq *q c4) -q Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) ≈q
        Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) -q tau.sq *q c4 := by
      have hs := Q.sub_congr (Q.sub_congr hc2_split (Q.eqv_refl (tau.sq *q c4)))
        (Q.eqv_refl (Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega))))
      have hc : (Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) +q
            Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) -q tau.sq *q c4) -q
          Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) ≈q
          (Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) -q
            Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega))) +q
          (Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) -q tau.sq *q c4) := by
        unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den,
          Int.add_mul, Int.neg_mul, Int.mul_assoc]; ac_rfl
      exact Q.eqv_trans hs (Q.eqv_trans hc (Q.eqv_trans (Q.add_congr (Q.sub_self _) (Q.eqv_refl _)) (Q.zero_add _)))
    exact Q.lt_of_eqv_right hgap (Q.eqv_symm hdiff)
  have hlow : Q.divPos c2 (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q Q.pow tau 6 *q Q.pow mPl 4 <q
      (c2 -q tau.sq *q c4) *q (Q.pow tau 6 *q Q.pow mPl 4) :=
    Q.lt_of_eqv_left (Q.mul_assoc _ _ _) (Q.mul_lt_mul_of_pos_right hc_sub hS_pos)
  have hmid : (c2 -q tau.sq *q c4) *q (Q.pow tau 6 *q Q.pow mPl 4) ≤q
      ((Lambda.sq *q strM2).abs -q fFin.abs) :=
    Q.le_of_eqv_left (Q.right_distrib_sub _ _ _) (Q.add_le_add h1 (Q.neg_le_neg h2))
  exact Q.lt_of_lt_of_le (Q.lt_of_lt_of_le hlow hmid) (Q.abs_tri_diff _ _)

/-- Boson-minus-fermion fourth-moment supertrace `Str M^4 = ∑ m_B^4 - ∑ m_F^4`. -/
def strM4 (bs fs : List Q) : Q := sumSq bs -q sumSq fs

private theorem uniform_fermion_strM4_identity (bs fs : List Q) (mF2 : Q)
    (hlen : bs.length = fs.length) (hstr2 : qsum bs ≈q qsum fs)
    (hf : ∀ f ∈ fs, f ≈q mF2) :
    Q.ofNat bs.length *q strM4 bs fs ≈q pairSqSum bs := by
  have hsum_f : qsum fs ≈q Q.ofNat bs.length *q mF2 := by rw [hlen]; exact qsum_const hf
  have hsum_b_sq : (qsum bs).sq ≈q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq) := by
    have h1 := Q.sq_congr (Q.eqv_trans hstr2 hsum_f)
    have h2 : (Q.ofNat bs.length *q mF2).sq ≈q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq) := by
      unfold Q.eqv; simp; ac_rfl
    exact Q.eqv_trans h1 h2
  have hsumSq_f : sumSq fs ≈q Q.ofNat bs.length *q mF2.sq := by rw [hlen]; exact sumSq_const hf
  have hlag := lagrange_sum_sq_identity bs
  have h1 : Q.ofNat bs.length *q strM4 bs fs ≈q Q.ofNat bs.length *q sumSq bs -q Q.ofNat bs.length *q sumSq fs :=
    Q.left_distrib_sub _ _ _
  have h2 : Q.ofNat bs.length *q sumSq bs -q Q.ofNat bs.length *q sumSq fs ≈q
      ((qsum bs).sq +q pairSqSum bs) -q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq) :=
    Q.sub_congr hlag (Q.mul_congr (Q.eqv_refl _) hsumSq_f)
  have h3 : ((qsum bs).sq +q pairSqSum bs) -q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq) ≈q
      pairSqSum bs := by
    have hc : ((qsum bs).sq +q pairSqSum bs) -q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq) ≈q
        ((qsum bs).sq -q Q.ofNat bs.length *q (Q.ofNat bs.length *q mF2.sq)) +q pairSqSum bs := by
      unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den,
        Int.add_mul, Int.neg_mul, Int.mul_assoc]; ac_rfl
    exact Q.eqv_trans hc (Q.eqv_trans (Q.add_congr (Q.sub_eqv_zero_iff.mpr hsum_b_sq) (Q.eqv_refl _)) (Q.zero_add _))
  exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

/-- Algebraic Supertrace No-Go Theorem:
If `Str 1 = 0`, `Str M^2 = 0`, and all fermions share a common mass-squared `mF^2`,
then `Str M^4 = (1/n) * pairSqSum bs ≥ 0`. -/
theorem uniform_fermion_strM4_nonneg (bs fs : List Q) (mF2 : Q)
    (hlen : bs.length = fs.length) (hstr2 : qsum bs ≈q qsum fs)
    (hf : ∀ f ∈ fs, f ≈q mF2) :
    Q.zero ≤q strM4 bs fs := by
  cases bs with
  | nil =>
    cases fs with
    | nil => unfold strM4 sumSq; exact Q.le_of_eqv (Q.eqv_symm (Q.sub_self Q.zero))
    | cons _ _ => simp at hlen
  | cons b0 bs' =>
    have hn_pos : Q.zero <q Q.ofNat (b0 :: bs').length := Q.ofNat_pos (by simp)
    have hdiff := uniform_fermion_strM4_identity (b0 :: bs') fs mF2 hlen hstr2 hf
    apply Q.le_of_mul_le_mul_pos_left hn_pos
    exact Q.le_of_eqv_left (Q.mul_zero _) (Q.le_of_eqv_right (pairSqSum_nonneg _) (Q.eqv_symm hdiff))

/-- Algebraic AdS No-Go Theorem with Massless Graviton:
If `0 ∈ bs` (unbroken massless graviton), `0 < mF^2` (broken bulk fermion mass),
and all fermions are degenerate at `mF^2` with `Str 1 = 0` and `Str M^2 = 0`,
then `Str M^4 > 0` strictly (forcing leading one-loop `λ < 0`, strictly AdS!). -/
theorem massless_graviton_uniform_fermion_ads_nogo (bs fs : List Q) (mF2 : Q)
    (hlen : bs.length = fs.length) (hstr2 : qsum bs ≈q qsum fs)
    (hgrav : Q.zero ∈ bs) (hmF : Q.zero <q mF2) (hf : ∀ f ∈ fs, f ≈q mF2) :
    Q.zero <q strM4 bs fs := by
  have hne_nil : bs ≠ [] := List.ne_nil_of_mem hgrav
  have hne_all0 : ∃ b ∈ bs, ¬(b ≈q Q.zero) := by
    by_cases hall : ∀ b ∈ bs, b ≈q Q.zero
    · exfalso
      have hlen_pos : 0 < fs.length := by rw [← hlen]; exact list_len_pos hne_nil
      have hpos : Q.zero <q Q.ofNat fs.length *q mF2 := Q.mul_pos (Q.ofNat_pos hlen_pos) hmF
      have hzero : Q.ofNat fs.length *q mF2 ≈q Q.zero :=
        Q.eqv_trans (Q.eqv_symm (qsum_const hf)) (Q.eqv_trans (Q.eqv_symm hstr2) (qsum_eqv_zero hall))
      exact Q.ne_eqv_of_gt hpos hzero
    · exact Classical.byContradiction (fun hno => hall (fun b hb =>
        Classical.byContradiction (fun hne => hno ⟨b, hb, hne⟩)))
  rcases hne_all0 with ⟨b1, hb1, hne1⟩
  have hpair_pos : Q.zero <q pairSqSum bs := pairSqSum_pos_of_ne hgrav hb1 (fun h => hne1 (Q.eqv_symm h))
  have hn_pos : Q.zero <q Q.ofNat bs.length := Q.ofNat_pos (list_len_pos hne_nil)
  have hdiff := uniform_fermion_strM4_identity bs fs mF2 hlen hstr2 hf
  apply Q.lt_of_mul_lt_mul_pos_left hn_pos
  exact Q.lt_of_eqv_left (Q.mul_zero _) (Q.lt_of_eqv_right hpair_pos (Q.eqv_symm hdiff))

/-- Any de Sitter spectrum (`Str M^4 < 0`) with `Str 1 = 0` and `Str M^2 = 0` strictly requires
greater fermion mass-squared variance than boson variance (`pairSqSum bs < pairSqSum fs`),
and hence non-degenerate fermions (`∃ f1 f2 ∈ fs, f1 ≠ f2`). -/
theorem positive_lambda_requires_fermion_variance_gt_boson (bs fs : List Q)
    (hlen : bs.length = fs.length) (hstr2 : qsum bs ≈q qsum fs) (hneg : strM4 bs fs <q Q.zero) :
    pairSqSum bs <q pairSqSum fs ∧ ∃ f1 ∈ fs, ∃ f2 ∈ fs, ¬(f1 ≈q f2) := by
  have hne_nil : bs ≠ [] := by
    intro hb
    have hf : fs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hb]; rfl)
    subst hb; subst hf
    unfold strM4 sumSq Q.lt at hneg; simp at hneg
  have hn_pos : Q.zero <q Q.ofNat bs.length := Q.ofNat_pos (list_len_pos hne_nil)
  have hlag_b := lagrange_sum_sq_identity bs
  have hlag_f := lagrange_sum_sq_identity fs
  have hsum_sq : (qsum bs).sq ≈q (qsum fs).sq := Q.sq_congr hstr2
  have hmul_neg : Q.ofNat bs.length *q sumSq bs <q Q.ofNat bs.length *q sumSq fs := by
    rw [Q.lt_iff_sub_pos] at hneg ⊢
    have h0 := Q.lt_of_eqv_right hneg (Q.zero_sub _)
    have hsub : Q.neg (strM4 bs fs) ≈q sumSq fs -q sumSq bs := by
      unfold strM4; exact Q.neg_sub (sumSq bs) (sumSq fs)
    exact Q.lt_of_eqv_right (Q.mul_pos hn_pos (Q.lt_of_eqv_right h0 hsub)) (Q.left_distrib_sub _ _ _)
  have hpair_lt : pairSqSum bs <q pairSqSum fs := by
    have h1 : (qsum bs).sq +q pairSqSum bs <q (qsum fs).sq +q pairSqSum fs := by
      refine Q.lt_of_eqv_left (Q.eqv_symm hlag_b) (Q.lt_of_eqv_right hmul_neg ?_)
      have hlen' : Q.ofNat bs.length = Q.ofNat fs.length := by rw [hlen]
      rw [hlen']; exact hlag_f
    rw [Q.lt_iff_sub_pos] at h1 ⊢
    have heq : ((qsum fs).sq +q pairSqSum fs) -q ((qsum bs).sq +q pairSqSum bs) ≈q
        pairSqSum fs -q pairSqSum bs := by
      have hdiff0 : (qsum fs).sq -q (qsum bs).sq ≈q Q.zero := Q.sub_eqv_zero_iff.mpr (Q.eqv_symm hsum_sq)
      have hc : ((qsum fs).sq +q pairSqSum fs) -q ((qsum bs).sq +q pairSqSum bs) ≈q
          ((qsum fs).sq -q (qsum bs).sq) +q (pairSqSum fs -q pairSqSum bs) := by
        unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den,
          Int.add_mul, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl
      exact Q.eqv_trans hc (Q.eqv_trans (Q.add_congr hdiff0 (Q.eqv_refl _)) (Q.zero_add _))
    exact Q.lt_of_eqv_right h1 heq
  have hnondeg : ∃ f1 ∈ fs, ∃ f2 ∈ fs, ¬(f1 ≈q f2) := by
    exact Classical.byContradiction (fun hall => by
      cases fs with
      | nil => exact hne_nil (List.eq_nil_of_length_eq_zero (by rw [hlen]; rfl))
      | cons f0 fs' =>
        have hconst : ∀ f ∈ (f0 :: fs'), f ≈q f0 := fun f hf =>
          Classical.byContradiction (fun hne => hall ⟨f, hf, f0, List.Mem.head _, hne⟩)
        have hge0 := uniform_fermion_strM4_nonneg bs (f0 :: fs') f0 hlen hstr2 hconst
        exact Q.lt_irrefl Q.zero (Q.lt_of_le_of_lt hge0 hneg))
  exact ⟨hpair_lt, hnondeg⟩

/-- Exact Coleman-Weinberg / Logarithmic Strict-Convexity AdS No-Go Theorem:
For ANY strictly convex potential `φ` on `[lo, hi]` (in particular `φ(u) = u²(ln(4Λ²/u) - 1/2)`),
if `Str 1 = 0`, `Str M^2 = 0`, `0 ∈ bs`, and all fermions are degenerate at `mF^2 > 0`,
then `∑ φ(m_F^2) < ∑ φ(m_B^2)`, forcing the exact 1-loop vacuum energy to be strictly AdS (`λ < 0`). -/
theorem strict_convex_cw_uniform_fermion_ads_nogo {φ : Q → Q} {lo hi : Q}
    (hφ : StrictConvexOn φ lo hi) (bs fs : List Q) (mF2 : Q)
    (hlen : bs.length = fs.length) (hstr2 : qsum bs ≈q qsum fs)
    (hgrav : Q.zero ∈ bs) (hmF : Q.zero <q mF2) (hf : ∀ f ∈ fs, f ≈q mF2)
    (hb_bounds : ∀ b ∈ bs, lo ≤q b ∧ b ≤q hi) :
    qsum (fs.map φ) <q qsum (bs.map φ) := by
  have hne : bs ≠ [] := List.ne_nil_of_mem hgrav
  have hne_all0 : ∃ b ∈ bs, ¬(b ≈q Q.zero) := by
    by_cases hall : ∀ b ∈ bs, b ≈q Q.zero
    · exfalso
      have hlen_pos : 0 < fs.length := by rw [← hlen]; exact list_len_pos hne
      have hpos : Q.zero <q Q.ofNat fs.length *q mF2 := Q.mul_pos (Q.ofNat_pos hlen_pos) hmF
      have hzero : Q.ofNat fs.length *q mF2 ≈q Q.zero :=
        Q.eqv_trans (Q.eqv_symm (qsum_const hf)) (Q.eqv_trans (Q.eqv_symm hstr2) (qsum_eqv_zero hall))
      exact Q.ne_eqv_of_gt hpos hzero
    · exact Classical.byContradiction (fun hno => hall (fun b hb =>
        Classical.byContradiction (fun hne => hno ⟨b, hb, hne⟩)))
  rcases hne_all0 with ⟨b1, hb1, hne1⟩
  have hjensen := strict_jensen_finite hφ bs hne hb_bounds ⟨Q.zero, hgrav, b1, hb1, fun h => hne1 (Q.eqv_symm h)⟩
  have hnpos := Q.ofNat_pos (list_len_pos hne)
  have havg : Q.divPos (qsum bs) (Q.ofNat bs.length) hnpos ≈q mF2 := by
    rw [Q.divPos_eqv_iff hnpos]
    have h1 := Q.eqv_trans hstr2 (qsum_const hf)
    rw [← hlen] at h1
    exact Q.eqv_trans h1 (Q.mul_comm _ _)
  have hfs_sum : qsum (fs.map φ) ≈q Q.ofNat bs.length *q φ (Q.divPos (qsum bs) (Q.ofNat bs.length) hnpos) := by
    have hmem_phi : ∀ y ∈ fs.map φ, y ≈q φ mF2 := by
      intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨f, hfmem, rfl⟩; exact hφ.1 f mF2 (hf f hfmem)
    have h1 := qsum_const hmem_phi
    rw [List.length_map, ← hlen] at h1
    exact Q.eqv_trans h1 (Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (hφ.1 _ _ havg)))
  exact Q.lt_of_eqv_left hfs_sum hjensen

/-- Constructive Satisfiability Witness: non-degenerate fermion splittings CAN satisfy
`Str 1 = 0`, `Str M^2 = 0`, `0 ∈ bs` (massless graviton), `fs > 0`, AND `Str M^4 < 0` (`dS`). -/
theorem explicit_split_fermion_dS_witness :
    let q14 := Q.divPos Q.one (Q.ofNat 4) (Q.ofNat_pos (by omega))
    let q134 := Q.divPos (Q.ofNat 13) (Q.ofNat 4) (Q.ofNat_pos (by omega))
    let bs : List Q := [Q.zero, Q.zero, Q.ofNat 2, Q.ofNat 2]
    let fs : List Q := [q14, q14, q14, q134]
    bs.length = fs.length ∧
    qsum bs ≈q qsum fs ∧
    Q.zero ∈ bs ∧
    (∀ f ∈ fs, Q.zero <q f) ∧
    strM4 bs fs ≈q Q.divPos (Q.ofInt (-11)) (Q.ofNat 4) (Q.ofNat_pos (by omega)) ∧
    strM4 bs fs <q Q.zero := by
  refine ⟨rfl, ?_, List.Mem.head _, ?_, ?_, ?_⟩
  · unfold qsum Q.eqv; decide
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> (unfold Q.lt; simp)
  · unfold strM4 sumSq Q.eqv; decide
  · unfold strM4 sumSq Q.lt; decide

/-! ## Section 4: Kaluza-Klein Tower Supertrace Amplification & Casimir Uniqueness -/

/-- Fourth-moment supertrace of a single KK level `k` with baseline mass-squared `M2`
and mass-squared splittings `(dbs, dfs)`. -/
def levelStrM4 (M2 : Q) (dbs dfs : List Q) : Q :=
  sumSq (dbs.map (fun d => M2 +q d)) -q sumSq (dfs.map (fun d => M2 +q d))

theorem sumSq_shift_expand (M2 : Q) (ds : List Q) :
    sumSq (ds.map (fun d => M2 +q d)) ≈q
      Q.ofNat ds.length *q M2.sq +q Q.ofNat 2 *q M2 *q qsum ds +q sumSq ds := by
  induction ds with
  | nil =>
    simp only [List.map_nil, sumSq, List.length_nil, qsum]
    exact Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.add_congr (Q.zero_mul _) (Q.mul_zero _)) (Q.eqv_refl _))
      (Q.eqv_trans (Q.add_congr (Q.add_zero _) (Q.eqv_refl _)) (Q.add_zero _)))
  | cons d ds ih =>
    simp only [List.map_cons, sumSq, List.length_cons, qsum]
    have hsq := sq_add_expand M2 d
    have hlen : Q.ofNat (ds.length + 1) *q M2.sq ≈q Q.ofNat ds.length *q M2.sq +q M2.sq := by
      have ha : Q.ofNat (ds.length + 1) ≈q Q.ofNat ds.length +q Q.one := by unfold Q.eqv; simp
      exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl _))
        (Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.eqv_refl _) (Q.one_mul _)))
    have hdist := Q.left_distrib (Q.ofNat 2 *q M2) d (qsum ds)
    calc (M2 +q d).sq +q sumSq (ds.map (fun x => M2 +q x))
        ≈q (M2.sq +q Q.ofNat 2 *q M2 *q d +q d.sq) +q
           (Q.ofNat ds.length *q M2.sq +q Q.ofNat 2 *q M2 *q qsum ds +q sumSq ds) := Q.add_congr hsq ih
      _ ≈q (Q.ofNat ds.length *q M2.sq +q M2.sq) +q
           (Q.ofNat 2 *q M2 *q d +q Q.ofNat 2 *q M2 *q qsum ds) +q (d.sq +q sumSq ds) := by
           unfold Q.eqv; simp only [Q.add_num, Q.add_den, Int.add_mul, Int.mul_assoc]; ac_rfl
      _ ≈q Q.ofNat (ds.length + 1) *q M2.sq +q Q.ofNat 2 *q M2 *q (d +q qsum ds) +q (d.sq +q sumSq ds) :=
           Q.add_congr (Q.add_congr (Q.eqv_symm hlen) (Q.eqv_symm hdist)) (Q.eqv_refl _)

theorem kk_level_strM4_decomp (M2 : Q) (dbs dfs : List Q) (hlen : dbs.length = dfs.length) :
    levelStrM4 M2 dbs dfs ≈q
      Q.ofNat 2 *q M2 *q (qsum dbs -q qsum dfs) +q (sumSq dbs -q sumSq dfs) := by
  unfold levelStrM4
  have hb := sumSq_shift_expand M2 dbs
  have hf := sumSq_shift_expand M2 dfs
  rw [← hlen] at hf
  have h1 := Q.sub_congr hb hf
  have hcancel : ∀ a b1 b2 c1 c2 : Q,
      (a +q b1 +q c1) -q (a +q b2 +q c2) ≈q (b1 -q b2) +q (c1 -q c2) := by
    intro a b1 b2 c1 c2
    have h_eq : (a +q b1 +q c1) -q (a +q b2 +q c2) ≈q (a -q a) +q ((b1 -q b2) +q (c1 -q c2)) := by
      unfold Q.eqv; simp only [Q.sub_num, Q.sub_den, Q.add_num, Q.add_den,
        Int.add_mul, Int.neg_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc]; ac_rfl
    exact Q.eqv_trans h_eq (Q.eqv_trans (Q.add_congr (Q.sub_self a) (Q.eqv_refl _)) (Q.zero_add _))
  exact Q.eqv_trans h1
    (Q.eqv_trans (hcancel _ _ _ _ _) (Q.add_congr (Q.eqv_symm (Q.left_distrib_sub _ _ _)) (Q.eqv_refl _)))

/-- If `N_KK = τ^(-2)` modes up to `Λ` each contribute `S4 = c4 * τ^8 * m_Pl^4` (uniform bulk splitting),
their sum amplifies to `c4 * τ^6 * m_Pl^4` (a `τ^(-2)` overshoot above `τ^8 * m_Pl^4`). -/
theorem kk_uniform_splitting_catastrophe (tau mPl c4 : Q) (htau : Q.zero <q tau) :
    let htau2 : Q.zero <q tau.sq := Q.mul_pos htau htau
    let nKK := Q.divPos Q.one tau.sq htau2
    let s4 := c4 *q Q.pow tau 8 *q Q.pow mPl 4
    nKK *q s4 ≈q c4 *q Q.pow tau 6 *q Q.pow mPl 4 := by
  intro htau2 nKK s4
  calc nKK *q s4
      ≈q nKK *q (tau.sq *q (c4 *q Q.pow tau 6 *q Q.pow mPl 4)) := by
         apply Q.mul_congr (Q.eqv_refl _)
         simp [s4, Q.pow, Q.eqv]; ac_rfl
    _ ≈q (nKK *q tau.sq) *q (c4 *q Q.pow tau 6 *q Q.pow mPl 4) := Q.eqv_symm (Q.mul_assoc _ _ _)
    _ ≈q Q.one *q (c4 *q Q.pow tau 6 *q Q.pow mPl 4) :=
         Q.mul_congr (Q.divPos_mul_cancel Q.one tau.sq htau2) (Q.eqv_refl _)
    _ ≈q c4 *q Q.pow tau 6 *q Q.pow mPl 4 := Q.one_mul _

private theorem qsum_map_le_const {ms : List Q} {C : Q} {f : Q → Q}
    (hf : ∀ m ∈ ms, C ≤q f m) :
    Q.ofNat ms.length *q C ≤q qsum (ms.map f) := by
  induction ms with
  | nil =>
    simp only [List.length_nil, List.map_nil, qsum]
    exact Q.le_of_eqv (Q.zero_mul C)
  | cons m ms ih =>
    simp only [List.length_cons, List.map_cons, qsum]
    have hlen : Q.ofNat (ms.length + 1) *q C ≈q C +q Q.ofNat ms.length *q C := by
      have ha : Q.ofNat (ms.length + 1) ≈q Q.one +q Q.ofNat ms.length := by unfold Q.eqv; simp; omega
      exact Q.eqv_trans (Q.mul_congr ha (Q.eqv_refl C))
        (Q.eqv_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.one_mul C) (Q.eqv_refl _)))
    exact Q.le_of_eqv_left hlen
      (Q.add_le_add (hf m (List.Mem.head _)) (ih (fun x hx => hf x (List.Mem.tail _ hx))))

/-- If `N_KK = τ^(-2)` modes near cutoff `M_k^2 ≥ cM * Λ^2` have nonzero per-level `Str_k(δM^2) ≥ S2 = m_bulk^2`,
the induced KK sum is `≥ 2 * cM * τ^4 * m_Pl^4` (`τ^(-4)` overshoot). -/
theorem kk_nonzero_strM2_catastrophe (tau mPl cM : Q) (ms2 : List Q)
    (htau : Q.zero <q tau)
    (hlen : Q.ofNat ms2.length ≈q Q.divPos Q.one tau.sq (Q.mul_pos htau htau))
    (hmk : ∀ M2 ∈ ms2, cM *q (tau *q mPl).sq ≤q M2) :
    Q.ofNat 2 *q cM *q Q.pow tau 4 *q Q.pow mPl 4 ≤q
      qsum (ms2.map (fun M2 => Q.ofNat 2 *q M2 *q (tau *q tau *q mPl).sq)) := by
  have hm_nn : Q.zero ≤q (tau *q tau *q mPl).sq := Q.sq_nonneg _
  have h2_nn : Q.zero ≤q Q.ofNat 2 := Q.le_of_lt (Q.ofNat_pos (by omega))
  have hbound : ∀ M2 ∈ ms2,
      Q.ofNat 2 *q cM *q (tau *q mPl).sq *q (tau *q tau *q mPl).sq ≤q
        Q.ofNat 2 *q M2 *q (tau *q tau *q mPl).sq := by
    intro M2 hM2
    have h1 := Q.mul_le_mul_of_nonneg_left (hmk M2 hM2) h2_nn
    have h2 := Q.mul_le_mul_of_nonneg_right h1 hm_nn
    exact Q.le_of_eqv_left (by unfold Q.eqv; simp; ac_rfl) h2
  have hsum_le := qsum_map_le_const hbound
  have hcancel : Q.ofNat ms2.length *q (Q.ofNat 2 *q cM *q (tau *q mPl).sq *q (tau *q tau *q mPl).sq) ≈q
      Q.ofNat 2 *q cM *q Q.pow tau 4 *q Q.pow mPl 4 := by
    have htau2 : Q.zero <q tau.sq := Q.mul_pos htau htau
    have hm1 := Q.mul_congr hlen (Q.eqv_refl (Q.ofNat 2 *q cM *q (tau *q mPl).sq *q (tau *q tau *q mPl).sq))
    have hre : Q.divPos Q.one tau.sq htau2 *q (Q.ofNat 2 *q cM *q (tau *q mPl).sq *q (tau *q tau *q mPl).sq) ≈q
        (Q.divPos Q.one tau.sq htau2 *q tau.sq) *q (Q.ofNat 2 *q cM *q Q.pow tau 4 *q Q.pow mPl 4) := by
      simp [Q.pow, Q.eqv]; ac_rfl
    have hcan := Q.mul_congr (Q.divPos_mul_cancel Q.one tau.sq htau2)
      (Q.eqv_refl (Q.ofNat 2 *q cM *q Q.pow tau 4 *q Q.pow mPl 4))
    exact Q.eqv_trans hm1 (Q.eqv_trans hre (Q.eqv_trans hcan (Q.one_mul _)))
  exact Q.le_of_eqv_left (Q.eqv_symm hcancel) hsum_le

/-- If `N_KK = τ^(-2)` non-negative per-level contributions sum to `≤ B`, their average is `≤ τ^2 * B`. -/
theorem kk_average_suppression_necessary (tau B : Q) (xs : List Q)
    (htau : Q.zero <q tau) (hne : xs ≠ [])
    (hlen : Q.ofNat xs.length ≈q Q.divPos Q.one tau.sq (Q.mul_pos htau htau))
    (hsum : qsum xs ≤q B) :
    let hn := Q.ofNat_pos (list_len_pos hne)
    Q.divPos (qsum xs) (Q.ofNat xs.length) hn ≤q tau.sq *q B := by
  intro hn
  have htau2 : Q.zero <q tau.sq := Q.mul_pos htau htau
  rw [Q.divPos_le_iff hn]
  have hr : (tau.sq *q B) *q Q.ofNat xs.length ≈q B := by
    have h1 := Q.mul_congr (Q.eqv_refl (tau.sq *q B)) hlen
    have h2 : (tau.sq *q B) *q Q.divPos Q.one tau.sq htau2 ≈q
        B *q (tau.sq *q Q.divPos Q.one tau.sq htau2) := by
      unfold Q.eqv; simp; ac_rfl
    have h3 : B *q (tau.sq *q Q.divPos Q.one tau.sq htau2) ≈q B *q Q.one :=
      Q.mul_congr (Q.eqv_refl B) (Q.mul_divPos_cancel Q.one tau.sq htau2)
    exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 (Q.mul_one B)))
  exact Q.le_of_eqv_right hsum (Q.eqv_symm hr)

/-- Casimir vacuum energy exponent `e_Cas(n) = 4 + 8/n` when `m_Pl^2 = M_s^(2+n) R^n` and `1/R ~ M_s^2 / m_Pl`. -/
def casimirExponent (n : Nat) (hn : 1 ≤ n) : Q :=
  Q.ofNat 4 +q Q.divPos (Q.ofNat 8) (Q.ofNat n) (Q.ofNat_pos (by omega))

theorem casimirExponent_eq_8_iff (n : Nat) (hn : 1 ≤ n) :
    casimirExponent n hn ≈q Q.ofNat 8 ↔ n = 2 := by
  unfold casimirExponent Q.eqv; simp; omega

theorem casimirExponent_n1 : casimirExponent 1 (by omega) ≈q Q.ofNat 12 := by
  unfold casimirExponent Q.eqv; simp

theorem casimirExponent_ge3_le (n : Nat) (hn : 3 ≤ n) :
    casimirExponent n (by omega) ≤q Q.divPos (Q.ofNat 20) (Q.ofNat 3) (Q.ofNat_pos (by omega)) ∧
    casimirExponent n (by omega) <q Q.ofNat 8 := by
  unfold casimirExponent Q.le Q.lt; simp; constructor <;> omega

/-- Unified Dimensional Uniqueness Theorem: `n = 2` is the UNIQUE extra-dimensionality where
BOTH the classical localized 3-brane Ricci trace vanishes (`c_brane(n) = 0`) AND the Kaluza-Klein
Casimir exponent matches the 4-step `τ^8 m_Pl^4` cosmological-constant scale (`e_Cas(n) = 8`). -/
theorem dimension_two_unique_classical_and_casimir (n : Nat) (hn : 1 ≤ n) :
    (braneCoeff n ≈q Q.zero ↔ n = 2) ∧
    (casimirExponent n hn ≈q Q.ofNat 8 ↔ n = 2) ∧
    (braneCoeff n ≈q Q.zero ↔ casimirExponent n hn ≈q Q.ofNat 8) := by
  have h1 := braneCoeff_eq_zero_iff n
  have h2 := casimirExponent_eq_8_iff n hn
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-! ## Section 5: Discrete 1D Neumann Schrödinger Toy-Model Sign & Rayleigh-Quotient Theorems -/

def dirichletEnergy : List Q → Q
  | [] => Q.zero
  | [_] => Q.zero
  | x :: y :: rest => (y -q x).sq +q dirichletEnergy (y :: rest)

def potentialEnergy : List Q → List Q → Q
  | [], _ => Q.zero
  | _, [] => Q.zero
  | v :: vs, x :: xs => v *q x.sq +q potentialEnergy vs xs

theorem dirichletEnergy_nonneg (φ : List Q) : Q.zero ≤q dirichletEnergy φ := by
  match φ with
  | [] => exact Q.le_refl _
  | [_] => exact Q.le_refl _
  | x :: y :: rest =>
    simp only [dirichletEnergy]
    exact Q.le_of_eqv_left (Q.eqv_symm (Q.zero_add _))
      (Q.add_le_add (Q.sq_nonneg _) (dirichletEnergy_nonneg (y :: rest)))

theorem dirichletEnergy_const_zero (c : Q) (M : Nat) :
    dirichletEnergy (List.replicate M c) ≈q Q.zero := by
  induction M with
  | zero => exact Q.eqv_refl _
  | succ k ih =>
    cases k with
    | zero => exact Q.eqv_refl _
    | succ k' =>
      simp only [List.replicate_succ, dirichletEnergy] at ih ⊢
      have h0 : (c -q c).sq ≈q Q.zero :=
        Q.eqv_trans (Q.sq_congr (Q.sub_self c)) (Q.mul_zero _)
      exact Q.eqv_trans (Q.add_congr h0 ih) (Q.zero_add _)

theorem potentialEnergy_nonneg (V φ : List Q) (hV : ∀ v ∈ V, Q.zero ≤q v) :
    Q.zero ≤q potentialEnergy V φ := by
  induction V generalizing φ with
  | nil => exact Q.le_refl _
  | cons v vs ih =>
    cases φ with
    | nil => exact Q.le_refl _
    | cons x xs =>
      simp only [potentialEnergy]
      have hvx := Q.mul_nonneg (hV v (List.Mem.head _)) (Q.sq_nonneg x)
      exact Q.le_of_eqv_left (Q.eqv_symm (Q.zero_add _))
        (Q.add_le_add hvx (ih xs (fun w hw => hV w (List.Mem.tail _ hw))))

theorem potentialEnergy_const_trial (V : List Q) (M : Nat) (hlen : V.length = M) :
    potentialEnergy V (List.replicate M Q.one) ≈q qsum V := by
  induction V generalizing M with
  | nil => exact Q.eqv_refl _
  | cons v vs ih =>
    cases M with
    | zero => simp at hlen
    | succ k =>
      simp only [List.length_cons] at hlen
      simp only [List.replicate_succ, potentialEnergy, qsum]
      have hv1 : v *q Q.one.sq ≈q v := Q.eqv_trans (Q.mul_congr (Q.eqv_refl v) (Q.mul_one Q.one)) (Q.mul_one v)
      exact Q.add_congr hv1 (ih k (by omega))

/-- Printed `+V(x)` sign in Schmidhuber Sec. 3 (`φ'' + V(x) φ + m² φ = 0`):
On the constant Neumann trial mode `φ = 1`, the Rayleigh quotient equals `-V0 * (k / M) < 0`,
proving that the printed `+V` sign yields a tachyonic ground state `m₀² < 0` rather than `+V0 ε / L`. -/
theorem schmidhuber_printed_sign_tachyonic (V : List Q) (V0 : Q) (k M : Nat)
    (hV0 : Q.zero <q V0) (hk : 1 ≤ k) (hM : 1 ≤ M) (hlen : V.length = M)
    (hsumV : qsum V ≈q Q.ofNat k *q V0) :
    let phi := List.replicate M Q.one
    let hnorm : Q.zero <q sumSq phi := by
      have hc : sumSq (List.replicate M Q.one) ≈q Q.ofNat (List.replicate M Q.one).length *q Q.one.sq :=
        sumSq_const (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact Q.eqv_refl Q.one)
      rw [List.length_replicate] at hc
      have hpos : Q.zero <q Q.ofNat M *q Q.one.sq := Q.mul_pos (Q.ofNat_pos (by omega)) (by unfold Q.lt; simp)
      exact Q.lt_of_eqv_right hpos (Q.eqv_symm hc)
    let rq_printed := Q.divPos (dirichletEnergy phi -q potentialEnergy V phi) (sumSq phi) hnorm
    rq_printed ≈q Q.neg (Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega))) ∧
    rq_printed <q Q.zero := by
  intro phi hnorm rq_printed
  have hkin : dirichletEnergy phi ≈q Q.zero := dirichletEnergy_const_zero Q.one M
  have hpot : potentialEnergy V phi ≈q Q.ofNat k *q V0 :=
    Q.eqv_trans (potentialEnergy_const_trial V M hlen) hsumV
  have hnum : dirichletEnergy phi -q potentialEnergy V phi ≈q Q.neg (Q.ofNat k *q V0) :=
    Q.eqv_trans (Q.sub_congr hkin hpot) (Q.zero_sub _)
  have hden : sumSq phi ≈q Q.ofNat M := by
    have hc : sumSq (List.replicate M Q.one) ≈q Q.ofNat (List.replicate M Q.one).length *q Q.one.sq :=
      sumSq_const (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact Q.eqv_refl Q.one)
    rw [List.length_replicate] at hc
    exact Q.eqv_trans hc (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.mul_one Q.one)) (Q.mul_one _))
  have hneg_div : Q.divPos (Q.neg (Q.ofNat k *q V0)) (Q.ofNat M) (Q.ofNat_pos (by omega)) ≈q
      Q.neg (Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega))) := by
    unfold Q.eqv; simp
  have hrq : rq_printed ≈q Q.neg (Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega))) :=
    Q.eqv_trans (Q.divPos_congr hnum hden hnorm (Q.ofNat_pos (by omega))) hneg_div
  have hpos_rhs : Q.zero <q Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega)) :=
    Q.divPos_pos (Q.mul_pos (Q.ofNat_pos (by omega)) hV0) (Q.ofNat_pos (by omega))
  have hlt0 : rq_printed <q Q.zero := by
    have hneg_lt : Q.neg (Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega))) <q Q.zero := by
      unfold Q.lt at hpos_rhs ⊢; simp at hpos_rhs ⊢; omega
    exact Q.lt_of_eqv_left hrq hneg_lt
  exact ⟨hrq, hlt0⟩

/-- Repulsive barrier sign (`-V(x)` in `φ'' - V(x) φ + m² φ = 0`):
Every mode has non-negative energy `dirichletEnergy φ + potentialEnergy V φ ≥ 0`,
and the constant trial function yields exact upper bound `m₀² ≤ V0 * (k / M) = V0 * ε / L`. -/
theorem repulsive_barrier_positive_definite_and_upper_bound (V φ : List Q) (V0 : Q) (k M : Nat)
    (hV_nn : ∀ v ∈ V, Q.zero ≤q v) (hV0 : Q.zero <q V0) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hlen : V.length = M) (hsumV : qsum V ≈q Q.ofNat k *q V0) :
    Q.zero ≤q (dirichletEnergy φ +q potentialEnergy V φ) ∧
    (let trial := List.replicate M Q.one
     let hnorm : Q.zero <q sumSq trial := by
       have hc : sumSq (List.replicate M Q.one) ≈q Q.ofNat (List.replicate M Q.one).length *q Q.one.sq :=
         sumSq_const (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact Q.eqv_refl Q.one)
       rw [List.length_replicate] at hc
       have hpos : Q.zero <q Q.ofNat M *q Q.one.sq :=
         Q.mul_pos (Q.ofNat_pos (by omega)) (by unfold Q.lt; simp)
       exact Q.lt_of_eqv_right hpos (Q.eqv_symm hc)
     Q.divPos (dirichletEnergy trial +q potentialEnergy V trial) (sumSq trial) hnorm ≈q
       Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega)) ∧
     Q.zero <q Q.divPos (Q.ofNat k *q V0) (Q.ofNat M) (Q.ofNat_pos (by omega))) := by
  refine ⟨Q.le_of_eqv_left (Q.eqv_symm (Q.zero_add _))
    (Q.add_le_add (dirichletEnergy_nonneg φ) (potentialEnergy_nonneg V φ hV_nn)), ?_⟩
  intro trial hnorm
  have hkin := dirichletEnergy_const_zero Q.one M
  have hpot := Q.eqv_trans (potentialEnergy_const_trial V M hlen) hsumV
  have hnum : dirichletEnergy trial +q potentialEnergy V trial ≈q Q.ofNat k *q V0 :=
    Q.eqv_trans (Q.add_congr hkin hpot) (Q.zero_add _)
  have hden : sumSq trial ≈q Q.ofNat M := by
    have hc : sumSq (List.replicate M Q.one) ≈q Q.ofNat (List.replicate M Q.one).length *q Q.one.sq :=
      sumSq_const (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact Q.eqv_refl Q.one)
    rw [List.length_replicate] at hc
    exact Q.eqv_trans hc (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.mul_one Q.one)) (Q.mul_one _))
  exact ⟨Q.divPos_congr hnum hden hnorm (Q.ofNat_pos (by omega)),
    Q.divPos_pos (Q.mul_pos (Q.ofNat_pos (by omega)) hV0) (Q.ofNat_pos (by omega))⟩

/-! ## Section 6: Short-Distance Gravity / Running-G_N Exclusion Bounds (Eöt-Wash 2020) -/

/-- Exact CODATA 2018/2022 value `ħc = 197.3269804 meV·μm`. -/
def hbarC_meV_um : Q := ⟨1973269804, 10000000, by omega⟩

/-- Compton / Yukawa range `λ(m) = ħc / m` in micrometers for mass `m` in `meV`. -/
def comptonUm (m : Q) (hm : Q.zero <q m) : Q :=
  Q.divPos hbarC_meV_um m hm

/-- Schmidhuber's `0.5–5 meV` benchmark (`m ≤ 5 meV`) yields Compton range `λ > 38.6 μm`,
falling inside the Lee et al. (Eöt-Wash 2020, PRL 124, 101101) `|α| ≥ 1` excluded region. -/
theorem schmidhuber_5meV_excluded_by_eotwash2020 (m : Q) (hm : Q.zero <q m)
    (hm_le : m ≤q Q.ofNat 5) :
    Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)) <q comptonUm m hm := by
  unfold comptonUm
  rw [Q.lt_divPos_iff hm]
  have h1 : Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)) *q m ≤q
      Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)) *q Q.ofNat 5 :=
    Q.mul_le_mul_of_nonneg_left hm_le (Q.le_of_lt (Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))))
  have h2 : Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)) *q Q.ofNat 5 <q hbarC_meV_um := by
    unfold hbarC_meV_um Q.lt; simp
  exact Q.lt_of_le_of_lt h1 h2

/-- Eöt-Wash 2020 (`λ ≤ 38.6 μm` for `|α| ≥ 1`) requires `m > 5.11 meV`. -/
theorem eotwash2020_forces_mass_gt_5_11_meV (m : Q) (hm : Q.zero <q m)
    (hEW : comptonUm m hm ≤q Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega))) :
    Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q m := by
  unfold comptonUm at hEW
  rw [Q.divPos_le_iff hm] at hEW
  have h1 : Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q
      Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)) <q hbarC_meV_um := by
    unfold hbarC_meV_um Q.lt; simp
  have h2 := Q.lt_of_lt_of_le h1 hEW
  exact Q.lt_of_mul_lt_mul_pos_left (Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega)))
    (Q.lt_of_eqv_left (Q.mul_comm _ _) h2)

/-- Combined experimental window (`10 μm ≤ λ ≤ 38.6 μm`) restricts a gravitational-strength
bulk dilaton/moduli/gravitino mediator to `5.11 meV < m < 19.74 meV`. -/
theorem surviving_10um_window_bounds (m : Q) (hm : Q.zero <q m)
    (h10 : Q.ofNat 10 ≤q comptonUm m hm)
    (hEW : comptonUm m hm ≤q Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega))) :
    Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q m ∧
    m <q Q.divPos (Q.ofNat 1974) (Q.ofNat 100) (Q.ofNat_pos (by omega)) := by
  refine ⟨eotwash2020_forces_mass_gt_5_11_meV m hm hEW, ?_⟩
  unfold comptonUm at h10
  rw [Q.le_divPos_iff hm] at h10
  have hlt : hbarC_meV_um <q Q.ofNat 10 *q Q.divPos (Q.ofNat 1974) (Q.ofNat 100) (Q.ofNat_pos (by omega)) := by
    unfold hbarC_meV_um Q.lt; simp
  exact Q.lt_of_mul_lt_mul_pos_left (Q.ofNat_pos (by omega)) (Q.lt_of_le_of_lt h10 hlt)

/-! ## Section 7: Weinberg (1989) Scaling & 6D SLED Dilaton Runaway No-Go -/

/-- Effective 4D cosmological vacuum energy `u_eff = u_bulk + u_brane`. -/
def sledEffectiveEnergy (uBulk uBrane : Q) : Q :=
  uBulk +q uBrane

/-- Dilaton derivative `∂_φ u_eff = γ u_bulk + β u_brane` for bulk and brane scaling weights `γ, β`. -/
def sledDilatonDeriv (gamma beta uBulk uBrane : Q) : Q :=
  gamma *q uBulk +q beta *q uBrane

/-- **Weinberg (1989) Single-Term Scaling No-Go:**
When `u_brane = 0` and bulk energy carries non-zero dilaton scaling weight `γ ≠ 0`,
dilaton stationarity forces `u_bulk = 0` (leaving no dynamical self-tuning mechanism). -/
theorem weinberg_single_term_no_go (gamma beta uBulk uBrane : Q)
    (hgamma : ¬(gamma ≈q Q.zero)) (hbrane0 : uBrane ≈q Q.zero) :
    sledDilatonDeriv gamma beta uBulk uBrane ≈q Q.zero ↔ uBulk ≈q Q.zero := by
  unfold sledDilatonDeriv
  have hterm : beta *q uBrane ≈q Q.zero :=
    Q.eqv_trans (Q.mul_congr (Q.eqv_refl beta) hbrane0) (Q.mul_zero beta)
  have hsum : gamma *q uBulk +q beta *q uBrane ≈q gamma *q uBulk :=
    Q.eqv_trans (Q.add_congr (Q.eqv_refl _) hterm) (Q.add_zero _)
  constructor
  · intro h
    have hg : gamma *q uBulk ≈q Q.zero := Q.eqv_trans (Q.eqv_symm hsum) h
    have hg' : gamma *q uBulk ≈q gamma *q Q.zero :=
      Q.eqv_trans hg (Q.eqv_symm (Q.mul_zero gamma))
    exact Q.eqv_of_mul_eqv_mul_ne_zero hgamma hg'
  · intro hu
    have hgu : gamma *q uBulk ≈q Q.zero :=
      Q.eqv_trans (Q.mul_congr (Q.eqv_refl gamma) hu) (Q.mul_zero gamma)
    exact Q.eqv_trans hsum hgu

private theorem q_add_eqv_zero_imp_left {a b : Q} (h : (a +q b) ≈q Q.zero) : a ≈q Q.neg b := by
  unfold Q.eqv at h ⊢; simp [Int.neg_mul] at h ⊢; omega

/-- Exact algebraic identity at dilaton stationarity (`∂_φ u_eff = 0`):
`γ * (u_bulk + u_brane) = (γ - β) * u_brane`. -/
theorem sled_dilaton_stationarity_energy_identity (gamma beta uBulk uBrane : Q)
    (hstat : sledDilatonDeriv gamma beta uBulk uBrane ≈q Q.zero) :
    gamma *q sledEffectiveEnergy uBulk uBrane ≈q (gamma -q beta) *q uBrane := by
  unfold sledDilatonDeriv at hstat
  unfold sledEffectiveEnergy
  have hneg : gamma *q uBulk ≈q Q.neg (beta *q uBrane) := q_add_eqv_zero_imp_left hstat
  have h1 : gamma *q (uBulk +q uBrane) ≈q gamma *q uBulk +q gamma *q uBrane :=
    Q.left_distrib gamma uBulk uBrane
  have h2 : gamma *q uBulk +q gamma *q uBrane ≈q Q.neg (beta *q uBrane) +q gamma *q uBrane :=
    Q.add_congr hneg (Q.eqv_refl _)
  have h3 : Q.neg (beta *q uBrane) +q gamma *q uBrane ≈q gamma *q uBrane -q beta *q uBrane :=
    Q.add_comm (Q.neg (beta *q uBrane)) (gamma *q uBrane)
  have h4 : gamma *q uBrane -q beta *q uBrane ≈q (gamma -q beta) *q uBrane :=
    Q.eqv_symm (Q.right_distrib_sub gamma beta uBrane)
  exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 h4))

/-- **SLED / Brane Dilaton Runaway No-Go:**
If `γ ≠ 0`, `β ≠ γ` (the brane tension breaks classical scale invariance relative to the bulk),
and `u_brane ≠ 0`, then dilaton stationarity (`∂_φ u_eff = 0`) and 4D flatness (`u_eff = 0`)
cannot both hold simultaneously. -/
theorem sled_scale_breaking_brane_destroys_flatness (gamma beta uBulk uBrane : Q)
    (hgamma : ¬(gamma ≈q Q.zero)) (hdiff : ¬(beta ≈q gamma)) (hbrane : ¬(uBrane ≈q Q.zero)) :
    ¬(sledDilatonDeriv gamma beta uBulk uBrane ≈q Q.zero ∧
      sledEffectiveEnergy uBulk uBrane ≈q Q.zero) := by
  intro ⟨hstat, hflat⟩
  have hid := sled_dilaton_stationarity_energy_identity gamma beta uBulk uBrane hstat
  have h0 : gamma *q sledEffectiveEnergy uBulk uBrane ≈q Q.zero :=
    Q.eqv_trans (Q.mul_congr (Q.eqv_refl gamma) hflat) (Q.mul_zero gamma)
  have hprod0 : (gamma -q beta) *q uBrane ≈q Q.zero := Q.eqv_trans (Q.eqv_symm hid) h0
  have hgb_nz : ¬((gamma -q beta) ≈q Q.zero) := by
    intro heq
    rw [Q.sub_eqv_zero_iff] at heq
    exact hdiff (Q.eqv_symm heq)
  exact Q.mul_ne_zero hgb_nz hbrane hprod0

/-- Contrapositive classification: any flat, stationary dilaton solution (`γ ≠ 0`) forces
either vanishing brane vacuum energy (`u_brane = 0`, re-introducing fine-tuning) or
exact scale invariance (`β = γ`, destroyed by SM quantum loops). -/
theorem sled_flat_stationary_forces_tuning_or_invariance (gamma beta uBulk uBrane : Q)
    (hgamma : ¬(gamma ≈q Q.zero))
    (hstat : sledDilatonDeriv gamma beta uBulk uBrane ≈q Q.zero)
    (hflat : sledEffectiveEnergy uBulk uBrane ≈q Q.zero) :
    uBrane ≈q Q.zero ∨ beta ≈q gamma := by
  by_cases hb : uBrane ≈q Q.zero
  · exact Or.inl hb
  · by_cases hbg : beta ≈q gamma
    · exact Or.inr hbg
    · exact False.elim (sled_scale_breaking_brane_destroys_flatness gamma beta uBulk uBrane hgamma hbg hb ⟨hstat, hflat⟩)

/-! ## Section 8: Local N=1 SUGRA `Str M²` & Kähler Curvature Dichotomy (Ferrara-Kounnas-Zwirner) -/

/-- Ferrara-Kounnas-Zwirner (`hep-th/9405188`) tree-level supertrace in 4D local N=1 SUGRA:
`Str M² = 2 m_{3/2}² ((N_chiral - 1) - R_F)`, where `R_F` is the Kähler Ricci contraction along the goldstino. -/
def sugraStrM2 (nChiral : Nat) (m32Sq rF : Q) : Q :=
  Q.ofNat 2 *q m32Sq *q ((Q.ofNat nChiral -q Q.one) -q rF)

theorem sugra_strM2_zero_iff_kahler_tuning (nChiral : Nat) (m32Sq rF : Q) (hm : Q.zero <q m32Sq) :
    sugraStrM2 nChiral m32Sq rF ≈q Q.zero ↔ rF ≈q (Q.ofNat nChiral -q Q.one) := by
  unfold sugraStrM2
  have h2m_pos : Q.zero <q Q.ofNat 2 *q m32Sq := Q.mul_pos (Q.ofNat_pos (by omega)) hm
  have h2m_nz : ¬((Q.ofNat 2 *q m32Sq) ≈q Q.zero) := Q.ne_eqv_of_gt h2m_pos
  constructor
  · intro h
    have h' : (Q.ofNat 2 *q m32Sq) *q ((Q.ofNat nChiral -q Q.one) -q rF) ≈q (Q.ofNat 2 *q m32Sq) *q Q.zero :=
      Q.eqv_trans h (Q.eqv_symm (Q.mul_zero _))
    have hdiff := Q.eqv_of_mul_eqv_mul_ne_zero h2m_nz h'
    exact Q.eqv_symm (Q.sub_eqv_zero_iff.mp hdiff)
  · intro hrF
    have hdiff : ((Q.ofNat nChiral -q Q.one) -q rF) ≈q Q.zero :=
      Q.sub_eqv_zero_iff.mpr (Q.eqv_symm hrF)
    exact Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hdiff) (Q.mul_zero _)

/-- Minimal flat Kähler manifold (`R_F = 0`): `Str M² = 0` holds iff `N_chiral = 1`. -/
theorem minimal_kahler_strM2_zero_iff_n_eq_1 (nChiral : Nat) (m32Sq rF : Q)
    (hm : Q.zero <q m32Sq) (hrF : rF ≈q Q.zero) :
    sugraStrM2 nChiral m32Sq rF ≈q Q.zero ↔ nChiral = 1 := by
  rw [sugra_strM2_zero_iff_kahler_tuning nChiral m32Sq rF hm]
  constructor
  · intro h
    have hn1 : Q.ofNat nChiral -q Q.one ≈q Q.zero := Q.eqv_trans (Q.eqv_symm h) hrF
    have hn : Q.ofNat nChiral ≈q Q.one := Q.sub_eqv_zero_iff.mp hn1
    unfold Q.eqv at hn; simp at hn; omega
  · intro hn
    subst hn
    exact Q.eqv_trans hrF (Q.eqv_symm (Q.sub_self Q.one))

/-- Maximal/no-scale `SU(1,N)/U(N)` coset Kähler geometry (`R_F = N_chiral + 1`):
`Str M² = -4 m_{3/2}² < 0` unconditionally for all `N_chiral`, generating the `O(τ⁶ M_Pl⁴)` overshoot. -/
theorem noscale_su1n_strM2_always_neg (nChiral : Nat) (m32Sq rF : Q)
    (hm : Q.zero <q m32Sq) (hrF : rF ≈q (Q.ofNat nChiral +q Q.one)) :
    sugraStrM2 nChiral m32Sq rF ≈q Q.neg (Q.ofNat 4 *q m32Sq) ∧
    sugraStrM2 nChiral m32Sq rF <q Q.zero := by
  unfold sugraStrM2
  have hdiff1 : (Q.ofNat nChiral -q Q.one) -q rF ≈q (Q.ofNat nChiral -q Q.one) -q (Q.ofNat nChiral +q Q.one) :=
    Q.sub_congr (Q.eqv_refl _) hrF
  have hdiff2 : (Q.ofNat nChiral -q Q.one) -q (Q.ofNat nChiral +q Q.one) ≈q Q.neg (Q.ofNat 2) := by
    unfold Q.eqv; simp; omega
  have hdiff := Q.eqv_trans hdiff1 hdiff2
  have hmul : (Q.ofNat 2 *q m32Sq) *q ((Q.ofNat nChiral -q Q.one) -q rF) ≈q
      (Q.ofNat 2 *q m32Sq) *q Q.neg (Q.ofNat 2) :=
    Q.mul_congr (Q.eqv_refl _) hdiff
  have hsimp : (Q.ofNat 2 *q m32Sq) *q Q.neg (Q.ofNat 2) ≈q Q.neg (Q.ofNat 4 *q m32Sq) := by
    unfold Q.eqv
    simp only [Q.mul_num, Q.mul_den, Q.neg_num, Q.neg_den, Q.ofNat_num, Q.ofNat_den]
    simp only [Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg]
    calc -(((2 : Int) * m32Sq.num * 2) * m32Sq.den)
        = -(((2 : Int) * 2 * m32Sq.num) * m32Sq.den) := by ac_rfl
      _ = -((4 * m32Sq.num) * m32Sq.den) := rfl
  have heq := Q.eqv_trans hmul hsimp
  have h4pos : Q.zero <q Q.ofNat 4 *q m32Sq := Q.mul_pos (Q.ofNat_pos (by omega)) hm
  have hneg_lt : Q.neg (Q.ofNat 4 *q m32Sq) <q Q.zero := by
    unfold Q.lt at h4pos ⊢; simp at h4pos ⊢; omega
  exact ⟨heq, Q.lt_of_eqv_left heq hneg_lt⟩

/-! ## Section 9: 6D Equal-Radius Casimir Overshoot at Eöt-Wash 2020 (`R ≤ 30 μm`) -/

private theorem q_pow_pos {a : Q} (ha : Q.zero <q a) (k : Nat) : Q.zero <q Q.pow a k := by
  induction k with
  | zero => unfold Q.pow Q.lt; simp
  | succ m ih => exact Q.mul_pos ha ih

private theorem q_pow_lt_pow_of_pos {a b : Q} (ha : Q.zero <q a) (hab : a <q b) :
    ∀ k : Nat, 1 ≤ k → Q.pow a k <q Q.pow b k
  | 0, hk => by omega
  | k + 1, _ => by
      cases k with
      | zero =>
          simpa only [Q.pow] using Q.lt_of_eqv_left (Q.mul_one a)
            (Q.lt_of_lt_of_le hab (Q.le_of_eqv (Q.eqv_symm (Q.mul_one b))))
      | succ m =>
          have hk1 : Q.pow a (m + 1) <q Q.pow b (m + 1) := q_pow_lt_pow_of_pos ha hab (m + 1) (by omega)
          have ha_pow_pos : Q.zero <q Q.pow a (m + 1) := q_pow_pos ha (m + 1)
          have hb_pos : Q.zero <q b := Q.lt_trans ha hab
          exact Q.lt_trans (Q.mul_lt_mul_of_pos_right hab ha_pow_pos) (Q.mul_lt_mul_of_pos_left hk1 hb_pos)

/-- Observed dark energy density `ρ_obs = (2.25 meV)⁴` in `meV⁴`. -/
def rhoObs_meV4 : Q :=
  Q.pow (Q.divPos (Q.ofNat 225) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4

/-- For `n = 2` equal-radius compactification (`R ≤ 30 μm` from Eöt-Wash 2020),
the lightest Kaluza-Klein scale obeys `m_KK = ħc / R > 6.57 meV`. -/
theorem eotwash2020_n2_radius_forces_kk_mass_gt_6_57_meV (R : Q) (hR : Q.zero <q R)
    (hR_le : R ≤q Q.ofNat 30) :
    Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q Q.divPos hbarC_meV_um R hR := by
  rw [Q.lt_divPos_iff hR]
  have h1 : Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q R ≤q
      Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q Q.ofNat 30 :=
    Q.mul_le_mul_of_nonneg_left hR_le (Q.le_of_lt (Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))))
  have h2 : Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q Q.ofNat 30 <q hbarC_meV_um := by
    unfold hbarC_meV_um Q.lt; simp
  exact Q.lt_of_le_of_lt h1 h2

/-- Because `m_KK > 6.57 meV` whenever `R ≤ 30 μm`, the naive 6D Casimir energy scale `(ħc / R)⁴`
exceeds `72 * ρ_obs` unconditionally. -/
theorem casimir_n2_eotwash_overshoot_72x (R : Q) (hR : Q.zero <q R)
    (hR_le : R ≤q Q.ofNat 30) :
    Q.ofNat 72 *q rhoObs_meV4 <q Q.pow (Q.divPos hbarC_meV_um R hR) 4 := by
  have hlt := eotwash2020_n2_radius_forces_kk_mass_gt_6_57_meV R hR hR_le
  have h657pos : Q.zero <q Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega)) :=
    Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))
  have hpow : Q.pow (Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 <q
      Q.pow (Q.divPos hbarC_meV_um R hR) 4 :=
    q_pow_lt_pow_of_pos h657pos hlt 4 (by omega)
  have hnum : Q.ofNat 72 *q rhoObs_meV4 <q
      Q.pow (Q.divPos (Q.ofNat 657) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 := by
    unfold rhoObs_meV4 Q.lt
    simp only [Q.pow, Q.mul_num, Q.mul_den, Q.divPos_num, Q.divPos_den, Q.ofNat_num, Q.ofNat_den, Q.one_num, Q.one_den]
    decide
  exact Q.lt_trans hnum hpow

/-- Matching `c_Cas * m_KK⁴ = ρ_obs` for `R ≤ 30 μm` forces extreme tuning/suppression `c_Cas < 1/72`. -/
theorem casimir_n2_requires_small_coeff (R cCas : Q) (hR : Q.zero <q R)
    (hR_le : R ≤q Q.ofNat 30) (hc_pos : Q.zero <q cCas)
    (hmatch : cCas *q Q.pow (Q.divPos hbarC_meV_um R hR) 4 ≈q rhoObs_meV4) :
    cCas <q Q.divPos Q.one (Q.ofNat 72) (Q.ofNat_pos (by omega)) := by
  have hover := casimir_n2_eotwash_overshoot_72x R hR hR_le
  have hmul_over : cCas *q (Q.ofNat 72 *q rhoObs_meV4) <q
      cCas *q Q.pow (Q.divPos hbarC_meV_um R hR) 4 :=
    Q.mul_lt_mul_of_pos_left hover hc_pos
  have hright : cCas *q (Q.ofNat 72 *q rhoObs_meV4) <q rhoObs_meV4 :=
    Q.lt_of_eqv_right hmul_over hmatch
  have hcomm : (cCas *q Q.ofNat 72) *q rhoObs_meV4 <q Q.one *q rhoObs_meV4 := by
    have hl : (cCas *q Q.ofNat 72) *q rhoObs_meV4 ≈q cCas *q (Q.ofNat 72 *q rhoObs_meV4) :=
      Q.mul_assoc cCas (Q.ofNat 72) rhoObs_meV4
    have hr : rhoObs_meV4 ≈q Q.one *q rhoObs_meV4 := Q.eqv_symm (Q.one_mul rhoObs_meV4)
    exact Q.lt_of_eqv_left hl (Q.lt_of_lt_of_le hright (Q.le_of_eqv hr))
  have hrho_pos : Q.zero <q rhoObs_meV4 := by
    unfold rhoObs_meV4
    exact q_pow_pos (Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))) 4
  have h72 : cCas *q Q.ofNat 72 <q Q.one :=
    Q.lt_of_mul_lt_mul_pos_left hrho_pos
      (Q.lt_of_eqv_left (Q.mul_comm rhoObs_meV4 (cCas *q Q.ofNat 72))
        (Q.lt_of_lt_of_le hcomm (Q.le_of_eqv (Q.mul_comm (Q.one) rhoObs_meV4))))
  exact (Q.lt_divPos_iff (Q.ofNat_pos (by omega))).mpr h72

/-! ## Section 10: Single-Dominant-Superpartner Refutation & Brane-Scale Lower Bounds -/

/-- Exact contradiction against Schmidhuber's `0.5–5 meV` single-dominant-superpartner scenario
under Eöt-Wash 2020 (`λ ≤ 38.6 μm` for `|α| ≥ 1`). -/
theorem schmidhuber_single_dominant_partner_excluded (m : Q) (hm : Q.zero <q m) :
    ¬(m ≤q Q.ofNat 5 ∧ comptonUm m hm ≤q Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega))) := by
  intro ⟨hm_le, hEW⟩
  have hgt := schmidhuber_5meV_excluded_by_eotwash2020 m hm hm_le
  exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hgt hEW)

/-- Since `64 π² < 636`, any dominant massive superpartner allowed by Eöt-Wash 2020 (`λ ≤ 38.6 μm`)
with `L = ln(4 Λ² / m²) ≥ 60` has single-state CW vacuum energy `m⁴ L / (64 π²) > (m⁴ L)/636 > 2.5 ρ_obs`. -/
theorem single_partner_cw_overshoot_at_ew2020 (m L : Q) (hm : Q.zero <q m)
    (hEW : comptonUm m hm ≤q Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega)))
    (hL : Q.ofNat 60 ≤q L) :
    Q.divPos (Q.ofNat 5) (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q rhoObs_meV4 <q
      Q.divPos (Q.pow m 4 *q L) (Q.ofNat 636) (Q.ofNat_pos (by omega)) := by
  have hm511 : Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q m :=
    eotwash2020_forces_mass_gt_5_11_meV m hm hEW
  have h511_pos : Q.zero <q Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) :=
    Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))
  have hm4 : Q.pow (Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 <q Q.pow m 4 :=
    q_pow_lt_pow_of_pos h511_pos hm511 4 (by omega)
  have hm4pos : Q.zero <q Q.pow m 4 := q_pow_pos hm 4
  have h60pos : Q.zero <q Q.ofNat 60 := Q.ofNat_pos (by omega)
  have hnum_lt : Q.pow (Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 *q Q.ofNat 60 <q
      Q.pow m 4 *q L := by
    have ha : Q.pow (Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 *q Q.ofNat 60 <q
        Q.pow m 4 *q Q.ofNat 60 := Q.mul_lt_mul_of_pos_right hm4 h60pos
    have hb : Q.pow m 4 *q Q.ofNat 60 ≤q Q.pow m 4 *q L := Q.mul_le_mul_of_nonneg_left hL (Q.le_of_lt hm4pos)
    exact Q.lt_of_lt_of_le ha hb
  have hconst : Q.divPos (Q.ofNat 5) (Q.ofNat 2) (Q.ofNat_pos (by omega)) *q rhoObs_meV4 *q Q.ofNat 636 <q
      Q.pow (Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega))) 4 *q Q.ofNat 60 := by
    unfold rhoObs_meV4 Q.lt
    simp only [Q.pow, Q.mul_num, Q.mul_den, Q.divPos_num, Q.divPos_den, Q.ofNat_num, Q.ofNat_den, Q.one_num, Q.one_den]
    decide
  rw [Q.lt_divPos_iff (Q.ofNat_pos (by omega))]
  exact Q.lt_trans hconst hnum_lt

/-- Reduced Planck scale `M_P = 2.435` in `TeV² / meV` (`2.435 × 10²⁷ eV`). -/
def mPl_TeV2_per_meV : Q :=
  Q.divPos (Q.ofNat 2435) (Q.ofNat 1000) (Q.ofNat_pos (by omega))

/-- Lower bounds on the 4-step brane SUSY-breaking scale `m_brane² = m_bulk * M_P`:
Eöt-Wash 2020 (`λ ≤ 38.6 μm`) forces `m_brane > 3.52 TeV`, and pushing null searches to
`λ ≤ 10 μm` forces `m_brane > 6.93 TeV` (exceeding Schmidhuber's `2–6 TeV` benchmark). -/
theorem surviving_window_forces_brane_scale_ge_3_52_TeV (m : Q) (hm : Q.zero <q m)
    (hEW : comptonUm m hm ≤q Q.divPos (Q.ofNat 386) (Q.ofNat 10) (Q.ofNat_pos (by omega))) :
    Q.sq (Q.divPos (Q.ofNat 352) (Q.ofNat 100) (Q.ofNat_pos (by omega))) <q m *q mPl_TeV2_per_meV := by
  have hm511 : Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q m :=
    eotwash2020_forces_mass_gt_5_11_meV m hm hEW
  have hmPl_pos : Q.zero <q mPl_TeV2_per_meV := by
    unfold mPl_TeV2_per_meV; exact Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))
  have hmul := Q.mul_lt_mul_of_pos_right hm511 hmPl_pos
  have hconst : Q.sq (Q.divPos (Q.ofNat 352) (Q.ofNat 100) (Q.ofNat_pos (by omega))) <q
      Q.divPos (Q.ofNat 511) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q mPl_TeV2_per_meV := by
    unfold mPl_TeV2_per_meV Q.sq Q.lt; simp
  exact Q.lt_trans hconst hmul

theorem null_at_10um_forces_brane_scale_gt_6_93_TeV (m : Q) (hm : Q.zero <q m)
    (h10 : comptonUm m hm ≤q Q.ofNat 10) :
    Q.sq (Q.divPos (Q.ofNat 693) (Q.ofNat 100) (Q.ofNat_pos (by omega))) <q m *q mPl_TeV2_per_meV := by
  unfold comptonUm at h10
  rw [Q.divPos_le_iff hm] at h10
  have h1973 : Q.divPos (Q.ofNat 1973) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q Q.ofNat 10 <q hbarC_meV_um := by
    unfold hbarC_meV_um Q.lt; simp
  have hmul10 : Q.ofNat 10 *q Q.divPos (Q.ofNat 1973) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q
      Q.ofNat 10 *q m :=
    Q.lt_of_eqv_left (Q.mul_comm (Q.ofNat 10) (Q.divPos (Q.ofNat 1973) (Q.ofNat 100) (Q.ofNat_pos (by omega))))
      (Q.lt_of_lt_of_le h1973 h10)
  have hm_gt : Q.divPos (Q.ofNat 1973) (Q.ofNat 100) (Q.ofNat_pos (by omega)) <q m :=
    Q.lt_of_mul_lt_mul_pos_left (Q.ofNat_pos (by omega)) hmul10
  have hmPl_pos : Q.zero <q mPl_TeV2_per_meV := by
    unfold mPl_TeV2_per_meV; exact Q.divPos_pos (Q.ofNat_pos (by omega)) (Q.ofNat_pos (by omega))
  have hmul := Q.mul_lt_mul_of_pos_right hm_gt hmPl_pos
  have hconst : Q.sq (Q.divPos (Q.ofNat 693) (Q.ofNat 100) (Q.ofNat_pos (by omega))) <q
      Q.divPos (Q.ofNat 1973) (Q.ofNat 100) (Q.ofNat_pos (by omega)) *q mPl_TeV2_per_meV := by
    unfold mPl_TeV2_per_meV Q.sq Q.lt; simp
  exact Q.lt_trans hconst hmul

end BraneCC
