import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # Running a compiled copy of known length on x86-64

  GCC expands a copy of at most 28 bytes into word moves chosen by the
  length. For one fixed length every branch is decided by constants. The
  tactic runs such code to its join point and collects the moves.

  Checked claims:
  * A move inside the object needs only the permissions of the object.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)

variable {permit : Word → Prop} {a : Word} {n : Nat}

/-- A field at a constant offset. -/
theorem UserSpan.at_ (h : UserSpan permit a n) (o : Word) (w : Nat) (fit : o.toNat + w ≤ n) :
    UserSpan permit (a + o) w := by
  simpa using h.field o.toNat w fit

/-- The field at the start. -/
theorem UserSpan.head (h : UserSpan permit a n) (w : Nat) (fit : w ≤ n) :
    UserSpan permit a w := by
  simpa using h.field 0 w (by omega)

/-- A store at a constant offset in the object leads on. -/
theorem piece_next {p : RV64.Permissions} {base pc fs v : Word} {img : Array (BitVec 8)}
    {m : Btcd.RiscV.Memory} {w : Nat} {r : Nat → Word} {f : Flags} {post : State → Prop}
    (code : Btcd.RiscV.Text.Mapped base img m) (ex : UserSpan p.executable base img.size)
    (write : UserSpan p.writable a n) (o : Word) (fit : o.toNat + w ≤ n)
    (next : Btcd.RiscV.Text.Mapped base img (Btcd.RiscV.storeLE w m (a + o) v) →
      CheckedArrives p ⟨pc, r, f, Btcd.RiscV.storeLE w m (a + o) v, fs⟩ post) :
    UserSpan p.writable (a + o) w ∧
      CheckedArrives p ⟨pc, r, f, Btcd.RiscV.storeLE w m (a + o) v, fs⟩ post :=
  store_next code ex (write.at_ o w fit) next

/-- So does a store at its start. -/
theorem piece_first {p : RV64.Permissions} {base pc fs v : Word} {img : Array (BitVec 8)}
    {m : Btcd.RiscV.Memory} {w : Nat} {r : Nat → Word} {f : Flags} {post : State → Prop}
    (code : Btcd.RiscV.Text.Mapped base img m) (ex : UserSpan p.executable base img.size)
    (write : UserSpan p.writable a n) (fit : w ≤ n)
    (next : Btcd.RiscV.Text.Mapped base img (Btcd.RiscV.storeLE w m a v) →
      CheckedArrives p ⟨pc, r, f, Btcd.RiscV.storeLE w m a v, fs⟩ post) :
    UserSpan p.writable a w ∧
      CheckedArrives p ⟨pc, r, f, Btcd.RiscV.storeLE w m a v, fs⟩ post :=
  store_next code ex (write.head w fit) next

/-- Evaluate branches and offsets that depend only on constants. -/
macro "x86_ground " "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$facts,*, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceToNat, Nat.reduceLT,
    BitVec.reduceAnd, BitVec.reduceNeg, BitVec.reduceBEq, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, BitVec.reduceOfInt,
    BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.add_zero, decide_true, decide_false,
    Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, readLE_half])

/-- Collect the moves of a finished copy between disjoint objects and
check that they cover every byte. -/
macro "piece_moves " apart:ident : tactic => `(tactic| (
  dsimp only
  apply PieceCopy.all
  repeat first
    | with_reducible exact PieceCopy.start
    | with_reducible apply PieceCopy.moveAt (apart := $apart) (fit := by decide)
    | with_reducible apply PieceCopy.moveTop (apart := $apart) (fit := by decide)
  all_goals
    intros
    try simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat]
    omega))

/-- Run one block of a copy from an object with the permission `read` to
one with the permission `write`. -/
macro "x86_piece " code:ident ex:ident read:ident write:ident join:num
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  x86_block $code $join
  try x86_ground [$facts,*]
  repeat first
    | with_reducible refine piece_next $code $ex $write _ (by decide) fun $code => ?_
    | with_reducible refine piece_first $code $ex $write (by decide) fun $code => ?_
    | with_reducible refine And.intro (UserSpan.at_ $read _ _ (by decide)) ?_
    | with_reducible refine And.intro (UserSpan.head $read _ (by decide)) ?_))

end BtcLean.Impl.ISA.X86
