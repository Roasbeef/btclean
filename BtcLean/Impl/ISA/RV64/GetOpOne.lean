import BtcLean.Impl.ISA.Core.Output
import BtcLean.Impl.ISA.RV64.GetOpEntry

/-!
  # Checked one-byte tokens in the Core RV64 reader

  An opcode above OP_PUSHDATA4 has no data. OP_0 requests an empty
  push and reaches the same publication point through the vector
  capacity test. In both cases the cursor advances by one.

  Checked claims:
  * The reader checks the optional vector and both output references.
  * The only script load reads the byte at the nonempty cursor.
  * Publication leaves the new iterator and four-byte opcode intact.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 8192

/-- The cursor and opcode are writable, and the reader can inspect
the first byte and the optional, initially empty vector. -/
structure Access (perm : Permissions) (w : Area) (vec p : Word) : Prop where
  /-- The cursor is readable. -/
  iter : DataAccess perm.readable w.iter 8
  /-- The cursor can advance. -/
  advance : DataAccess perm.writable w.iter 8
  /-- The four-byte opcode slot can be marked invalid and filled. -/
  publish : DataAccess perm.writable w.dst 4
  /-- The opcode byte is readable. -/
  opcode : DataAccess perm.readable p 1
  /-- A supplied vector is aligned and separate from parser writes. -/
  header : vec ≠ 0 → Span perm.readable vec 24 ∧ vec.toNat % 8 = 0 ∧ w.Clear 112 vec 24

variable {perm : Permissions} {w : Area} {base p stop vec : Word}
  {m heap : Memory} {r initial : Nat → Word} {op : UInt8} {tail : List UInt8}

/-- The committed fields and success word at the common guard check. -/
def Published (base vec : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (p : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = base + 222 ∧ HeldAt vec w initial t.regs ∧
  w.Fields m t.mem (p + 1) op ∧ t.regs 10 = 1

private theorem publishOne (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (held : HeldAt vec w initial r)
    (fields : w.Fields m heap (p + 1) 0xff) (code : r 19 = word op.toNat)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    CheckedArrives perm ⟨base + 186, r, heap⟩ (Published base vec w initial m p op) := by
  have mapped := layout.mapped fields.1
  rv_block mapped
  rw [held.2.2.1, code]
  refine ⟨access.publish, ?_⟩
  have final := fields.commit layout.1 op
  have image := layout.mapped final.1
  rv_block image
  exact ⟨_, .refl, rfl, held, final, rfl⟩

private theorem emptyAfter (access : Access perm w vec p)
    (empty : vec ≠ 0 → Output.Header m vec 0 0 0) (keep : w.Kept m heap)
    (nonnull : vec ≠ 0) : Output.Header heap vec 0 0 0 := by
  obtain ⟨a, b, c⟩ := (access.header nonnull).2.2.away (by decide)
  exact (empty nonnull).after (fun i hi =>
    keep _ _ ⟨a.field i 8 hi, b.field i 8 hi, c.field i 8 hi⟩)

private theorem readFirst (access : Access perm w vec p) (nonnull : vec ≠ 0) :
    DataAccess perm.readable vec 8 :=
  ⟨(access.header nonnull).2.1, by simpa using (access.header nonnull).1.field 0 8 (by decide)⟩

private theorem publishZero (layout : w.Layout base coreRV64GetOp m p stop (0 :: tail))
    (access : Access perm w vec p) (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = 0) (byte : r 14 = 0) (next : r 9 = p + 1) (last : r 11 = stop)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    CheckedArrives perm ⟨base + 90, r, heap⟩ (Published base vec w initial m p 0) := by
  have mapped := layout.mapped fields.1
  have rest : ScriptRange heap (p + 1) stop tail := (layout.view fields.1).drop (k := 1) (by simp)
  rv_block mapped
  rw [byte, ite_eq_right (by decide)]
  rv_block mapped
  rw [last, next, rest.subw, word_signed (by have := rest.bound; omega), ite_eq_right (by simp)]
  rv_block mapped
  rw [byte, ite_eq_right (by simp)]
  rv_block mapped
  rw [held.2.2.2.1, byte]
  have zero : (0 : Word) <<< 32 >>> 32 = 0#64 := by decide
  by_cases null : vec = 0
  · rw [ite_eq_left (by simp [null])]
    rv_block mapped
    rw [next, held.2.1, zero, BitVec.add_zero]
    refine ⟨access.advance, ?_⟩
    exact publishOne layout access held (fields.advance layout.1 _) code ex
  · rw [ite_eq_right (by simpa using null)]
    have header := emptyAfter access empty fields.1 null
    obtain ⟨span, aligned, _⟩ := access.header null
    rv_block mapped
    rw [held.2.2.2.1, next, byte, zero, BitVec.add_zero]
    refine ⟨readFirst access null,
      Spend.rvSlot span aligned (by decide) (by decide) (by decide), ?_⟩
    rw [header.1, header.2.2, ite_eq_right (by decide)]
    rv_block mapped
    rw [held.2.2.2.1]
    refine ⟨Spend.rvSlot span aligned (by decide) (by decide) (by decide), ?_⟩
    rw [header.2.1, ite_eq_right (by decide)]
    rv_block mapped
    rw [next, ite_eq_left (by simp)]
    rv_block mapped
    rv_block mapped
    rw [held.2.1]
    refine ⟨access.iter, ?_⟩
    rw [fields.2.1]
    rv_block mapped
    rw [held.2.1]
    refine ⟨access.advance, ?_⟩
    exact publishOne layout access held (fields.advance layout.1 _) code ex

/-- For OP_0 or any opcode above OP_PUSHDATA4, the reader loads the
opcode byte and commits that opcode and a one-byte cursor advance. -/
theorem readOne (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap p 0xff)
    (last : r 11 = stop) (kind : op = 0 ∨ 78 < op.toNat)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    CheckedArrives perm ⟨base + 56, r, heap⟩ (Published base vec w initial m p op) := by
  have mapped := layout.mapped fields.1
  have view := layout.view fields.1
  rv_block mapped
  rw [held.2.1, last]
  refine ⟨access.iter, ?_⟩
  rw [fields.2.1, ite_eq_right (by simpa using view.live)]
  rv_block mapped
  rw [last, view.subw, word_signed (by have := view.bound; omega)]
  rw [ite_eq_right (by simp)]
  rv_block mapped
  rw [held.2.1]
  refine ⟨access.advance, ?_⟩
  have next := fields.advance layout.1 (p + 1)
  have now := layout.mapped next.1
  rv_block now
  refine ⟨access.opcode, ?_⟩
  have byte : (word op.toNat).toNat = op.toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := op.toNat_lt; omega)]
  rw [(layout.view next.1).opcode, byte]
  rcases kind with rfl | large
  · rw [ite_eq_right (by decide)]
    exact publishZero layout access empty held next rfl rfl rfl last ex
  · rw [ite_eq_left (by simpa using large)]
    exact publishOne layout access held next rfl ex

/-- The invalid marker and the optional check of the already empty vector
establish the same parser state for both output modes. -/
theorem bodyOne (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (held : HeldAt vec w initial (put r 8 (r 10))) (cursor : readLE m w.iter 8 = p)
    (last : r 11 = stop) (marker : r 15 = 0xff) (kind : op = 0 ∨ 78 < op.toNat)
    (ex : TextAccess perm base coreRV64GetOp.size) :
    CheckedArrives perm ⟨base + 40, r, m⟩ (Published base vec w initial m p op) := by
  have mapped := layout.2.2.1
  have dst : r 12 = w.dst := held.2.2.1
  have arg : r 13 = vec := held.2.2.2.1
  rv_block mapped
  rw [dst, marker]
  refine ⟨access.publish, ?_⟩
  have fields := layout.1.reset cursor
  have now := layout.mapped fields.1
  rv_block now
  rw [arg]
  by_cases null : vec = 0
  · rw [ite_eq_left (by simp [null])]
    exact readOne layout access empty held fields last kind ex
  · rw [ite_eq_right (by simpa using null)]
    obtain ⟨span, aligned, _⟩ := access.header null
    have header := emptyAfter access empty fields.1 null
    rv_block now
    rw [arg]
    refine ⟨readFirst access null,
      Spend.rvSlot span aligned (by decide) (by decide) (by decide), ?_⟩
    rw [header.1, header.2.1, ite_eq_left (by decide)]
    exact readOne layout access empty held fields last kind ex

end BtcLean.Impl.ISA.RV64.GetOp
