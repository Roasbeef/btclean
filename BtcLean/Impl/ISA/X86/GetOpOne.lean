import BtcLean.Impl.ISA.X86.GetOp
import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.X86.Reserve

/-!
  # Checked x86-64 token reads without payload bytes

  OP_0 pushes an empty byte vector. Opcodes above OP_PUSHDATA4
  have no payload. The reader advances one byte on both paths.

  Checked claims:
  * The reader checks an optional, initially unallocated vector.
  * The reader loads one byte and publishes the new cursor and opcode.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

/-- The reader needs access to the cursor, opcode and first script
byte. A supplied vector must lie outside the writable locations. -/
structure Access (perm : Permissions) (w : Area) (vec p : Word) : Prop where
  /-- The cursor is readable. -/
  iter : UserSpan perm.readable w.iter 8
  /-- The cursor can advance. -/
  advance : UserSpan perm.writable w.iter 8
  /-- The opcode slot can be marked invalid and filled. -/
  publish : UserSpan perm.writable w.dst 4
  /-- The opcode byte is readable. -/
  opcode : UserSpan perm.readable p 1
  /-- A supplied vector is separate from parser writes. -/
  header : vec ≠ 0 → UserSpan perm.readable vec 24 ∧ w.Clear 88 vec 24

variable {perm : Permissions} {w : Area} {base p stop vec fs : Word} {f : Flags}
  {m heap : Memory} {r : Nat → Word} {op : UInt8} {tail : List UInt8}

/-- The cursor, opcode, success word and frame registers at the common guard check. -/
def Published (base vec fs : Word) (w : Area) (m : Memory)
    (p : Word) (op : UInt8) (t : State) : Prop :=
  t.pc = base + 322 ∧ HeldAt vec w t.regs ∧ t.fsBase = fs ∧
  w.Fields m t.mem (p + 1) op ∧ t.regs 0 = 1

private theorem publishOne (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (held : HeldAt vec w r)
    (fields : w.Fields m heap (p + 1) 0xff) (code : r 14 = word op.toNat)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    CheckedArrives perm ⟨base + 271, r, f, heap, fs⟩ (Published base vec fs w m p op) := by
  have hm := layout.mapped fields.1
  x86_block hm
  simp only [held.2.2.1, code, addZero, zeroAdd]
  refine ⟨access.publish, ?_⟩
  have final := fields.commit layout.1 op
  have image := layout.mapped final.1
  x86_block image
  exact ⟨(ex.2 322 (by decide +kernel)).1, _, .refl, rfl, held, rfl, final, rfl⟩

private theorem vacant (access : Access perm w vec p) (nonnull : vec ≠ 0)
    (empty : Output.Header m vec 0 0 0) (keep : w.Kept m heap) :
    Output.Header heap vec 0 0 0 := by
  obtain ⟨a, b, c⟩ := (access.header nonnull).2.away (by decide)
  exact empty.after (fun i hi =>
    keep _ _ ⟨a.field i 8 hi, b.field i 8 hi, c.field i 8 hi⟩)

private theorem publishZero (layout : w.Layout base coreAMD64GetOp m p stop (0 :: tail))
    (access : Access perm w vec p) (held : HeldAt vec w r)
    (fields : w.Fields m heap (p + 1) 0xff)
    (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (code : r 14 = word (0 : UInt8).toNat) (atData : r 13 = p + 1) (last : r 0 = stop)
    (len : r 1 = word 0)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    CheckedArrives perm ⟨base + 134, r, f, heap, fs⟩ (Published base vec fs w m p 0) := by
  have hm := layout.mapped fields.1
  have full := layout.view fields.1
  have rest : ScriptRange heap (p + 1) stop tail := full.drop (by simp : 1 ≤ (0 :: tail).length)
  x86_block hm
  rw [last, atData, rest.signed, ite_eq_right (by simp)]
  x86_block hm
  rw [len, rest.unsigned, low (by decide : 0 < 2 ^ 32)]
  rw [ite_eq_right (by simp [word])]
  x86_block hm
  rw [held.2.2.2]
  by_cases null : vec = 0
  case' pos =>
    rw [ite_eq_left (by simp [null])]
  case' neg =>
    rw [ite_eq_right (by simpa using null)]
    have h := (access.header null).1
    obtain ⟨start, finish, cap⟩ := vacant access null (empty null) fields.1
    x86_block hm
    simp only [zeroAdd, addZero, held.2.2.2, start, cap, len]
    refine ⟨by simpa using h.field 0 8 (by decide), Spend.xSlot h (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    x86_block hm
    simp only [zeroAdd, held.2.2.2, finish]
    refine ⟨Spend.xSlot h (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    x86_block hm
    rw [atData, low (by decide : 0 < 2 ^ 32)]
    rw [ite_eq_left (by simp [word])]
    x86_block hm
    x86_block hm 262
    simp only [held.2.1, zeroAdd, addZero, fields.2.1]
    refine ⟨access.iter, ?_⟩
  all_goals
    x86_block hm
    simp (config := { failIfUnchanged := false }) only [zeroAdd, addZero, held.2.1,
      atData, len, low (by decide : 0 < 2 ^ 32)]
    refine ⟨access.advance, ?_⟩
    simp (config := { failIfUnchanged := false }) only [show word 0 = 0 from rfl, addZero]
    exact publishOne layout access held (fields.advance layout.1 _) code ex

/-- A readable one-byte token advances the cursor by one. OP_0
takes the empty-payload path while non-push opcodes publish directly. -/
theorem readOne (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (held : HeldAt vec w r) (fields : w.Fields m heap p 0xff)
    (last : r 0 = stop) (kind : op = 0 ∨ 78 < op.toNat)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    CheckedArrives perm ⟨base + 72, r, f, heap, fs⟩ (Published base vec fs w m p op) := by
  have hm := layout.mapped fields.1
  have view := layout.view fields.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.1, fields.2.1, last]
  refine ⟨access.iter, ?_⟩
  rw [decide_eq_true view.live, ite_eq_right (by decide : (!true) ≠ true)]
  x86_block hm
  rw [last, view.signed]
  rw [decide_eq_false (show ¬ ((op :: tail).length : Int) ≤ 0 by simp),
    ite_eq_right (by decide : false ≠ true)]
  x86_block hm
  simp only [zeroAdd, addZero, held.2.1]
  refine ⟨access.advance, ?_⟩
  have next := fields.advance layout.1 (p + 1)
  have now := layout.mapped next.1
  have byte : (word op.toNat).toNat = op.toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := op.toNat_lt; omega)]
  have trim := low (by have := op.toNat_lt; omega : op.toNat < 2 ^ 32)
  x86_block now
  simp only [zeroAdd, addZero, (layout.view next.1).opcode, trim]
  refine ⟨access.opcode, ?_⟩
  rw [Barrier.above, byte]
  rcases kind with rfl | large
  · rw [ite_eq_right (by decide)]
    x86_block now
    x86_block now 134
    exact publishZero layout access held next empty rfl rfl last trim ex
  · erw [ite_eq_left (decide_eq_true large)]
    exact publishOne layout access held next rfl ex

/-- The invalid opcode marker and optional empty-vector check leave
the reader ready to decode the first byte. -/
theorem bodyOne (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (access : Access perm w vec p) (empty : vec ≠ 0 → Output.Header m vec 0 0 0)
    (held : HeldAt vec w r) (cursor : readLE m w.iter 8 = p)
    (last : r 0 = stop) (arg : r 1 = vec) (kind : op = 0 ∨ 78 < op.toNat)
    (ex : UserSpan perm.executable base coreAMD64GetOp.size) :
    CheckedArrives perm ⟨base + 46, r, f, m, fs⟩ (Published base vec fs w m p op) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.1]
  refine ⟨access.publish, ?_⟩
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  x86_block image
  rw [arg]
  by_cases null : vec = 0
  · rw [ite_eq_left (by simp [null])]
    exact readOne layout access empty held fields last kind ex
  · rw [ite_eq_right (by simpa using null)]
    have h := (access.header null).1
    obtain ⟨start, finish, _⟩ := vacant access null (empty null) fields.1
    x86_block image
    simp only [zeroAdd, addZero, arg, start, finish]
    refine ⟨by simpa using h.field 0 8 (by decide), Spend.xSlot h (by decide), ?_⟩
    rw [ite_eq_left (by decide)]
    exact readOne layout access empty held fields last kind ex

end BtcLean.Impl.ISA.X86.GetOp
