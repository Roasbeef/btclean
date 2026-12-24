import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralAdvance

/-!
  # Advancing OP_HASH160 with an occupied null slot

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Advancing the opcode counter preserves the three stack slots and loaded literal.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {s t : State} {cursor : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter has returned to the reader through the linked
position update, with the same script, cursor and control words. -/
structure ZeroKeyLooped (hash : List UInt8) (cursor : Word) (s t : State) : Prop where
  /-- The actual interpreter took the back edge. -/
  path : CheckedTrace permissions s t
  /-- This is the reader setup inside the same interpreter. -/
  pc : t.pc = coreAMD64EvalScriptBase + 490
  /-- Only the four-byte opcode-position word was updated. -/
  mem : t.mem = Eval.increment s.mem sp
  /-- The TLS base is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The script object and stack registers are still live. -/
  regs : Eval.Live sp (registers 6) t.regs
  /-- The original script and caller frame survive the position increment. -/
  frame : ZeroKeyLiteralFrame hash t.mem
  /-- The next byte remains at the same cursor. -/
  iter : readLE t.mem (sp + 184#64) 8 = cursor
  /-- This is an active branch. -/
  active : (readLE t.mem (sp + 112#64) 4).truncate 32 = -1

/-- If the cursor has not reached the original end, the checked
position increment continues the same script at +490. -/
theorem ZeroKeyLiteralFrame.advance (frame : ZeroKeyLiteralFrame hash s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 723)
    (tls : s.fsBase = 0x6000)
    (regs : Eval.Live sp (registers 6) s.regs)
    (active : (readLE s.mem (sp + 112#64) 4).truncate 32 = -1)
    (iter : readLE s.mem (sp + 184#64) 8 = cursor)
    (more : cursor.toNat < (data + 25).toNat) :
    ∃ t, ZeroKeyLooped hash cursor s t := by
  have code := region_mapped frame.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have next := Eval.advance (f := s.flags) (fs := s.fsBase) code regs.2.1
    (readable (by decide)) (writable (by decide) (by decide)) (by decide) ex
  rw [← pc] at next
  obtain ⟨_, t, path, dest, mem, seg, saved⟩ := next
  rw [iter, frame.last, ite_eq_left more] at dest
  refine ⟨t, path, dest, mem, seg.trans tls, ⟨(saved 4 (by decide)).trans regs.1,
    (saved 5 (by decide)).trans regs.2.1, (saved 12 (by decide)).trans regs.2.2⟩, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · apply frame.after
    · intro off j fits away _ _
      refine DisjointRead.read_store (DisjointRead.atOffsets sp ?_) _ _
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      norm_num
      omega
    intro a n safe
    exact (safe.1.2.2.1.storeField 108 4 (by decide)).read_store _ _
  · simp (disch := decide) only [Eval.increment, DisjointRead.read_field, iter]
  simp (disch := decide) only [Eval.increment, DisjointRead.read_field, active]

/-- The same stack items and their original allocation survive
the position store without changing either stack bound. -/
theorem ZeroKeyLooped.stack
    (h : ZeroKeyLooped hash cursor s t)
    (stack : ItemStack permissions live s.mem sp array count items) :
    ItemStack permissions live t.mem sp array count items := by
  rw [h.mem]
  have hdr : DisjointRead (sp + 108#64) 4 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  exact stack.after (stack.header.after (fun i hi => (hdr.field i 8 hi).read_store _ _))
    (fun _ _ gap => (gap _ _ (held (by decide))).read_store _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
