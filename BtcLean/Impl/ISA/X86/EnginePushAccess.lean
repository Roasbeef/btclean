import BtcLean.Impl.ISA.X86.EngineParseInput
import BtcLean.Impl.ISA.X86.PushOnly

/-!
  # The push-only call inside x86-64 NewEngine

  The scanner and its nested tokenizer fit in the first 248 bytes
  of the later parser's 256-byte stack area. The constructor adds
  the scanner text and one-byte reads of opcode records to the
  parser's permissions.

  Checked claims:
  * The represented unlocking script supplies all scanner inputs
    after the engine allocation and constructor spills.
  * A push-only script returns one at NewEngine offset 680 with
    registers restored and all memory outside the call area intact.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {sp g data cap fs : Word}
  {bytes : List UInt8} {r : Nat → Word} {f : Flags}

/-- In addition to the parser inputs, the push-only scan needs its
own executable image and the first byte of each opcode record. -/
def PushImage (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop :=
  Loaded live sp m btcdAMD64PushOnlyBase btcdAMD64PushOnly
    (UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size) ∧
  ∀ op, UserSpan p.readable (record btcdAMD64OpcodesBase op) 1

/-- The scanner's combined stack area starts exactly where the
parser will later place its frame. -/
theorem pushBottom (sp : Word) : Scan.bottom (Scan.frame sp) = child sp := by
  simp [Scan.bottom, Scan.frame, Next.frame, child, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- The scanner shares its entire frame with the later parser.
The same argument and stack permissions therefore cover Next. -/
theorem pushAccess (access : Parse.CompleteAccess p (child sp) g data bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClearAt true live sp) :
    PushOnly.Access p (Scan.frame sp) g data bytes := by
  have layout := access.layout
  have sub {a : Word} {n : Nat} (sep : DisjointRead (child sp) 256 a n) :
      Scan.Clear (Scan.frame sp) a n := by
    rw [Scan.Clear, pushBottom]
    simpa using sep.storeField 0 248 (by decide)
  refine ⟨⟨layout.next, ?_, ?_, sub (free _ _ image.next.2.2.1 image.next.2.2.2).clear.2.1,
    ?_, access.guard, sub access.guardFrame, access.barrier, sub access.flag, access.lookup,
    push.2⟩, push.1.2.1, sub (free _ _ push.1.2.2.1 push.1.2.2.2).clear.2.1⟩
  · rw [pushBottom]
    simpa using layout.read.field 0 248 (by decide)
  · rw [pushBottom]
    simpa using layout.write.field 0 248 (by decide)
  · rw [pushBottom]
    simpa using access.tables.field 0 248 (by decide)

/-- A complete script supplies the same access. -/
theorem ParseInput.pushAccess (ctx : ParseInput p live m sp g data cap bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClearAt true live sp) : PushOnly.Access p (Scan.frame sp) g data bytes :=
  NewEngine.pushAccess ctx.access image push free

/-- From the constructor's push-only call, a bounded push-only
unlocking script returns one through the linked continuation. -/
theorem ParseInput.runPushOnly (ctx : ParseInput p live m sp g data cap bytes)
    (env : Setup p live sp m) (image : ParserImage p live m sp g)
    (push : PushImage p live m sp) (free : StackClearAt true live sp)
    (kept : Preserved live sp 296 m heap)
    (bound : bytes.length < 2 ^ 31) (valid : Script.isPushOnly bytes = true)
    (stack : r 4 = sp) (thread : r 14 = g) (lo : r 46 = 0) (hi : r 47 = 0)
    (ptr : r 0 = data) (size : r 3 = word bytes.length) (capacity : r 1 = cap)
    (link : readLE heap sp 8 = btcdAMD64NewEngineBase + 680) :
    Returns p ⟨btcdAMD64PushOnlyBase, r, f, heap, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 680 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      Framed heap t.mem (child sp) 248) := by
  have access : PushOnly.Access p (Scan.frame (r 4)) (r 14) (r 0) bytes := by
    rw [stack, thread, ptr]
    exact ctx.pushAccess image push free
  have room : (readLE heap (r 14 + 16) 8).toNat < (Scan.frame (r 4) - 8).toNat := by
    rw [thread, kept _ _ image.guard image.apart, ← Scan.callAddr, stack, pushBottom]
    have span := ctx.access.layout.read.1
    have guard := image.room
    rw [BitVec.toNat_add]
    change _ < ((child sp).toNat + 120) % 2 ^ 64
    omega
  obtain ⟨before, after, path, ret, last, back, rsp, bp, tg, segment, low, high, yes, saved, _⟩ :=
    PushOnly.returns_pushOnly (f := f) (fs := fs) access (push.1.after kept).1
      (image.next.after kept).1 room (by rw [stack, link]; decide) lo hi size
      (env.after kept).disabled
      (by
        intro j hj
        rw [ptr]
        exact (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj))
      (image.afterTables ctx.outside kept) bound
      (by rw [capacity]; exact ctx.fits) (by rw [capacity]; exact ctx.limit) valid
  rw [stack, link] at back
  rw [stack] at rsp
  rw [stack, pushBottom] at saved
  exact ⟨before, after, path, ret, last, back, rsp, bp, tg.trans thread, segment,
    low, high, yes, saved⟩

end BtcLean.Impl.ISA.X86.NewEngine
