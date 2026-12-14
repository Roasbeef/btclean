import BtcLean.Impl.ISA.RV64.EngineParseInput
import BtcLean.Impl.ISA.RV64.PushOnly

/-!
  # The RV64 constructor's push-only call

  The scan runs in a subrange of the parser's existing stack
  reservation. The constructor needs executable scan text and
  access to the first byte of each opcode record.

  Checked claims:
  * The push-only scanner and its nested tokenizer fit in the
    parser reservation, including both saved links.
  * The reached call on an intact script slice returns its exact
    push-only bit, preserving reads outside those two frames.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data cap : Word}
  {bytes : List UInt8}

/-- Additional executable text and readable opcode fields used to
check a P2SH unlocking script before either parser call. -/
def PushImage (p : Permissions) (live : Word → Prop) (m : Memory) (sp : Word) : Prop :=
  Loaded live sp m btcdRV64PushOnlyBase btcdRV64PushOnly
    (TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size) ∧
  ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op) 1

/-- The push-only frame begins 104 bytes below the constructor. -/
def pushStack (sp : Word) : Word := child sp + 120

/-- The nested tokenizer saves its link sixteen bytes into the
space reserved for the ordinary parser. -/
theorem pushBottom (sp : Word) : Next.frame (pushStack sp) = child sp + 16 := by
  rw [Next.frame, pushStack, BitVec.add_assoc]
  rfl

/-- The parser layout and the additional instruction and opcode
accesses supply all permissions for the push-only test. -/
theorem ParseInput.pushAccess (ctx : ParseInput p live m sp g data cap bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClear live sp) : PushOnly.Access p (pushStack sp) g data bytes := by
  have code := (free _ _ image.next.2.2.1 image.next.2.2.2).2.1
  have sep := (free _ _ push.1.2.2.1 push.1.2.2.2).2.1
  have layout := ctx.access.layout
  refine ⟨⟨layout.next, layout.read.field 120 120 (by decide),
    layout.write.field 120 120 (by decide), ?_, ?_, ?_, ?_, ?_, ctx.access.guard, ?_,
    ctx.access.barrier, ?_, ctx.access.lookup, push.2⟩, push.1.2.1,
    sep.storeField 120 120 (by decide)⟩
  · exact (Spend.rvSlot (off := 120) (n := 8) layout.read layout.aligned
      (by decide) (by decide) (by decide)).1
  · rw [pushBottom]
    exact Spend.rvSlot layout.write layout.aligned (by decide) (by decide) (by decide)
  · rw [pushBottom]
    exact Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide)
  · rw [Scan.Clear, pushBottom]
    exact code.storeField 16 224 (by decide)
  · rw [pushBottom]
    exact ctx.access.tables.field 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.guardFrame.storeField 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.flag.storeField 16 224 (by decide)

/-- The linked call receives the original unlocking script and
returns to the constructor with the independent push-only bit. -/
theorem ParseInput.runPushOnly {r : Nat → Word}
    (ctx : ParseInput p live m sp g data cap bytes) (image : ParserImage p live m sp g)
    (push : PushImage p live m sp) (free : StackClear live sp) (env : Setup p live sp m)
    (kept : Preserved live sp 296 m heap) (limit : bytes.length < 2 ^ 31)
    (link : r 1 = btcdRV64NewEngineBase + 582) (stack : r 2 = sp)
    (thread : r 27 = g) (ptr : r 10 = data) (size : r 11 = word bytes.length)
    (capacity : r 12 = cap) :
    Returns p ⟨btcdRV64PushOnlyBase, r, heap⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 582 ∧ t.regs 2 = sp ∧ t.regs 27 = g ∧
      t.regs 10 = (if Script.isPushOnly bytes then 1 else 0) ∧
      Framed heap t.mem (child sp + 16) 224 ∧ readLE t.mem sp 8 = readLE heap sp 8) := by
  have access := ctx.pushAccess image push free
  have ready : PushOnly.Access p (pushStack sp) (r 27) (r 10) bytes := by
    rwa [thread, ptr]
  have top : r 2 = pushStack sp + 104 := by
    rw [stack, pushStack, BitVec.add_assoc]
    exact (child_top sp).symm
  have room : (readLE heap (r 27 + 16) 8).toNat < (pushStack sp).toNat := by
    rw [thread, kept _ _ image.guard image.apart, pushStack, BitVec.toNat_add]
    have bound := ctx.access.layout.write.1
    have space := image.room
    change _ < ((child sp).toNat + 120) % 2 ^ 64
    omega
  have view : ∀ j (hj : j < bytes.length), heap (r 10 + word j) = bytes[j].toBitVec := by
    intro j hj
    rw [ptr]
    exact (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  obtain ⟨before, after, path, ret, last, ⟨back, _, rsp, tg, bit, _, saved, _⟩, incoming⟩ :=
    PushOnly.returns_preserving ready (push.1.after kept).1 (image.next.after kept).1 top size
      (by rw [link]; decide +kernel) room (env.after kept).disabled view
      (image.afterTables ctx.outside kept) limit (by rw [capacity]; exact ctx.fits)
      (by rw [capacity]; exact ctx.limit) ctx.valid
  rw [pushBottom] at saved
  exact ⟨before, after, path, ret, last, back.trans link, rsp.trans stack, tg.trans thread,
    bit, saved, by rwa [stack] at incoming⟩

end BtcLean.Impl.ISA.RV64.NewEngine
