import BtcLean.Impl.ISA.X86.VerifyUnlockShaReturn

/-!
  # The constructor and SHA-256 caller frame on x86-64

  The constructor saves its guard at sp−24. The following CALL
  reuses the return slot at sp−8. These two writes and the SHA
  context are separate from the caller's live stack and script.

  Checked claims:
  * Construction preserves the active stack and selected key.
  * The subsequent link store preserves the same caller reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {array fresh : Word} {last ctor back : State}

variable {heap : Memory}

/-- Caller reads outside the context and the local guard and link survive. -/
def ShaFrame (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (sp + 1488#64) 104 a n → DisjointRead (sp - 24) 24 a n →
    readLE heap a n = readLE m a n

/-- The guard save uses the low eight bytes of the temporary region. -/
theorem Constructed.frame (h : Constructed ctor back) : ShaFrame ctor.mem back.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := h
  rw [mem]
  intro a n ctx temp
  apply Eval.Hash.initializedRead ctx
  simpa using temp.storeField 0 8 (by decide)

/-- The new CALL writes the high eight bytes of the temporary region. -/
theorem ShaFrame.push (h : ShaFrame m heap) (link : Word) :
    ShaFrame m (Btcd.RiscV.storeLE 8 heap (sp - 8) link) := by
  intro a n ctx temp
  have gap : DisjointRead (sp - 8) 8 a n := temp.storeField 16 8 (by decide)
  exact (gap.read_store _ _).trans (h _ _ ctx temp)

/-- A read outside the local writes still observes the original byte. -/
theorem ShaFrame.byte (h : ShaFrame m heap) {a : Word} {n i : Nat}
    (ctx : DisjointRead (sp + 1488#64) 104 a n)
    (temp : DisjointRead (sp - 24) 24 a n) (hi : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := h _ _ (ctx.field i 1 hi) (temp.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate, word] using congrArg (BitVec.truncate 8) eq

/-- The live stack header and linked payloads are preserved. -/
theorem ShaFrame.stack (h : ShaFrame m heap)
    (before : MainStack permissions live m sp array count items) :
    MainStack permissions live heap sp array count items := by
  have ctx : DisjointRead (sp + 1488#64) 104 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have temp : DisjointRead (sp - 24) 24 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  apply before.after (before.header.after fun i hi =>
    h _ _ (ctx.field i 8 hi) (temp.field i 8 hi))
  intro a n gap
  exact h _ _ (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- R13 still selects the copied key, held in a readable allocation. -/
theorem ShaCall.input
    (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (keep : ShaFrame ctor.mem back.mem) (slot : back.regs 13 = ctor.regs 13) :
    ShaInput permissions sp (reader 20) fresh key back := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, space, _⟩ := h.prior
  exact (keep.stack h.stack).shaInput (slot.trans h.top) (held (by decide)) space

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
