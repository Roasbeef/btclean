import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdEffects
import BtcLean.Impl.ISA.X86.EvalRipemdConstructor

/-!
  # The RIPEMD-160 constructor RET on x86-64

  The stack canary is saved below the return link, while the
  receiver and SHA input lie above it in the interpreter frame.

  Checked claims:
  * The constructor returns to EvalScript+9631 with the IV and zero count.
  * The saved SHA-256 digest, script and both buffer addresses survive.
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
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

/-- The handler resumes at the caller of the linked constructor
with its initial state and SHA digest in separate ranges. -/
structure RipemdReady (key : List UInt8) (ripemd back : State) : Prop where
  /-- The last checked step of the constructor executes RET. -/
  ret : ∃ before, CheckedTrace permissions ripemd before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before back
  /-- The instruction pointer is the actual pushed link. -/
  pc : back.pc = coreAMD64EvalScriptBase + 9631
  /-- The stack pointer and frame have been restored. -/
  regs : back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.fsBase = 0x6000
  /-- The script register and the clear direction flag survive. -/
  saved : back.regs 12 = ripemd.regs 12 ∧ back.directionFlag = false
  /-- The caller retains both digest addresses. -/
  buffers : back.regs 13 = reader 20 ∧ back.regs 14 = sp + 1712#64
  /-- The caller retains the RIPEMD workspace in RBX. -/
  receiver : back.regs 3 = sp + 1280#64
  /-- The object is initialized for the common Write operation. -/
  init : Core.Ripemd.Initial back.mem (back.regs 3)
  /-- The intermediate buffer still contains the SHA-256 digest of the key. -/
  digest : DigestAt back.mem (back.regs 14) key
  /-- Only the guard slot and receiver have been written. -/
  mem : back.mem = Eval.Hash.ripemdInit ripemd.mem (sp + 1280#64) (sp - 24) 0x6028

/-- The actual constructor uses its mapped IV and returns the
initialized receiver without overwriting the SHA digest. -/
theorem RipemdAt.construct (h : RipemdAt key call done ripemd)
    (iv : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV ripemd.mem) :
    ∃ back, RipemdReady key ripemd back := by
  obtain ⟨top, _, clear, link, value, user, _⟩ := h.entry
  have write := h.access.2
  have tls := h.regs.1
  have code := h.code
  have ex := h.exec
  rw [h.pc] at code ex
  rw [top] at link value
  rw [h.receiver] at write
  have run := Eval.Hash.returns_ripemd (r := ripemd.regs) (f := ripemd.flags)
    (fs := ripemd.fsBase) code ex top h.receiver iv (readable (by decide))
    write (writable (by decide) (by decide)) (readable (by decide)) link
    (readable (by rw [tls]; decide)) value user
    (separate (by decide) (by decide) (by decide))
    (by rw [tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [← show ripemd.pc = coreAMD64Ripemd160CtorBase + 0 from h.pc] at run
  obtain ⟨before, b, path, ret, step, pc, fs, rsp, bp, obj, script, buf, mid, df, mem⟩ := run
  rw [tls] at mem
  have receiver := obj.trans (h.obj.trans h.receiver)
  refine ⟨b, ⟨before, path, ret, step⟩, pc, ⟨rsp.trans (BitVec.sub_add_cancel ..),
    bp.trans h.regs.2.1, fs.trans tls⟩, ⟨script, ?_⟩,
    ⟨buf.trans h.saved.1, mid.trans h.saved.2⟩, receiver, ?_, ?_, mem⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  · rw [mem, receiver]
    exact Eval.Hash.ripemdInitial ..
  rw [mid, mem]
  refine DigestAt.after ?_ Eval.Hash.ripemdFrame ?_
  · apply h.digest.after (base := sp - 24) (n := 8) (fun _ _ gap => gap.read_store _ _)
    rw [h.saved.2]
    exact separate (by decide) (by decide) (by decide)
  rw [h.saved.2]
  exact separate (by decide) (by decide) (by decide)

/-- Both constructor writes lie within the RIPEMD frame. -/
theorem RipemdReady.effects (h : RipemdReady key ripemd back) :
    RipemdEffects ripemd.mem back.mem := by
  intro a n low ctx _
  have gap : DisjointRead (sp - 24) 8 a n := low.storeField 4080 8 (by decide)
  rw [h.mem, Eval.Hash.ripemdFrame _ _ ctx, gap.read_store]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
