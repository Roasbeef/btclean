import BtcLean.Impl.ISA.X86.VerifyUnlockPopDelete

/-!
  # The one-byte popstack delete returns to the interpreter

  The checked tail jump uses the caller's saved link directly.
  The released allocation is the one obtained by the matching arm.

  Checked claims:
  * `BooleanResult.pop` returns at +12725 with the main stack in RBX.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t : State}

/-- The complete checked helper execution and the concrete response
release the comparison byte after a match. -/
structure BooleanRelease (signature key : List UInt8) (array ptr address : Word)
    (t back : State) : Prop where
  /-- The released allocation is separate from the surviving payloads. -/
  fresh : DataAllocation (releaseLive array [(ptr, signature), (address, key)])
    permissions (payload 2) 1
  /-- The actual mapped delete receives the original helper's link. -/
  via : ∃ pop req, BooleanPop t pop ∧ BooleanDelete array pop req ∧
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete req.mem ∧
    UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size ∧
    respond req = some back ∧ GetOp.Resumes live req back ∧ back.mem = req.mem
  /-- The return goes directly to the interpreter. -/
  pc : back.pc = coreAMD64EvalScriptBase + 12725
  /-- The main vector survives in RBX. -/
  stack : back.regs 3 = sp + 1984#64
  /-- The interpreter stack and script registers survive. -/
  regs : Eval.Live sp (registers 6) back.regs
  /-- The thread base is unchanged. -/
  tls : back.fsBase = 0x6000
  /-- The response resumes with forward string direction. -/
  direction : back.directionFlag = false

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On equality the reached popstack helper tail-calls the concrete delete
responder, which returns directly to the interpreter after the CALL. -/
theorem BooleanResult.pop
    (h : BooleanResult hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (same : Hash160.hash160 key = hash) :
    ∃ back, BooleanRelease signature key array ptr address t back := by
  obtain ⟨pop, call⟩ := h.invokePop handler size same
  obtain ⟨req, jump⟩ := call.tailCall h same
  obtain ⟨_, placed⟩ := h.via
  obtain ⟨_, _, del, _⟩ := handler.loaded size h.reads
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have abi := VerifyWitness.resume_abi live req 0
  have keep := abi.2.2.2.1
  refine ⟨VerifyWitness.resume req 0, placed.start.fresh same,
    ⟨pop, req, call, jump, Eval.preserve (call.trace.trans jump.trace) del ex, ex,
      deleteAt jump.pc, abi, rfl⟩, jump.entry.2.2.2.2.1, (keep 3 (by decide)).trans jump.stack,
    ⟨?_, (keep 5 (by decide)).trans jump.bp, (keep 12 (by decide)).trans jump.script⟩,
    jump.tls, (VerifyWitness.resume_direction ..).1⟩
  rw [abi.2.1, jump.entry.1]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
