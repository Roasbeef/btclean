import BtcLean.Impl.ISA.X86.VerifyUnlockHashData
import BtcLean.Impl.ISA.X86.EvalHashState

/-!
  # Returning from the x86-64 SHA-256 constructor

  The interpreter receives its link at EvalScript+9555. The
  constructor writes the local object and one temporary guard
  slot below that link. Its return is an executed RET.

  Checked claims:
  * The checked call initializes the SHA state from the actual IV.
  * The frame and top-slot registers survive the return.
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

open Eval.Hash (initialized InitialAt)

/-- The constructor returns to the hash handler. The top slot
and the interpreter's register state remain available. -/
def Constructed (ctor back : State) : Prop :=
  (∃ before, CheckedTrace permissions ctor before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before back) ∧
  back.pc = coreAMD64EvalScriptBase + 9555 ∧ back.fsBase = 0x6000 ∧
    back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 3 = sp + 1488#64 ∧
    back.regs 12 = ctor.regs 12 ∧ back.regs 13 = ctor.regs 13 ∧
    back.directionFlag = false ∧
    back.mem = initialized ctor.mem (sp + 1488#64) (sp - 24) 0x6028 ∧
    InitialAt back.mem (sp + 1488#64)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor has the readable constants, writable workspace
and stack guard needed to execute through its return instruction. -/
theorem ShaCall.construct
    (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (size : hash.length = 20) : ∃ back, Constructed ctor back := by
  have step := h.path
  have ex := step.exec
  rw [step.pc] at ex
  have pc : ctor.pc = coreAMD64Sha256CtorBase + 0 := step.pc
  have run := Eval.Hash.returns_ctor (r := ctor.regs) (f := ctor.flags) (fs := ctor.fsBase)
    (ret := coreAMD64EvalScriptBase + 9555)
    h.text.shaCtor ex step.top step.arg (h.constants size).1 (readable (by decide)) h.write
    (writable (by decide) (by decide)) (readable (by decide)) step.read
    (readable (by rw [h.tls]; decide)) step.link step.user
    (separate (by decide) (by decide) (by decide))
    (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [← pc] at run
  obtain ⟨before, back, path, ret, endAt, link, tls, top, bp, saved, obj, slot, _, _, df,
    mem⟩ := run
  rw [h.tls] at mem
  refine ⟨back, ⟨before, path, ret, endAt⟩, link, tls.trans h.tls,
    top.trans (BitVec.sub_add_cancel ..), bp.trans step.regs.1, saved.trans step.saved,
    obj, slot, ?_, mem, ?_⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact step.direction
  rw [mem]
  exact Eval.Hash.initialAt ..

omit supplied in
/-- The constructor and its RET form a single checked trace. -/
theorem Constructed.trace (h : Constructed ctor back) : CheckedTrace permissions ctor back := by
  obtain ⟨⟨_, path, _, ret⟩, _⟩ := h
  exact path.tail ret

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
