import BtcLean.Impl.ISA.RV64.VerifyKeyHashText
import BtcLean.Impl.ISA.RV64.EvalHashPreserve

/-!
  # RV64 Core reaches the linked SHA-256 constructor

  The interpreter clears the context on its own stack before
  calling the constructor. The stack and cursor remain live.

  Checked claims:
  * The constructor receives 104 writable zero bytes and a
    concrete return link. The original guard remains intact.
  * The selected key, both older items, unread script, digest
    vector and the six hash functions survive the stores.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (clearWords published retained)
open Eval.Payload.Sequence (protect protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept text)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}

/-- The constructor receives the cleared receiver at offset 1352
of the active interpreter frame. -/
def AtCtor (u v : State) : Prop :=
  CheckedTrace permissions u v ∧ v.pc = coreRV64Sha256CtorBase ∧
    v.regs 1 = coreRV64EvalScriptBase + 13000 ∧ v.regs 2 = child sp ∧
    v.regs 10 = child sp + 1352 ∧ v.regs 8 = v.regs 10 ∧ v.regs 20 = u.regs 20 ∧
    Eval.Dup.LoopRegs u.regs v.regs ∧ v.mem = clearWords u.mem (child sp) 13 ∧
    Scan.Framed u.mem v.mem (child sp + word 1352) 104 ∧
    (∀ i : Nat, i < 13 → readLE v.mem (child sp + word (1352 + i * 8)) 8 = 0) ∧
    Span permissions.writable (v.regs 10) 104 ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript v.mem ∧ HashText v.mem

/-- From the published digest and the restored hash images the
linked caller reaches the constructor with an empty context. -/
theorem Published.constructorEntry {u : State}
    (ready : Published t out back u array) (helpers : HashText u.mem) :
    ∃ v, AtCtor u v := by
  obtain ⟨_, pc, top, _, _, _, _, _, image, ex⟩ := ready
  obtain ⟨v, path, target, link, ptr, saved, slot, loop, mem⟩ :=
    Eval.Hash.constructorCall (r := u.regs) image ex
      (by rw [top]; exact writable (by decide) (by decide)) (by rw [top]; decide)
  rw [← pc] at path
  rw [top] at ptr saved mem
  refine ⟨v, path, target, link, (loop 2 (by decide)).trans top, ptr,
    saved.trans ptr.symm, slot, loop, mem, ?_, ?_, ?_, path.mapped image ex.2,
    helpers.after path⟩
  · rw [mem]
    exact Eval.Hash.clearWords_frame _ _ (by decide)
  · intro i hi
    rw [mem]
    exact Eval.Hash.clearWords_read (by decide) hi
  rw [ptr]
  exact writable (by decide) (by decide)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter and constructor share the same guard for
any supplied handler entry. -/
theorem BufferAt.canaryFrom {start : State → Prop} {u v : State}
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out start)
    (h : DigestInput hash signature key ptr address array fresh t)
    (ready : Published t out back u array) (ctor : AtCtor u v) :
    readLE v.mem 0xd04a98 8 = 0x6028 ∧ readLE v.mem 0x6028 8 = 0xc0ffee := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  obtain ⟨_, _, _, _, exit, _⟩ := h.frame
  obtain ⟨_, _, _, _, _, mem, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, clear, _⟩ := ctor
  obtain ⟨_, cell, _, _, _, value, _⟩ := exit.check
  rw [clear _ _ (away (by decide)), clear _ _ (away (by decide)), mem]
  exact ⟨(retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans cell,
    (retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans value⟩

/-- The interpreter's guard address and value are the constructor's
guard address and value at entry. -/
theorem BufferAt.canary {u v : State}
    (buffer : BufferAt sig hash signature key ptr address array fresh t call out)
    (ready : Published t out back u array) (ctor : AtCtor u v) :
    readLE v.mem 0xd04a98 8 = 0x6028 ∧ readLE v.mem 0x6028 8 = 0xc0ffee :=
  buffer.canaryFrom buffer.1.inputs ready ctor

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
