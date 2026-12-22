import BtcLean.Impl.ISA.RV64.EngineWitnessProofHandler
import BtcLean.Impl.ISA.RV64.ExecuteProofObject

/-!
  # RV64 CHECKSIG issues the true-item allocation

  Checked claims:
  * Only a checked nonzero result reaches this one-byte allocation request.
  * The actual type and link identify a one-byte, pointer-free array.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The linked true allocation uses the handler's real saved values. -/
structure TrueRequest (signature : Script.Token) (y u : State) : Prop where
  /-- The two linked branches expose the reloaded arguments. -/
  trace : ∃ t, CheckedTrace permissions y t ∧ t.regs 11 = word signature.data.length ∧
    t.regs 16 = window 0 ∧ CheckedTrace permissions t u
  /-- The call requests one byte at the reached link. -/
  call : ObjectCall permissions checkSigSP 0x6000 (btcdRV64OpcodeCheckSigBase + 2184)
    btcdRV64TrueTypeBase btcdRV64TrueType 1 u
  /-- The actual descriptor is the one-element array of the pinned byte type. -/
  typed : TrueInfo u.mem btcdRV64TrueTypeBase btcdRV64ByteTypeBase
  /-- The goroutine still holds its original guard. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- Neither the argument loads nor this call write memory. -/
  mem : u.mem = y.mem

/-- The handler reloads the original engine and takes both nonzero
branches before calling the allocator with the true descriptor. -/
theorem ProofHandler.requestWith {bits : Word}
    (entered : ProofHandler a y signature true bits)
    (code : CheckSigCode a.mem) (loaded : EqualCode a.mem) :
    ∃ u, TrueRequest signature y u := by
  have image := code.handler.after entered.outer.kept
  have methods := loaded.after entered.outer.kept
  obtain ⟨t, run, next, top, thread, len, engine, same⟩ :=
    proofBranch (r := y.regs) image.1 image.2.1 entered.bit
      (by rw [entered.caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [entered.caller.1]; exact ⟨by decide, readable (by decide)⟩)
  rw [← entered.pc] at run
  rw [entered.caller.1, entered.saved.1] at engine
  rw [entered.caller.1, entered.saved.2] at len
  obtain ⟨u, more, target, link, stack, g, arg, mem⟩ :=
    proofObject (r := t.regs) (m := t.mem) (same.symm ▸ image.1) image.2.1
      (same.symm ▸ methods.allocateJump.1) methods.allocateJump.2.1
  rw [← next] at more
  have eq := mem.trans same
  have data : EqualCode u.mem := eq.symm ▸ methods
  have info := TrueInfo.rv64 data.truth.1 data.byte.1
  refine ⟨u, ⟨t, run, len, engine, more⟩, ⟨target, link, stack.trans (top.trans entered.caller.1),
    g.trans (thread.trans entered.caller.2), arg, data.allocate.1, data.allocate.2.1,
    data.truth.1, data.truth.2.1, ?_⟩, info, ?_, eq⟩
  · rw [arg, info.size]
    rfl
  rw [eq]
  exact proofGuard entered.outer.kept code.guard

/-- The clear-flag handler requests the same fresh byte. -/
theorem ProofHandler.request (entered : ProofHandler a y signature true)
    (code : CheckSigCode a.mem) (loaded : EqualCode a.mem) :
    ∃ u, TrueRequest signature y u :=
  entered.requestWith code loaded

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
