import BtcLean.Impl.ISA.X86.EngineWitnessReady
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierStored

/-!
  # The x86-64 single false stack before the depth test

  Checked claims:
  * The script marker remains clear on the original constructor.
  * The empty result and both original caller links accompany
    the checked Step reentry after the final opcode.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


open RV64.NewEngine (txCopy tokenizer tokenFields)

/-- The original input length does not affect the P2SH marker in
the plain, unmarked constructor model. -/
theorem FromConstructor.unmarked (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 82) 1 = 0 := by
  rw [held.engine 82 1 (by decide) ?_]
  · simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    exact stacksModel_marker (window 0) (window 1) (word sig.length)
      (Split.regs i (Script.payToPubKeyHashScript h)) (window 2) (window 3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DisjointRead.atOffsets _ (by decide)

/-- The selected locking script has finished with the sole nil
item in slot zero, without P2SH, witness or clean-stack processing. -/
theorem SigStep.nilData (state : SigStep m i sig h s e f last) :
    PushData live m old (window 0) (window 2) 0 0 0 1 0 last.mem := by
  obtain ⟨index, len, _, _, tap, _⟩ := state.context
  obtain ⟨witness, off, _⟩ := state.fixed.legacy
  refine ⟨⟨index, len, state.fixed.unmarked, witness, tap⟩, ?_,
    state.stack.1, state.stack.2, state.kept⟩
  rw [CleanOff, off]
  decide

/-- After the nil return Step tests the single item, advances the
operation index to five, and calls DropN at cursor 25. -/
theorem SigStep.drop (state : SigStep m i sig h s e f last)
    (engine : Allocated permissions live old (window 0) 440)
    (env : Setup permissions live old m)
    (images : Images permissions live old m)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    CheckedArrives permissions last (DropAt last.mem (child old) 0 (window 0) 0x6000 5) := by
  have run := state.leave
  have nil := run.pair.1.trans state.stored.2.2.2.2.2.2.2.2.1
  exact terminalDepthAt (d := 0) (ordinal := 4) ⟨run.pc, run.top, run.base, run.thread.1,
    run.thread.2, run.zero.1, run.zero.2, nil⟩ run.saved.2.2.2.2.2.2.2 state.count.1
    state.endAt.1 state.endAt.2.1 state.endAt.2.2 state.stack.1.2.1 state.kept engine env images
    ctx (by decide) state.context.2.2.2.2.2.1 state.context.2.2.2.1

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
