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

/-- The selected constructor leaves the P2SH marker and witness
pointer clear for any original flag word. -/
theorem SigConstructor.plain {init : Nat → Word} (held : SigConstructor m init sig heap) :
    readLE heap (window 0 + 82) 1 = 0 ∧ readLE heap (window 0 + 392) 8 = 0 := by
  obtain ⟨_, ⟨_, _, _, _, success⟩, fields, _⟩ := held
  have bytes := (returnedFrame success).bytes
  have read : ∀ (off : Word) n, off.toNat + n ≤ 440 →
      LockApart (window 0) (window 0 + off) n →
      readLE heap (window 0 + off) n =
        readLE (completed m (window 0) (window 1) 0xc000 (word sig.length)
          (word sig.length) init (window 2) (window 3)) (window 0 + off) n :=
    fun off n fits away => (fields _ _ ⟨.inl ⟨off.toNat, fits, by simp [word]⟩, away⟩).trans
      (bytes.read off n fits)
  rw [read 82 1 (by decide) ?_, read 392 8 (by decide) ?_]
  · refine ⟨?_, completed_noWitness ..⟩
    simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
    exact stacksModel_marker (window 0) (window 1) (word sig.length) init (window 2) (window 3)
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact DisjointRead.atOffsets _ (by decide)

/-- The clear-flag constructor leaves the script hash marker clear. -/
theorem FromConstructor.unmarked (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 82) 1 = 0 :=
  (SigConstructor.plain (init := Split.regs i (Script.payToPubKeyHashScript h)) held).1

/-- The selected locking script has finished with the sole nil
item in slot zero, without P2SH, witness or clean-stack processing. -/
theorem SigStep.nilDataWith {init : Nat → Word} {bits : Word}
    (state : SigStep m i sig h s e f last init bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false) :
    PushData live m old (window 0) (window 2) 0 0 0 1 0 last.mem := by
  obtain ⟨index, len, _, _, tap, _⟩ := state.context
  obtain ⟨plain, witness⟩ := state.fixed.plain
  refine ⟨⟨index, len, plain, witness, tap⟩, ?_,
    state.stack.1, state.stack.2, state.kept⟩
  rw [CleanOff, state.leave.memory, state.stored.2.2.2.2.2.2.2.2.2.2, StackPush.read]
  · have off : readLE e.mem (window 0 + 0) 4 = bits := state.origin.policy.2
    rw [off]
    exact clean
  all_goals exact separate (by decide) (by decide) (by decide)

/-- With all flags clear Step sees the same nil stack item. -/
theorem SigStep.nilData (state : SigStep m i sig h s e f last) :
    PushData live m old (window 0) (window 2) 0 0 0 1 0 last.mem :=
  state.nilDataWith (by decide)

/-- After the nil return Step tests the single item, advances the
operation index to five, and calls DropN at cursor 25. -/
theorem SigStep.dropWith {init : Nat → Word} {bits : Word}
    (state : SigStep m i sig h s e f last init bits)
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

/-- The clear-flag return reaches DropN at the locking cursor. -/
theorem SigStep.drop (state : SigStep m i sig h s e f last)
    (engine : Allocated permissions live old (window 0) 440)
    (env : Setup permissions live old m)
    (images : Images permissions live old m)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    CheckedArrives permissions last (DropAt last.mem (child old) 0 (window 0) 0x6000 5) :=
  state.dropWith engine env images ctx

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
