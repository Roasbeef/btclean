import BtcLean.Impl.ISA.X86.EngineWitnessDispatchPublished
import BtcLean.Impl.ISA.X86.EngineWitnessSigObserve

/-!
  # The x86-64 terminal step with one verified item

  Checked claims:
  * The actual item length and capacity are both one.
  * The terminal cursor and last opcode advance the ordinal to five before DropN.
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


/-- The active one-byte stack has the plain engine flags and a single
live entry at the final opcode. -/
theorem TrueStep.dataWith {init : Nat → Word} {bits : Word}
    (state : TrueStep m i sig h s e f last init bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false) :
    PushData live m old (window 0) (window 2) acceptedPtr 1 1 1 0 last.mem := by
  obtain ⟨index, len, _, _, tap, _⟩ := state.controls.context
  obtain ⟨plain, witness⟩ := state.controls.fixed.plain
  refine ⟨⟨index, len, plain, witness, tap⟩, ?_,
    state.stack.1, state.stack.2, state.kept⟩
  rw [CleanOff, state.leave.memory, state.stored.2.2.2.2.2.2.2.2.2.2, StackPush.read]
  · have off : readLE e.mem (window 0 + 0) 4 = bits := state.origin.policy.2
    rw [off]
    exact clean
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The clear-flag engine also has one active item at the last opcode. -/
theorem TrueStep.data (state : TrueStep m i sig h s e f last) :
    PushData live m old (window 0) (window 2) acceptedPtr 1 1 1 0 last.mem :=
  state.dataWith (by decide)

/-- After the nil return Step tests the single item, advances the
operation index to five, and calls DropN at cursor 25. -/
theorem TrueStep.dropWith {init : Nat → Word} {bits : Word}
    (state : TrueStep m i sig h s e f last init bits)
    (engine : Allocated permissions live old (window 0) 440)
    (env : Setup permissions live old m)
    (images : Images permissions live old m)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    CheckedArrives permissions last (DropAt last.mem (child old) 0 (window 0) 0x6000 5) := by
  have run := state.leave
  have nil := run.pair.1.trans state.stored.2.2.2.2.2.2.2.2.1
  exact terminalDepthAt (d := 0) (ordinal := 4) ⟨run.pc, run.top, run.base, run.thread.1,
    run.thread.2, run.zero.1, run.zero.2, nil⟩ run.saved.2.2.2.2.2.2.2 state.controls.count.1
    state.controls.endAt.1 state.controls.endAt.2.1
    state.controls.endAt.2.2 state.stack.1.2.1 state.kept engine env images
    ctx (by decide)
    state.controls.context.2.2.2.2.2.1 state.controls.context.2.2.2.1

/-- The clear-flag handler reaches DropN at the final cursor. -/
theorem TrueStep.drop (state : TrueStep m i sig h s e f last)
    (engine : Allocated permissions live old (window 0) 440)
    (env : Setup permissions live old m)
    (images : Images permissions live old m)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) :
    CheckedArrives permissions last (DropAt last.mem (child old) 0 (window 0) 0x6000 5) :=
  state.dropWith engine env images ctx

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
