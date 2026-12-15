import BtcLean.Impl.ISA.X86.EngineWitnessRemovalInputs
import BtcLean.Impl.ISA.X86.ExecuteRemovalPush

/-!
  # The actual program saved across the encoding call

  Checked claims:
  * removeSignature saves its incoming arguments and calls
    pushEncoding with the unchanged signature and capacity.
  * Both links, the current guard and the saved script stay live.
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

variable {x j l k : State}

/-- The encoder receives a link 64 bytes below removeSignature's. -/
def patternSP : Word := removalSP - 64

/-- The first nested call in removeSignature is the encoding of
the actual full signature that the script supplied. -/
structure PatternEntry (j l : State) : Prop where
  /-- The linked prologue and call ran. -/
  trace : CheckedTrace permissions j l
  /-- The current PC enters the exact encoder. -/
  pc : l.pc = btcdAMD64PushEncodingBase
  /-- The incoming input, length and capacity are unchanged. -/
  args : l.regs 0 = j.regs 7 ∧ l.regs 3 = j.regs 6 ∧ l.regs 1 = j.regs 8
  /-- The call keeps the thread and pushes a new link. -/
  stack : l.regs 4 = patternSP ∧ l.regs 5 = patternSP + 56 ∧ l.regs 14 = 0x6000 ∧
    l.fsBase = j.fsBase ∧ l.regs 46 = 0 ∧ l.regs 47 = 0
  /-- All writes are the actual saved words and the link. -/
  mem : l.mem = storeLE 8 (savedProgram j.mem patternSP j.regs)
    patternSP (btcdAMD64RemoveSignatureBase + 48)

/-- The 104-byte caller area covers all six writes in the call. -/
theorem PatternEntry.frame (h : PatternEntry j l) :
    Framed j.mem l.mem patternSP 104 := by
  intro a n gap
  have link : DisjointRead patternSP 8 a n := gap.storeField 0 8 (by decide)
  erw [h.mem, link.read_store, savedProgram, (gap.storeField 72 8 (by decide)).read_store,
    (gap.storeField 80 8 (by decide)).read_store, (gap.storeField 88 8 (by decide)).read_store,
    (gap.storeField 96 8 (by decide)).read_store, (gap.storeField 56 8 (by decide)).read_store]

/-- The guard and all older links outside the caller frame survive.
The intervening +69 link sits between the BP and slice saves. -/
theorem PatternEntry.saved (start : PatternEntry j l) (call : RemovalEntry r x j)
    (reads : RemovalInputs out j h signature) :
    readLE l.mem patternSP 8 = btcdAMD64RemoveSignatureBase + 48 ∧
    readLE l.mem (patternSP + 56) 8 = removalSP + 160 ∧
    readLE l.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69 ∧
    SliceAt l.mem (patternSP + 72) 0x9000 25 25 ∧
    readLE l.mem (patternSP + 96) 8 = j.regs 7 ∧
    readLE l.mem (0x6000 + 16) 8 = 0x7000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (start.frame _ _
    (separate (by decide) (by decide) (by decide))).trans call.guard⟩
  case refine_4 =>
    change readLE l.mem (patternSP + 72) 8 = 0x9000 ∧ readLE l.mem (patternSP + 80) 8 = 25 ∧
      readLE l.mem (patternSP + 88) 8 = 25
    rw [start.mem]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [savedProgram, DisjointRead.read_store, readLE_store64, reads.program.1,
        reads.program.2.1, reads.program.2.2, and_self]
  all_goals
    rw [start.mem]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [savedProgram, DisjointRead.read_store, readLE_store64, call.link, call.call.stack.2.1]

/-- The actual removal entry reaches the encoder with three unchanged
slice arguments. No result of the encoder is assumed. -/
theorem RemovalEntry.pattern (invoke : RemovalEntry r x j) : ∃ l, PatternEntry j l := by
  have base := invoke.code 4 rfl
  obtain ⟨l, trace, pc, ptr, len, cap, sp, bp, thread, seg, zero, upper, mem⟩ :=
    enterPattern (sp := patternSP) base.1 base.2.1 (writable (by decide) (by decide))
      (by rw [invoke.thread.1]; exact readable (by decide))
      (by rw [invoke.thread.1, invoke.guard]; decide) invoke.call.pc invoke.call.stack.1
  exact ⟨l, trace, pc, ⟨ptr, len, cap⟩,
    ⟨sp, bp, thread.trans invoke.thread.1, seg, zero.trans invoke.thread.2.2.1,
      upper.trans invoke.thread.2.2.2⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
