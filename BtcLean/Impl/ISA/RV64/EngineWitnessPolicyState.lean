import BtcLean.Impl.ISA.RV64.EngineWitnessPolicyFrame

/-!
  # The live RV64 value-parser state across both encoding tests

  Checked claims:
  * Each helper returns nil when the masks it tests are clear.
  * The reached first method has the value parser's seven actual spills.
  * Both helper calls preserve the links, guard, method and saved slices.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The live argument slots of the value parser retain both headers,
the saved hash type, the receiver and both outer links. -/
def EncodingSaved (t : State) (heap : Memory) (method : UInt8) : Prop :=
  readLE heap (encodingSP + 0) 8 = t.regs 1 ∧
  readLE heap (encodingSP + 80) 8 = readLE t.mem (encodingSP + 80) 8 ∧
  readLE heap (encodingSP + 88) 8 = t.regs 10 ∧
  readLE heap (encodingSP + 96) 8 = t.regs 11 ∧
  readLE heap (encodingSP + 104) 8 = t.regs 12 ∧
  readLE heap (encodingSP + 112) 8 = t.regs 13 ∧
  readLE heap (encodingSP + 48) 8 = t.regs 14 + -1 ∧
  readLE heap (encodingSP + 128) 8 = t.regs 15 ∧
  readLE heap (encodingSP + 136) 8 = t.regs 16 ∧
  (readLE heap (encodingSP + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32

/-- The same caller slots, flag word and thread guard persist
across both checked helpers and their intervening linked calls. -/
structure EncodingState (t u : State) (method : UInt8) (bits : Word := 0) : Prop where
  /-- The method returns to the parser's stack pointer. -/
  stack : u.regs 2 = encodingSP
  /-- The original goroutine is still selected. -/
  thread : u.regs 27 = 0x6000
  /-- The guard word is the one installed by the caller. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- The engine retains the incoming flag word. -/
  flags : readLE u.mem (window 0 + 0) 4 = bits
  /-- The parser still has both slices and the actual hash type. -/
  saved : EncodingSaved t u.mem method
  /-- The selected transaction, scripts and helper images remain in memory. -/
  kept : Core.Heap.Preserved live old 296 t.mem u.mem

/-- The reached signature check starts with the seven live slots
written by the value parser and the hash type loaded from the signature. -/
theorem EncodingEntry.state
    (entry : EncodingEntry m body i sig h signature key a s t u method) :
    EncodingState t u method := by
  obtain ⟨ra, caller, k, n, c, x, y, z, vm⟩ := entry.call.saved
  refine ⟨entry.call.stack, entry.call.thread.trans entry.parser.path.regs.2, ?_, ?_,
    ⟨ra, caller, k, n, c, x, y, z, vm, entry.saved⟩, encodingKept entry.call⟩
  · exact (entry.call.frame _ _ (separate (by decide) (by decide) (by decide))).trans
      entry.parser.guard
  rw [← entry.receiver.1]
  exact entry.receiver.2

/-- A helper call or a pure reload step keeps the same argument
slots and guard when it respects the two spill locations. -/
theorem EncodingState.afterWith {bits : Word}
    (held : EncodingState t u method bits)
    (top : v.regs 2 = encodingSP) (thread : v.regs 27 = u.regs 27)
    (frame : PolicyFrame u.mem v.mem) : EncodingState t v method bits := by
  refine ⟨top, thread.trans held.thread, ?_, ?_, ?_, held.kept.trans frame.kept⟩
  · exact (frame.1 _ _ (separate (by decide) (by decide) (by decide))).trans held.guard
  · exact (frame.1 _ _ (separate (by decide) (by decide) (by decide))).trans held.flags
  obtain ⟨outside, link⟩ := frame
  unfold Framed at outside
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [EncodingSaved, link, outside]
  exact held.saved

/-- The same frame preserves the original zero word and live parser slots. -/
theorem EncodingState.after (held : EncodingState t u method)
    (top : v.regs 2 = encodingSP) (thread : v.regs 27 = u.regs 27)
    (frame : PolicyFrame u.mem v.mem) : EncodingState t v method :=
  held.afterWith top thread frame

/-- Either checked method consumes its own call, reads the tested bits
from the supplied engine, and returns preserving the live parser state. -/
theorem EncodingState.checkWith {base bits : Word} {bytes : Array (BitVec 8)}
    (held : EncodingState t u method bits)
    (site : PolicySite base bytes) (pc : u.pc = base)
    (code : Loaded live old u.mem base bytes (TextAccess permissions base bytes.size))
    (engine : u.regs 10 = window 0) (skip : PolicySkip base bits)
    (even : u.regs 1 &&& ~~~1 = u.regs 1) :
    ∃ v, CheckedPolicy u v ∧ EncodingState t v method bits := by
  obtain ⟨v, run⟩ := checkedPolicyWith site pc code held.stack held.thread held.guard
    engine
    (by rw [engine]; exact held.flags) skip even
  exact ⟨v, run, held.afterWith run.2.2.1 run.2.2.2.1 run.frame⟩

/-- The zero receiver word suffices for both encoding methods to return nil. -/
theorem EncodingState.check {base : Word} {bytes : Array (BitVec 8)}
    (held : EncodingState t u method)
    (site : PolicySite base bytes) (pc : u.pc = base)
    (code : Loaded live old u.mem base bytes (TextAccess permissions base bytes.size))
    (engine : u.regs 10 = window 0) (even : u.regs 1 &&& ~~~1 = u.regs 1) :
    ∃ v, CheckedPolicy u v ∧ EncodingState t v method :=
  held.checkWith site pc code engine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ even

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
