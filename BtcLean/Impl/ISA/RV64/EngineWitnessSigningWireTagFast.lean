import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagHeld

/-!
  # The RV64 fast method encoder entry

  Checked claims:
  * The actual saved size, returned pointer and interface words reach the checked call.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The fast encoder sees all seven inputs in their actual registers. -/
def FastArgs (r : Nat → Word) : Prop :=
  r 10 = tagPtr ∧ r 11 = 4 ∧ r 12 = 4 ∧ r 13 = btcdRV64LittleEndianITabBase ∧
  r 14 = btcdRV64ZeroBase ∧ r 15 = btcdRV64Uint32TypeBase ∧ r 16 = encoderSP + 60

/-- BinaryWrite reloads the actual size, byte order and method pair,
then calls the fast encoder with the measured slice. -/
theorem TagReady.fast (entry : TagReady baseMem method prior b) :
    ∃ s, CheckedTrace permissions b s ∧ TagHeld baseMem method prior s.mem ∧
      s.pc = btcdRV64BinaryFastBase ∧ s.regs 1 = btcdRV64BinaryWriteBase + 116 ∧
      s.regs 2 = tagSP ∧ s.regs 27 = 0x6000 ∧ FastArgs s.regs := by
  have code := entry.ready.pool.binaryWrite
  obtain ⟨s, run, pc, link, top, gor, ptr, len, cap, order, obj, typ, arg, mem⟩ :=
    wireTagFast code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (readable (by decide)) (writable (by decide) (by decide)) (by decide) entry.caller.1
  rw [← entry.pc] at run
  rw [entry.ptr] at mem
  have frame : Framed b.mem s.mem (tagSP + 200) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  obtain ⟨_, _, _, _, table, value, descriptor, data, _⟩ := entry.slots
  refine ⟨s, run, ⟨entry.ready.caller frame (by decide) (by decide),
    entry.support.stack frame (by decide) (by decide), entry.slots.keep frame (by decide)
      (by decide),
    entry.fresh, ?_, ?_⟩, pc, link, top, gor.trans entry.caller.2,
    ptr.trans entry.ptr, len.trans entry.saved, cap.trans entry.saved,
    order.trans table, obj.trans value, typ.trans descriptor, arg.trans data⟩
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)), entry.saved]
  rw [mem, readLE_store64]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
