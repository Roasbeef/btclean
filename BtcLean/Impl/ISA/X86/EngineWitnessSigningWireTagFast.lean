import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagHeld

/-!
  # The x86-64 binary writer calls the fast encoder

  Checked claims:
  * The measured four-byte slice and two saved interfaces reach the linked fast encoder.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- Seven argument words identify the selected slice, receiver,
uint32 type and the signing method copied by the original callback. -/
def FastArgs (r : Nat → Word) : Prop :=
  r 0 = tagPtr ∧ r 3 = 4 ∧ r 1 = 4 ∧ r 7 = btcdAMD64LittleEndianITabBase ∧
  r 6 = btcdAMD64ZeroBase ∧ r 8 = btcdAMD64Uint32TypeBase ∧ r 9 = encodeSP + 60

/-- The writer saves the fresh pointer and calls the fast encoder
using both measured bounds and the original two interfaces. -/
theorem TagReady.fast (space : TxCopy.Buffers permissions body)
    (entry : TagReady origin (hashAccess space.outputs.grant) method prior b) :
    let access := hashAccess space.outputs.grant
    ∃ s, CheckedTrace access b s ∧ TagHeld origin access method prior s.mem ∧
      s.pc = btcdAMD64BinaryFastBase ∧
      readLE s.mem (tagSP - 8) 8 = btcdAMD64BinaryWriteBase + 177 ∧
      s.regs 4 = tagSP - 8 ∧ s.regs 5 = tagSP + 200 ∧ s.regs 14 = 0x6000 ∧
      s.fsBase = b.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ FastArgs s.regs := by
  have prev := wirePrior space
  have img := wireLoaded space entry.data.pool.binaryWrite
  obtain ⟨sp, base, gor, low, high⟩ := entry.caller
  obtain ⟨_, s, call, pc, top, bp, thread, fs, lo, hi, ptr, len, cap, order, obj,
      typ, addr, mem⟩ :=
    wireTagFast (p := hashAccess space.outputs.grant) (r := b.regs) (f := b.flags)
      (fs := b.fsBase) img.1 img.2.1 (cloneRead prev (by decide))
      (wireWritable prev (by decide) (by decide)) (wireWritable prev (by decide) (by decide)) sp
  rw [← entry.pc] at call
  have saved : Framed b.mem (storeLE 8 b.mem (tagSP + 192) (b.regs 0)) (tagSP + 192) 8 :=
    fun _ _ gap => gap.read_store _ _
  have held : TagHeld origin (hashAccess space.outputs.grant) method prior
      (storeLE 8 b.mem (tagSP + 192) (b.regs 0)) :=
    ⟨entry.data.stack saved (by decide) (by decide), entry.upper.keep saved (by decide),
      entry.fresh, entry.slots.keep saved (by decide), (saved _ _
        (separate (by decide) (by decide) (by decide))).trans entry.saved,
      (readLE_store64 ..).trans entry.ptr⟩
  have push : Framed (storeLE 8 b.mem (tagSP + 192) (b.regs 0)) s.mem (tagSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  obtain ⟨_, _, _, _, tab, recv, desc, arg, _⟩ := entry.slots
  refine ⟨s, call, held.stack push (by decide) (by decide), pc, ?_, top, bp.trans base,
    thread.trans gor, fs, lo.trans low, hi.trans high, ptr.trans entry.ptr, len.trans entry.saved,
    cap.trans entry.saved, order.trans tab, obj.trans recv, typ.trans desc, addr.trans arg⟩
  rw [mem, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
