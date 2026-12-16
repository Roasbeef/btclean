import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactWriter

/-!
  # Bounded x86-64 CompactSize invocations

  Checked claims:
  * The selected width fits the scratch slice.
  * The selected input count reaches the compact writer with its actual saved link.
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

variable {sp : Word}

/-- Every bounded count writes at most five bytes of the scratch slice. -/
theorem compactWidth (value : Word) : (compactSize value).toNat ≤ 5 := by
  unfold compactSize
  split_ifs <;> decide

/-- The input-count call will use this address for the nested SHA link. -/
def inputCountSP : Word := versionSP - 48

/-- The entered count writer has the actual encoded value, writer and scratch
slice. The stack base is the address of the nested SHA return word. -/
structure CompactEntry (sp link : Word) (n : Nat) (s : State) : Prop where
  /-- The entry PC identifies the measured writer. -/
  pc : s.pc = btcdAMD64WriteVarIntBufBase
  /-- The top of the stack holds a canonical return address. -/
  saved : readLE s.mem (s.regs 4) 8 = link ∧ link.toNat < 2 ^ 47
  /-- The thread and zero vector agree with the prior caller. -/
  caller : s.regs 4 = sp + 8 + 40 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The writer is the live dynamic interface and digest object. -/
  writer : s.regs 0 = writerPtr ∧ s.regs 3 = hashPtr
  /-- The first three width cases suffice for the actual value. -/
  count : s.regs 7 = word n ∧ n < 2 ^ 32
  /-- Both the current length and the capacity of the slice are eight. -/
  slice : s.regs 6 = buffer ∧ s.regs 8 = 8 ∧ s.regs 9 = 8
  /-- The frame and the nested writer both fit the original stack. -/
  room : 0x7000 + 80 ≤ sp.toNat ∧ sp.toNat + 96 ≤ serializerSP.toNat

/-- The entry saves and call are above the guard and below the end of the stack. -/
theorem CompactEntry.stack (entry : CompactEntry sp link n s) :
    UserSpan permissions.writable sp 96 :=
  writable (by have := entry.room.1; omega) (entry.room.2.trans (by decide))

/-- The first input count has the actual post-version caller and lies below 2^32. -/
theorem InputCountAt.entry (state : InputCountAt body method q t d) :
    CompactEntry inputCountSP (btcdAMD64TxEncodeBodyBase + 325) (inputCount body method) d := by
  obtain ⟨top, _, thread, _, lo, hi⟩ := state.call.caller
  exact ⟨state.call.pc, ⟨state.link, by decide⟩, ⟨top, thread, lo, hi⟩, state.call.writer,
    ⟨state.call.count, lt_of_le_of_lt state.bounds.2 (by decide)⟩,
    state.call.slice, by decide⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
