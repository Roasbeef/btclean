import BtcLean.Impl.ISA.X86.EngineWitnessStripState
import BtcLean.Impl.ISA.X86.NextSuccessAccess

/-!
  # Access to the tokenizer and the selected opcode

  Checked claims:
  * At a live cursor every read, write and fetch required by Next
    is permitted, including the 20-byte direct push.
  * At exhaustion the linked entry and return remain accessible.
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

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8} {pos : Nat}

/-- The lookup table grants the eight-byte width read for each opcode. -/
theorem StripView.lookup (view : StripView ptr code m) (op : UInt8) :
    Next.LookupAccess permissions ptr code.length op := by
  refine ⟨readable (by decide), readable (by decide), view.read, readable ?_⟩
  have bound := op.toBitVec.isLt
  rw [record, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth_of_le (by decide), show (32 : Word).toNat = 32 from rfl,
    show (24 : Word).toNat = 24 from rfl]
  have whereAt : btcdAMD64OpcodesBase.toNat ≤ 0x4000000 := by decide
  omega

/-- The script and lookup tables lie outside each mutable stack slot. -/
theorem StripView.stack (view : StripView ptr code m) (off : Nat) (hk : off + 8 ≤ 352)
    (sep : DisjointRead (Next.frame stripSP + word off) 8 stripTok 88) :
    StackSlot (Next.frame stripSP + word off) stripTok ptr btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier code.length :=
  ⟨sep, view.apart.field off 8 hk,
    DisjointRead.storeField (separate (by decide) (by decide) (by decide) :
      DisjointRead (Next.frame stripSP) 352 btcdAMD64Barrier 4) off 8 hk⟩

/-- Every call has an accessible frame, receiver, guard and executable. -/
theorem StripAt.entry (call : StripAt ptr code pos s) : Next.EntryAccess permissions s.regs := by
  obtain ⟨sp, _, g, _⟩ := call.caller
  constructor
  · exact call.view.tokenizer.2.1
  · rw [g]; exact readable (by decide)
  · rw [sp]; exact writable (by decide) (by decide)
  · rw [sp]; exact readable (by decide)
  · rw [sp]; exact readable (by decide)
  rw [call.receiver]
  exact readable (by decide)

/-- A live cursor supplies the full checked token reader's premises. -/
theorem StripAt.access (call : StripAt ptr code pos s) (lt : pos < code.length) :
    Next.PushAccess permissions s.regs s.mem ptr code pos 25 lt := by
  obtain ⟨sp, _, g, lo, hi⟩ := call.caller
  have bound := call.view.size.2
  refine ⟨bound.trans_lt (by decide), bound, by decide, call.entry, call.view.lookup _,
    ?_, ?_, ?_, readable (by decide), call.view.tokenizer.1, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lo, hi⟩
  · rw [call.receiver]; exact writable (by decide) (by decide)
  · rw [sp]; exact writable (by decide) (by decide)
  · rw [sp]; exact ⟨writable (by decide) (by decide), readable (by decide)⟩
  · rw [g, call.view.guard, sp]; decide
  · rw [sp, call.link]; decide
  · rw [call.receiver, sp]; exact separate (by decide) (by decide) (by decide)
  · rw [call.receiver]; exact call.input
  · rw [sp, call.receiver]
    exact call.view.stack 104 (by decide) (separate (by decide) (by decide) (by decide))
  · rw [sp, call.receiver]
    exact call.view.stack 120 (by decide) (separate (by decide) (by decide) (by decide))
  · rw [sp, call.receiver]
    exact call.view.stack 72 (by decide) (separate (by decide) (by decide) (by decide))
  · rw [call.receiver]; exact call.view.apart.field 200 88 (by decide)
  · rw [call.receiver]; exact separate (by decide) (by decide) (by decide)
  · rw [sp]; exact separate (by decide) (by decide +kernel) (by decide +kernel)
  · rw [call.receiver]; exact separate (by decide) (by decide +kernel) (by decide +kernel)
  · rw [sp]; exact separate (by decide) (by decide +kernel) (by decide +kernel)
  rw [sp]
  exact separate (by decide) (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
