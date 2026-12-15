import BtcLean.Impl.ISA.X86.EngineWitnessPatternSource

/-!
  # The runtime copy of the signature into its encoded pattern

  Checked claims:
  * The modeled memmove reads the reached source and writes just
    the payload after the header, returning through the actual link.
  * Together with the earlier stores this gives the exact Script push.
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

/-- The move uses the measured source and count from the linked call.
The runtime leaf needs no spill area above or below its return address. -/
def patternMoveReply (dest : State) : Option State :=
  if dest.pc = btcdAMD64MemmoveBase ∧ dest.regs 4 = patternAllocSP ∧
      readLE dest.mem (dest.regs 4) 8 = btcdAMD64PushEncodingBase + 325 ∧
      dest.regs 14 = 0x6000 ∧ (dest.regs 1).toNat ≤ 520 then
    some (resume dest 0xdead
      (LegacyBuffer.move dest.mem (dest.regs 0) (dest.regs 3) (dest.regs 1)))
  else none

/-- The explicit move returns to the measured caller. Its frame
protects all memory outside the requested destination. -/
structure PatternCopy (bytes : List UInt8) (dest z1 : State) : Prop where
  /-- Both actual operands and the link are accessible. -/
  input : PatternSource bytes dest
  /-- The actual callee bytes are loaded and executable. -/
  code : Loaded live old dest.mem btcdAMD64MemmoveBase btcdAMD64Memmove
    (UserSpan permissions.executable btcdAMD64MemmoveBase btcdAMD64Memmove.size)
  /-- The modeled runtime copy answers this request. -/
  reply : patternMoveReply dest = some z1
  /-- The pushed link supplies the resumption PC. -/
  pc : z1.pc = btcdAMD64PushEncodingBase + 325
  /-- The Go ABI restores the caller registers and keeps its TLS. -/
  caller : z1.regs 4 = patternAllocSP + 8 ∧ z1.regs 5 = dest.regs 5 ∧
    z1.regs 14 = dest.regs 14 ∧ z1.fsBase = dest.fsBase ∧
    z1.regs 46 = dest.regs 46 ∧ z1.regs 47 = dest.regs 47
  /-- The move writes only the payload. -/
  frame : Framed dest.mem z1.mem (dest.regs 0) bytes.length
  /-- The header and payload now encode the entire signature. -/
  output : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    z1.mem (patternPtr + word i) = (Script.pushEncoding bytes)[i].toBitVec

/-- Copying exactly the measured byte count from the live unlocking
script appends it to the header written by the encoder. -/
theorem PatternMove.copy (move : PatternMove signature j o dest)
    (input : PatternSource signature.data dest)
    (limit : signature.data.length ≤ 520) :
    ∃ z1, PatternCopy signature.data dest z1 := by
  have link : readLE dest.mem (dest.regs 4) 8 = btcdAMD64PushEncodingBase + 325 := by
    rw [move.stack.1, input.link]
  refine ⟨resume dest 0xdead
      (LegacyBuffer.move dest.mem (dest.regs 0) (dest.regs 3) (dest.regs 1)),
    input, input.code.code 0 rfl, ?_, link, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · exact ite_eq_left ⟨move.pc, move.stack.1, link, input.thread, input.count.trans_le limit⟩
  · exact congrArg (· + 8) move.stack.1
  · exact input.count ▸ LegacyBuffer.move_frame dest.mem (dest.regs 0)
      (dest.regs 3) (dest.regs 1)
  have small := signatureTotal limit
  rw [signaturePush limit, List.length_append] at small
  rw [signaturePush limit]
  simp only [resume, move.args.1]
  exact LegacyBuffer.move_append input.header input.source input.count (by omega)

/-- The move cannot touch any byte outside the reserved pattern. -/
theorem PatternCopy.bounded (copy : PatternCopy signature.data dest z1)
    (move : PatternMove signature j o dest) (limit : signature.data.length ≤ 520) :
    Framed dest.mem z1.mem patternPtr 523 := by
  have small := signatureTotal limit
  rw [signaturePush limit, List.length_append] at small
  have frame := copy.frame
  rw [move.args.1] at frame
  exact fun a n gap => frame _ _ (gap.storeField _ _ small)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
