import BtcLean.Impl.ISA.X86.EngineWitnessPatternOrigin

/-!
  # The measured operands at the signature copy

  Checked claims:
  * The reached call can read the original scriptSig payload and
    write that many bytes immediately after the actual header.
  * The mapped routine and its pushed return address are retained.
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

/-- The live operands, permissions and measured bytes for the linked move. -/
structure PatternSource (bytes : List UInt8) (dest : State) : Prop where
  /-- The live link names the first instruction after the call. -/
  link : readLE dest.mem patternAllocSP 8 = btcdAMD64PushEncodingBase + 325
  /-- The callee can read its return address. -/
  slot : UserSpan permissions.readable patternAllocSP 8
  /-- R14 still denotes the caller's goroutine. -/
  thread : dest.regs 14 = 0x6000
  /-- The requested byte count is exactly the signature length. -/
  count : (dest.regs 1).toNat = bytes.length
  /-- The entire source can be read. -/
  read : UserSpan permissions.readable (dest.regs 3) (dest.regs 1).toNat
  /-- The entire destination fits in the newly allocated buffer. -/
  write : UserSpan permissions.writable (dest.regs 0) (dest.regs 1).toNat
  /-- The marker and length bytes already match the independent encoding. -/
  header : ∀ i (hi : i < (signatureHeader bytes).length),
    dest.mem (patternPtr + word i) = (signatureHeader bytes)[i].toBitVec
  /-- Every source byte comes from the selected signature. -/
  source : ∀ i (hi : i < bytes.length), dest.mem (dest.regs 3 + word i) = bytes[i].toBitVec
  /-- The linked runtime and remaining helpers are present at the call. -/
  code : PatternCode dest.mem

/-- The checked writes and allocator preserve the actual operands,
the installed runtime and the +325 link at the reached call. -/
theorem PatternMove.source (move : PatternMove signature j o dest)
    (request : PatternAllocation signature l k) (saved : PatternSaved signature j k)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) (fill : PatternHeader signature g o)
    (origin : Span (bufferKeep patternAllocSP patternPtr) (j.regs 7) signature.data.length ∧
      DisjointRead patternAllocSP 88 (j.regs 7) signature.data.length) :
    PatternSource signature.data dest := by
  have limit := saved.source.2.2.2.2
  have count : (dest.regs 1).toNat = signature.data.length := by
    rw [move.args.2.2, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, readable (by decide), ?_, count, ?_, ?_, ?_, ?_, fill.code.after ?_⟩
  · rw [move.mem, readLE_store64]
  · exact move.stack.2.2.1.trans (fill.state.2.2.2.2.2.2.2.1.trans
      (answer.caller.2.2.2.1.trans request.stack.2.2.1))
  · rw [count, move.args.2.1]
    exact saved.source.2.1
  · rw [count, move.args.1]
    exact answer.fresh.2.1.field _ _
      (by rw [(request.size limit).1, signaturePush limit, List.length_append])
  · intro i hi
    have small : i < 3 := by
      rw [signatureHeader_length limit] at hi
      split_ifs at hi <;> omega
    exact (move.frame.byte (separate (by decide) (by decide) (by decide)) small).trans
      (fill.bytes i hi)
  · intro i hi
    rw [move.args.2.1]
    exact (move.frame.byte origin.2 hi).trans
      (((fill.keep request answer limit) _ (origin.1.2 i hi)).trans (saved.source.2.2.1 i hi))
  exact fun _ _ held gap => move.frame _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
