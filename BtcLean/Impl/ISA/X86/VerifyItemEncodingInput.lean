import BtcLean.Impl.ISA.X86.EvalStrictPredicate
import BtcLean.Impl.ISA.X86.EvalConsensusRejected
import BtcLean.Impl.ISA.X86.EvalConsensusCall
import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingKey
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagEncoding
import BtcLean.Impl.ISA.X86.VerifyItemBuildInput
import BtcLean.Impl.ISA.Core.StackItemsBackedFrame

/-!
  # The x86-64 CHECKSIG call under consensus flags with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The caller supplies the measured vector and status register.
  * The live stack gives the signature bytes independently of either flag branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- The complete caller inputs at the signature check after script deletion. -/
structure ItemEncodingInput (flags : Script.Flags) (signature key : List UInt8)
    (array ptr address : Word) (s : State) : Prop where
  /-- The reached caller prepares the signature check. -/
  pc : s.pc = coreAMD64EvalCheckSigBase + 648
  /-- The caller has restored its temporary stack space. -/
  frame : s.regs 4 = helperSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- RBP holds the signature vector. -/
  sig : s.regs 5 = array
  /-- R13 carries the actual Core consensus flags. -/
  mask : s.regs 13 = argument flags
  /-- R14 points to the caller's Script error. -/
  status : s.regs 14 = registers 9
  /-- Both original operands occupy the caller's stack. -/
  stack : ItemStack permissions live s.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The signature fits a stack push. -/
  limit : signature.length ≤ 520
  /-- CHECKSIG is loaded. -/
  check : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig s.mem
  /-- The encoding helper is loaded. -/
  helper : Mapped coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding s.mem
  /-- The strict encoding predicate is loaded. -/
  strict : Mapped coreAMD64IsValidSignatureEncodingBase coreAMD64IsValidSignatureEncoding s.mem

/-- A nonempty first payload is readable at the actual address
in the first slot, disjoint from the complete helper frame. -/
theorem ItemEncodingInput.bytes (h : ItemEncodingInput flags signature key array ptr address s)
    (nonempty : signature ≠ []) :
    signature ≠ [] ∧ Eval.Strict.Bytes permissions s.mem ptr signature ∧
      DisjointRead findSP 192 ptr signature.length ∧ readLE s.mem array 8 = ptr ∧
      readLE s.mem (array + 8) 8 = ptr + word signature.length := by
  obtain ⟨contents, owned, _⟩ := h.stack.storage
  have sig := owned.head (List.length_pos_iff.mpr nonempty)
  have item : Core.Output.Holds s.mem array ptr (ptr + word signature.length) signature := by
    simpa [word] using contents 0 (by simp)
  exact ⟨nonempty, ⟨sig.1.2.1, item.2⟩,
    (sig.apart (Core.StackItems.prior _ (held (by decide)))).flip, item.1.1, item.1.2.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
