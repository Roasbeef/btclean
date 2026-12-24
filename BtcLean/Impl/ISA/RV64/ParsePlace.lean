import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The permissions of the RV64 signature parser

  Before btcd checks a signature, it takes the hash type off the signature,
  checks the encodings and builds a verifier. This module lists the linked
  code and data of these routines and the facts that do not depend on the
  memory. It also gives the flag word of btcd.

  Checked claims:
  * In the flag word, bit 6 is DERSIG, and the bits of the policy checks are
    clear.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- All linked code of the parser, and the entries of its two external
calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding),
    (btcdRV64CheckPubKeyEncodingBase, btcdRV64CheckPubKeyEncoding),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT),
    (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey),
    (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier),
    (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier),
    (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses),
    (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses)]

/-- The data that the parser reads: the descriptor of a script error and the
two words of the error that reports a failed parse. -/
def data : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64ErrECDSAParseBase, btcdRV64ErrECDSAParse)]

/-- The consensus flags as btcd loads them into a register. -/
def flagWord (flags : Script.Flags) : Word := (Spend.btcdFlagWord flags).zeroExtend 64

/-- Bit 6 is DERSIG. The bits of the policy checks are clear. -/
theorem flagWord_bits (flags : Script.Flags) :
    (flagWord flags &&& 64 != 0) = flags.derSig ∧ flagWord flags &&& 128 = 0 ∧
      flagWord flags &&& 2048 = 0 ∧ flagWord flags &&& 32768 = 0 := by
  cases flags
  decide +revert +kernel

/-- The facts of a routine that do not depend on the memory. -/
structure Place (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) : Prop where
  /-- The frame, the goroutine and the engine are aligned. -/
  aligned : a.sp.toNat % 8 = 0 ∧ (thread + 16).toNat % 8 = 0 ∧ vm.toNat % 8 = 0
  /-- The stack area is available. -/
  held : a.Held p H
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

end BtcLean.Impl.ISA.RV64.SigParse
