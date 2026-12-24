import BtcLean.Impl.Btcd.RiscV.Instruction
import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.Spend.DerFailure
import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Script.Interpreter.Signature
import BtcLean.Script.Spend.Reconcile

/-!
  # The answers of the btcd signature parser

  Before btcd checks a signature, it takes the hash type off the signature,
  checks the encodings under the script flags and parses the key and the
  signature. This module states the answers for all inputs. They do not depend
  on the target.

  Checked claims:
  * In the flag word, bit 6 is DERSIG, and the bits of the policy checks are
    clear.
  * The first broken DER rule decides the encoding check of the Script
    interpreter.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The consensus flags as btcd loads them into a register. -/
def flagWord (flags : Script.Flags) : Word := (btcdFlagWord flags).zeroExtend 64

/-- Bit 6 is DERSIG. The bits of the policy checks are clear. -/
theorem flagWord_bits (flags : Script.Flags) :
    (flagWord flags &&& 64 != 0) = flags.derSig ∧ flagWord flags &&& 128 = 0 ∧
      flagWord flags &&& 2048 = 0 ∧ flagWord flags &&& 32768 = 0 := by
  cases flags
  decide +revert +kernel

/-- The same bits as a bit test reads them. -/
theorem flagWord_tests (flags : Script.Flags) :
    (flagWord flags).getLsbD 6 = flags.derSig ∧ (flagWord flags).getLsbD 7 = false ∧
      (flagWord flags).getLsbD 11 = false ∧ (flagWord flags).getLsbD 15 = false := by
  cases flags
  decide +revert +kernel

/-- The word has only 32 bits. -/
theorem flagWord_loaded (flags : Script.Flags) :
    ((flagWord flags).truncate 32).zeroExtend 64 = flagWord flags := by
  cases flags
  decide +revert +kernel

/-- The policy bit that forbids OP_CODESEPARATOR in legacy scripts is clear. -/
theorem flagWord_separator (flags : Script.Flags) : flagWord flags &&& 1048576 = 0 := by
  cases flags
  decide +revert +kernel

/-- The first broken DER rule of a signature, when DERSIG applies. -/
def derFault (flags : Script.Flags) (sig : List UInt8) : Option DerFailure :=
  if flags.derSig then DerFailure.classify sig else none

/-- The first broken rule decides the encoding check of the Script
interpreter. -/
theorem derFault_answer {flags : Script.Flags} {sig : List UInt8} (ne : sig ≠ []) :
    Script.Interpreter.checkSignatureEncoding flags sig =
      if derFault flags sig = none then .ok () else .error .sigDer := by
  have valid := DerFailure.classify_none_iff sig
  have filled : sig.isEmpty = false := by simpa using ne
  unfold Script.Interpreter.checkSignatureEncoding derFault
  rw [Script.isValidSignatureEncoding_eq_der]
  cases flags.derSig <;> cases kind : Secp256k1.Der.isValidSignatureEncoding sig <;>
    simp_all

/-- What the parser makes of a signature and a key. -/
inductive Parsed where
  /-- The signature breaks a DER rule, and the script fails. -/
  | encoding (failure : DerFailure)
  /-- The key or the signature does not parse, and the check is false. -/
  | malformed
  /-- Both parse, and the check goes on. -/
  | ready

/-- The result of the parser. -/
def parsed (flags : Script.Flags) (sig key : List UInt8) : Parsed :=
  match derFault flags sig with
  | some failure => .encoding failure
  | none => if keyParses key && signatureParses sig.dropLast then .ready else .malformed

end BtcLean.Impl.ISA.Spend
