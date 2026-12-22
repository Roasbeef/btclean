import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierKey
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # Two modeled RV64 parser replies

  The primitive bodies remain external. Each answer uses the byte slice
  supplied at the reached call, including an empty signature prefix.

  Checked claims:
  * The measured key slice alone determines the key response for all flag words.
  * The key and signature calls receive the independent SEC1 and lax
    DER decisions on their respective arguments.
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

/-- The service may use the entire stack below the value parser down
to the caller's guard. -/
def parseScratch : Nat := encodingSP.toNat - 0x7000

/-- The service spills the incoming pointer and may clobber any byte
in its private stack. -/
def parseEffect (scratch : Memory) (t : State) : Memory :=
  fun x => if (x - 0x7000).toNat < parseScratch then scratch x
    else storeLE 8 t.mem (t.regs 2 + 8) (t.regs 10) x

/-- A successful parse returns one and a failed parse returns zero. -/
def parseBit (accepted : Bool) : Word := if accepted then 1 else 0

/-- The target and link select a primitive whose result is computed
from the pointer and length in x10 and x11. -/
def parseReply (scratch : Memory) (t : State) : Option State :=
  let bytes := ShaReply.argument t.mem (t.regs 10) (t.regs 11)
  let answer := fun ok => some (resume t (parseBit ok) (parseEffect scratch t))
  if t.pc = btcdRV64ECDSAPubKeyParsesBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252 ∧ t.regs 2 = encodingSP ∧
      0 < (t.regs 11).toNat ∧ (t.regs 11).toNat ≤ 520 then
    answer (keyParses bytes)
  else if t.pc = btcdRV64ECDSASignatureParsesBase ∧
      t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270 ∧ t.regs 2 = encodingSP ∧
      (t.regs 11).toNat < 520 then
    answer (signatureParses bytes)
  else none

/-- The incoming key slice gives the SEC1 decision on the second
unlocking push, for any service scratch. -/
theorem KeyParserEntry.answerWith
    (pc : out.pc = btcdRV64ECDSAPubKeyParsesBase)
    (link : out.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 252)
    (stack : out.regs 2 = encodingSP)
    (size : out.regs 11 = word key.data.length)
    (input : ∀ j (hj : j < key.data.length),
      out.mem (out.regs 10 + word j) = key.data[j].toBitVec)
    (positive : 0 < key.data.length) (limit : key.data.length ≤ 520)
    (scratch : Memory) :
    parseReply scratch out =
      some (resume out (parseBit (keyParses key.data)) (parseEffect scratch out)) := by
  have len : (out.regs 11).toNat = key.data.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [parseReply, ShaReply.reads size (by omega) input]
  exact ite_eq_left ⟨pc, link, stack,
    len.symm ▸ positive, len.symm ▸ limit⟩

/-- The original key-parser entry produces this same computed response. -/
theorem KeyParserEntry.answer
    (entry : KeyParserEntry m body i sig h signature key a s t u out method)
    (scratch : Memory) :
    parseReply scratch out =
      some (resume out (parseBit (keyParses key.data)) (parseEffect scratch out)) :=
  KeyParserEntry.answerWith entry.path.pc entry.path.link entry.path.held.stack
    entry.keyBytes.1 entry.keyBytes.2.2.1 entry.keyBytes.2.2.2.1 entry.keyBytes.2.2.2.2 scratch

/-- The signature call returns the lax DER decision on the measured
prefix, independently of every byte beyond its length. -/
theorem signatureAnswer {bytes : List UInt8}
    (pc : t.pc = btcdRV64ECDSASignatureParsesBase)
    (link : t.regs 1 = btcdRV64ParseBaseSigAndPubkeyBase + 270)
    (top : t.regs 2 = encodingSP)
    (limit : bytes.length < 520) (len : t.regs 11 = word bytes.length)
    (input : ∀ j (hj : j < bytes.length), t.mem (t.regs 10 + word j) = bytes[j].toBitVec)
    (scratch : Memory) :
    parseReply scratch t =
      some (resume t (parseBit (signatureParses bytes)) (parseEffect scratch t)) := by
  have n : (t.regs 11).toNat = bytes.length := by
    rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have other : t.pc ≠ btcdRV64ECDSAPubKeyParsesBase := by rw [pc]; decide
  simp only [parseReply, ShaReply.reads len (by omega) input]
  rw [ite_eq_right (fun h => other h.1), ite_eq_left ⟨pc, link, top, n.symm ▸ limit⟩]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
