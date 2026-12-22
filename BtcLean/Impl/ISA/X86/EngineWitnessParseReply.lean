import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierKey

/-!
  # The x86-64 scriptcrypto parsing boundary

  Checked claims:
  * The measured key slice alone determines the key response for all flag words.
  * Two distinct bounded calls select the SEC1 or lax DER check.
  * The reply reads the incoming bytes, spills the data pointer and
    allows arbitrary lower stack contents. The two primitive bodies
    remain explicit service boundaries.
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

/-- The reply spills the operand pointer in the incoming argument area
and permits arbitrary scratch below the caller's pushed link. -/
def parseEffect (scratch : Memory) (t : State) : Memory :=
  clobber (storeLE 8 t.mem (t.regs 4 + 8) (t.regs 0)) scratch (t.regs 4)

/-- A successful parse returns one and a failed parse returns zero. -/
def parseBit (accepted : Bool) : Word := if accepted then 1 else 0

/-- The two linked calls use the same ABI but different primitive checks.
Both operate on the actual inbound slice in memory. An empty signature
prefix is legal at this boundary. -/
def parseReply (scratch : Memory) (t : State) : Option State :=
  let link := readLE t.mem (t.regs 4) 8
  let bytes := ShaReply.argument t.mem (t.regs 0) (t.regs 3)
  let answer := fun ok => some (resume t (parseBit ok) (parseEffect scratch t))
  if t.pc = btcdAMD64ECDSAPubKeyParsesBase ∧
      link = btcdAMD64ParseBaseSigAndPubkeyBase + 331 ∧
      0 < (t.regs 3).toNat ∧ (t.regs 3).toNat ≤ 520 then
    answer (keyParses bytes)
  else if t.pc = btcdAMD64ECDSASignatureParsesBase ∧
      link = btcdAMD64ParseBaseSigAndPubkeyBase + 358 ∧ (t.regs 3).toNat < 520 then
    answer (signatureParses bytes)
  else none

variable {scratch : Memory} {method : UInt8} {body : TxBody}

/-- The selected key call satisfies the reply guard. Every measured
argument byte comes from the original second unlocking push. -/
theorem KeyParserEntry.answerWith
    (pc : result.pc = btcdAMD64ECDSAPubKeyParsesBase)
    (link : readLE result.mem (result.regs 4) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 331)
    (size : result.regs 3 = word key.data.length)
    (input : ∀ j (hj : j < key.data.length),
      result.mem (result.regs 0 + word j) = key.data[j].toBitVec)
    (positive : 0 < key.data.length) (limit : key.data.length ≤ 520)
    (scratch : Memory) :
    parseReply scratch result =
      some (resume result (parseBit (keyParses key.data)) (parseEffect scratch result)) := by
  have len : (result.regs 3).toNat = key.data.length := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [parseReply, ShaReply.reads size (by omega) input]
  exact ite_eq_left ⟨pc, link,
    len.symm ▸ positive, len.symm ▸ limit⟩

/-- The original key-parser entry produces this same computed response. -/
theorem KeyParserEntry.answer
    (entry : KeyParserEntry m body i sig h signature key s v out t result method)
    (scratch : Memory) :
    parseReply scratch result =
      some (resume result (parseBit (keyParses key.data)) (parseEffect scratch result)) :=
  KeyParserEntry.answerWith entry.path.pc (by rw [entry.path.stack, entry.path.link])
    entry.keyBytes.1 entry.keyBytes.2.2.1 entry.keyBytes.2.2.2.1 entry.keyBytes.2.2.2.2 scratch

/-- The signature call consumes exactly the reduced slice, without
including the separately saved hash-type byte. -/
theorem signatureAnswer {bytes : List UInt8}
    (pc : t.pc = btcdAMD64ECDSASignatureParsesBase)
    (link : readLE t.mem (t.regs 4) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 358)
    (limit : bytes.length < 520) (len : t.regs 3 = word bytes.length)
    (input : ∀ j (hj : j < bytes.length), t.mem (t.regs 0 + word j) = bytes[j].toBitVec)
    (scratch : Memory) :
    parseReply scratch t =
      some (resume t (parseBit (signatureParses bytes)) (parseEffect scratch t)) := by
  have n : (t.regs 3).toNat = bytes.length := by
    rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have other : t.pc ≠ btcdAMD64ECDSAPubKeyParsesBase := by rw [pc]; decide
  simp only [parseReply, ShaReply.reads len (by omega) input]
  rw [ite_eq_right (fun h => other h.1), ite_eq_left ⟨pc, link, n.symm ▸ limit⟩]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
