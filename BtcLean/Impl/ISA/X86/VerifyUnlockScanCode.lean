import BtcLean.Impl.ISA.X86.VerifyUnlockInputSelected
import BtcLean.Impl.ISA.Spend.KeyHashTokens

/-!
  # The selected P2PKH script uses inline storage

  Both possible scripts start with OP_DUP. Its byte differs from
  the low byte of the script object's fixed address.

  Checked claims:
  * The code lives inline, with an exact four-byte or 25-byte length
    read at offset 28 and an initial complete separator-free parse.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

private theorem lowByte (m : Memory) (p : Word) :
    (readLE m p 8).truncate 8 = m p := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp (disch := omega)

/-- The stored length is exactly the length of the processed P2PKH
program. The first byte rules out a pointer back to the object. -/
theorem InputSource.inlineCode (h : InputSource body i coin hash signature m) :
    let code := Spend.keyHashCode hash signature
    readLE m (scriptCode + 28) 4 = word code.length ∧
      (code.length = 4 ∨ code.length = 25) ∧ Spend.SeparatorFree code 0 := by
  intro code
  have lengths : code.length = 4 ∨ code.length = 25 := by
    rw [show code = Spend.keyHashCode hash signature from rfl, Spend.keyHashCode_length h.size]
    split <;> simp
  refine ⟨?_, lengths, Spend.keyHashCode_tokens h.size⟩
  rcases h.storage with inline | ⟨_, ptr⟩
  · exact inline.1
  have head : m scriptCode = (0x76 : BitVec 8) := by
    have yes : 0 < code.length := by omega
    have given : m scriptCode = code[0].toBitVec := by
      have p := h.script.contents 0 yes
      rw [show scriptCode + word 0 = scriptCode by decide] at p
      exact p
    rw [given]
    simp only [code, Spend.keyHashCode]
    split <;> rfl
  have neq := lowByte m scriptCode
  rw [ptr, head] at neq
  exact absurd neq (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
