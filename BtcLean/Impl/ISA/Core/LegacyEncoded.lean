import BtcLean.Impl.ISA.Core.LegacyReadback
import BtcLean.Impl.ISA.Spend.LegacySigning

/-!
  # Legacy signing bytes from a Core checker

  The checker supplies the transaction address and the selected
  input number. The prevector passed to the signature hash supplies
  the processed script code. The reader encodes the projected body
  with the ordinary transaction codec and appends all four bytes of
  the hash type. It returns no bytes for the exceptional case.

  This is a functional read of the represented objects. A linked
  execution must separately justify its own field reads and writes.

  Checked claims:
  * Missing-output SINGLE needs no script-code assumption and gives one.
  * Ordinary modes yield the independent preimage when the script
    code's wire encoding already includes all separator processing.
  * The selected digest agrees with the legacy rule in both cases.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Readback

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Script.Sighash
open Spend.LegacySigning (modified)

/-- Read the checker and script-code objects and encode the body for
signing, returning no bytes for an invalid input or missing SINGLE output. -/
def signingBytes (m : Memory) (p obj : Word) (method : UInt32) : Option (List UInt8) :=
  let tx := body m (readLE m (p + 8) 8)
  let i := (readLE m (p + 20) 4).toNat
  if tx.inputs.val.length ≤ i ∨ (isSingle method ∧ tx.outputs.val.length ≤ i) then none
  else some (Codec.encode (modified tx i (script m obj) method) ++ Codec.encode method)

/-- Hash the serialized transaction and hash type, or give the legacy
constant one when there is no preimage. -/
def signingHash : Option (List UInt8) → Hash256
  | none => one
  | some bytes => digest bytes

variable {m : Memory} {p obj ptr stop amount : Word} {tx : Tx} {i : Nat}
  {method : UInt32} {code : Script}

/-- The transaction pointer and input number from the checker select
the reconstructed transaction and the original input index. -/
theorem readChecker (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body)
    (valid : i < tx.body.inputs.val.length) :
    body m (readLE m (p + 8) 8) = tx.body ∧ (readLE m (p + 20) 4).toNat = i := by
  rw [args.txPtr, args.index, readBody view limits, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := limits.inputs; omega)]
  exact ⟨rfl, rfl⟩

/-- With a valid input and no output at its index, SINGLE yields
no preimage and the constant one, regardless of the script-code object. -/
theorem singleMissing (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body)
    (valid : i < tx.body.inputs.val.length) (single : isSingle method)
    (missing : tx.body.outputs.val.length ≤ i) (obj : Word) :
    signingBytes m p obj method = none ∧ signingHash (signingBytes m p obj method) = one := by
  obtain ⟨read, index⟩ := readChecker args view limits valid
  simp only [signingBytes, read, index, single, missing, and_self, or_true, ↓reduceIte,
    signingHash]

/-- In each ordinary mode the readback produces exactly the independent
preimage when the processed script uses its ordinary wire encoding. -/
theorem encoded (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body)
    (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle method ∧ tx.body.outputs.val.length ≤ i))
    (storage : Storage m obj ptr code.code.val.length)
    (data : ScriptRange m ptr stop code.code.val)
    (same : serializeLegacyScriptCode code.code.val = Codec.encode code) :
    signingBytes m p obj method = some (legacyPreimage code.code.val tx.body i method) := by
  obtain ⟨read, index⟩ := readChecker args view limits valid
  simp only [signingBytes, read, index, Nat.not_le_of_lt valid, regular, or_self, ↓reduceIte,
    readScript storage data, Spend.LegacySigning.preimage valid regular same]

/-- The hash of the bytes read from a represented checker agrees with
the independent legacy signature hash, including exceptional SINGLE. -/
theorem hash_eq (args : CheckerFields m p transaction i amount)
    (view : BodyAt m tx.body) (limits : Spend.TxLimits tx.body)
    (valid : i < tx.body.inputs.val.length)
    (storage : Storage m obj ptr code.code.val.length)
    (data : ScriptRange m ptr stop code.code.val)
    (same : serializeLegacyScriptCode code.code.val = Codec.encode code) (method : UInt32) :
    signingHash (signingBytes m p obj method) = legacy code.code.val tx i method := by
  by_cases exceptional : isSingle method ∧ tx.body.outputs.val.length ≤ i
  · obtain ⟨single, missing⟩ := exceptional
    rw [(singleMissing args view limits valid single missing obj).1, signingHash,
      legacy_single_bug _ tx single missing]
  rw [encoded args view limits valid exceptional storage data same, signingHash,
    legacy_eq_digest _ tx valid (fun h => Nat.lt_of_not_ge fun miss => exceptional ⟨h, miss⟩)]

end BtcLean.Impl.ISA.Core.Legacy.Readback
