import BtcLean.Impl.ISA.RV64.ExecuteRecordError

/-!
  # The fourteen local fields on RV64 signature parse success

  Checked claims:
  * The linked stores write the engine, both signature headers, key,
    script and hash method into the parser's local record.
  * The record does not overlap either surrounding caller link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The parser fills its local base verifier from the original argument
words, the shortened length and the three words of a script slice. -/
def recordFields (m : Memory) (sp : Word) (args : Nat → Word) (script size room method : Word) :
    Memory :=
  let m := storeLE 8 m (sp + 64) (args 16)
  let m := storeLE 8 m (sp + 120) (args 10)
  let m := storeLE 8 m (sp + 128) (args 11)
  let m := storeLE 8 m (sp + 136) (args 12)
  let m := storeLE 8 m (sp + 96) (args 13)
  let m := storeLE 8 m (sp + 104) (args 14 + -1)
  let m := storeLE 8 m (sp + 112) (args 15)
  let m := storeLE 8 m (sp + 144) script
  let m := storeLE 8 m (sp + 152) size
  let m := storeLE 8 m (sp + 160) room
  let m := storeLE 4 m (sp + 168) method
  let m := storeLE 8 m (sp + 72) (args 13)
  let m := storeLE 8 m (sp + 80) (args 14)
  storeLE 8 m (sp + 88) (args 15)

/-- The record for the P2PKH locking script of the fixed witness. -/
def recordStore (m : Memory) (sp : Word) (args : Nat → Word) (method : Word) : Memory :=
  recordFields m sp args 0x9000 25 25 method

private theorem field {width : Nat} {off x : Word}
    (fit : (off - 64).toNat + width ≤ 112) (before : Framed m heap (sp + 64) 112) :
    Framed m (storeLE width heap (sp + off) x) (sp + 64) 112 := by
  rw [show sp + off = sp + 64 + (off - 64) by
    rw [BitVec.add_assoc, BitVec.add_comm 64, BitVec.sub_add_cancel]]
  exact Framed.write fit before

/-- Writing every success field changes only the local 112-byte record. -/
theorem recordFields_framed (m : Memory) (sp : Word) (args : Nat → Word)
    (script size room method : Word) :
    Framed m (recordFields m sp args script size room method) (sp + 64) 112 := by
  unfold recordFields
  iterate 14 apply field (by decide)
  exact fun _ _ _ => rfl

/-- The same for the fixed script. -/
theorem recordStore_framed (m : Memory) (sp : Word) (args : Nat → Word) (method : Word) :
    Framed m (recordStore m sp args method) (sp + 64) 112 :=
  recordFields_framed m sp args 0x9000 25 25 method

/-- Each field except the final method is an eight-byte word.
The final field is a four-byte store of the hash-type argument. -/
theorem recordFields_words (m : Memory) (sp : Word) (args : Nat → Word)
    (script size room method : Word) :
    let heap := recordFields m sp args script size room method
    readLE heap (sp + 64) 8 = args 16 ∧ readLE heap (sp + 72) 8 = args 13 ∧
    readLE heap (sp + 80) 8 = args 14 ∧ readLE heap (sp + 88) 8 = args 15 ∧
    readLE heap (sp + 96) 8 = args 13 ∧ readLE heap (sp + 104) 8 = args 14 + -1 ∧
    readLE heap (sp + 112) 8 = args 15 ∧ readLE heap (sp + 120) 8 = args 10 ∧
    readLE heap (sp + 128) 8 = args 11 ∧ readLE heap (sp + 136) 8 = args 12 ∧
    readLE heap (sp + 144) 8 = script ∧ readLE heap (sp + 152) 8 = size ∧
    readLE heap (sp + 160) 8 = room ∧
    (readLE heap (sp + 168) 4).truncate 32 = method.truncate 32 := by
  simp (disch := decide) only [recordFields, DisjointRead.read_field, Scan.read_eight,
    readLE_store32, and_self]

/-- The fields for the fixed script. -/
theorem recordStore_words (m : Memory) (sp : Word) (args : Nat → Word) (method : Word) :
    let heap := recordStore m sp args method
    readLE heap (sp + 64) 8 = args 16 ∧ readLE heap (sp + 72) 8 = args 13 ∧
    readLE heap (sp + 80) 8 = args 14 ∧ readLE heap (sp + 88) 8 = args 15 ∧
    readLE heap (sp + 96) 8 = args 13 ∧ readLE heap (sp + 104) 8 = args 14 + -1 ∧
    readLE heap (sp + 112) 8 = args 15 ∧ readLE heap (sp + 120) 8 = args 10 ∧
    readLE heap (sp + 128) 8 = args 11 ∧ readLE heap (sp + 136) 8 = args 12 ∧
    readLE heap (sp + 144) 8 = 0x9000 ∧ readLE heap (sp + 152) 8 = 25 ∧
    readLE heap (sp + 160) 8 = 25 ∧
    (readLE heap (sp + 168) 4).truncate 32 = method.truncate 32 :=
  recordFields_words m sp args 0x9000 25 25 method

end BtcLean.Impl.ISA.RV64.Execute
