import BtcLean.Impl.ISA.RV64.ExecuteVerifierCopy

/-!
  # The RV64 verifier constructor's local slots

  Checked claims:
  * The first thirteen register fields are saved as doublewords,
    the last as a word, all inside the local 112-byte range.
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

/-- The constructor saves every register field to its upper local record. -/
def saveVerifier (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 176) (r 10)
  let m := storeLE 8 m (sp + 184) (r 11)
  let m := storeLE 8 m (sp + 192) (r 12)
  let m := storeLE 8 m (sp + 200) (r 13)
  let m := storeLE 8 m (sp + 208) (r 14)
  let m := storeLE 8 m (sp + 216) (r 15)
  let m := storeLE 8 m (sp + 224) (r 16)
  let m := storeLE 8 m (sp + 232) (r 17)
  let m := storeLE 8 m (sp + 240) (r 8)
  let m := storeLE 8 m (sp + 248) (r 9)
  let m := storeLE 8 m (sp + 256) (r 18)
  let m := storeLE 8 m (sp + 264) (r 19)
  let m := storeLE 8 m (sp + 272) (r 20)
  storeLE 4 m (sp + 280) (r 21)

private theorem field {width : Nat} {off x : Word}
    (fit : (off - 176).toNat + width ≤ 112) (before : Framed m heap (sp + 176) 112) :
    Framed m (storeLE width heap (sp + off) x) (sp + 176) 112 := by
  rw [show sp + off = sp + 176 + (off - 176) by
    rw [BitVec.add_assoc, BitVec.add_comm 176, BitVec.sub_add_cancel]]
  exact Framed.write fit before

/-- The entire spill sequence leaves all other reads unchanged. -/
theorem saveVerifier_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (saveVerifier m sp r) (sp + 176) 112 := by
  unfold saveVerifier
  iterate 14 apply field (by decide)
  exact fun _ _ _ => rfl

/-- Every field can be read back at its original width. -/
theorem saveVerifier_slots (m : Memory) (sp : Word) (r : Nat → Word) :
    VerifierSlots (saveVerifier m sp r) (sp + 176) r := by
  constructor
  · intro i hi
    rw [BitVec.add_assoc, show (176 : Word) + word (8 * i) = word (176 + 8 * i) from
      (BitVec.ofNat_add 176 (8 * i) (n := 64)).symm]
    interval_cases i <;> simp (disch := decide) only [saveVerifier, DisjointRead.read_field]
    all_goals exact Scan.read_eight _ _ _
  rw [BitVec.add_assoc, show (176 : Word) + word 104 = 280 by decide, saveVerifier,
    readLE_store32]

end BtcLean.Impl.ISA.RV64.Execute
