import BtcLean.Impl.ISA.RV64.KeyPathFill
import BtcLean.Impl.ISA.TaprootWitness

/-!
  # The annex in the table of witness items

  verifyWitnessProgram tests the last of two witness items for the tag of an
  annex. This connects that test with the witness of Script.

  Checked claims:
  * If Script finds an annex in a witness of two items, the second item in the
    table is not empty and its first byte is the tag.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (lastItem annex_item annex_empty)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (annex? annexTag)

variable {p : Permissions} {I : Word → Prop} {vm : Word} {m : Memory}
  {witness : List (List UInt8)}

/-- The last of two items is the annex of the witness. -/
theorem annexOf {row wit : Word} {a : List UInt8}
    (last : Taproot.WitnessLast (fun x => p.readable x ∧ Wide I vm x) m row witness)
    (table : readLE m (row + 64) 8 = wit) (two : witness.length = 2)
    (annex : annex? witness = some a) :
    ∃ data len cap, AnnexAt p I m vm wit data len cap := by
  obtain ⟨bytes, final⟩ : ∃ bytes, witness.getLast? = some bytes := by
    cases list : witness.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at list; simp [list] at two
    | some bytes => exact ⟨bytes, rfl⟩
  have pos : 0 < bytes.length := by
    rcases bytes with - | ⟨b, rest⟩
    · rw [annex_empty final] at annex
      cases annex
    exact Nat.succ_pos _
  rw [annex_item (by omega) final pos] at annex
  have tag : bytes[0] = annexTag := by
    by_contra no
    rw [ite_eq_right no] at annex
    cases annex
  have item := last.item bytes (by omega) final
  have at_ : lastItem m row witness = wit + 24 := by
    rw [lastItem, table, two]
    rfl
  rw [at_] at item
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by
      have := item.room
      have := (readLE m (wit + 24 + 16) 8).isLt
      omega)
  refine ⟨_, _, _, ⟨rfl, rfl, rfl⟩, fun zero => ?_, ?_, ?_⟩
  · have size := item.size
    rw [BitVec.add_assoc] at size
    have none : (word bytes.length).toNat = 0 := congrArg BitVec.toNat (size.symm.trans zero)
    omega
  · have h := item.span.field 0 1 pos
    rwa [show readLE m (wit + 24) 8 + BitVec.ofNat 64 0 = readLE m (wit + 24) 8 from
      BitVec.add_zero _] at h
  have eq := congrArg (·[0]?) item.bytes
  simp only [ShaReply.argument, List.getElem?_ofFn, small, pos, dite_true,
    List.getElem?_eq_getElem pos, Option.some.injEq, tag] at eq
  have byte : m (readLE m (wit + 24) 8) = 0x50 := by
    have h := congrArg UInt8.toBitVec eq
    simpa [annexTag] using h
  generalize readLE m (wit + 24) 8 = data at byte ⊢
  simp [readLE, byte]

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
