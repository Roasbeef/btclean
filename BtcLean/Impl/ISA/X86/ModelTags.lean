import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.TagMap
import BtcLean.Impl.ISA.TaprootImages

/-!
  # A table of tag hashes in the example memory on x86-64

  The start of a btcd process builds the table of tag hashes on the heap, so the
  binary does not contain it. The example memory gets a table with one entry. The
  other tags of Taproot are not in the table, so TaggedHash hashes them itself.

  Checked claims:
  * The table meets the premise of TaggedHash. Its entry is the digest of
    "TapSighash".
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (readText)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of the header of the table. -/
def tagTable : Word := 0xfe1000

/-- The address of the only group of the table. -/
def tagGroup : Word := 0xfe2000

/-- The bytes of a word in increasing address order. -/
private def bytes (v : Word) : List (BitVec 8) :=
  List.ofFn fun i : Fin 8 => (v >>> (8 * i.val)).truncate 8

/-- The tag in the table: the linked text "TapSighash". -/
private def name : List UInt8 := btcdAMD64TapSighashText.toList.map UInt8.ofBitVec

/-- The digest of the tag. -/
private def digest : List UInt8 := Sha256.sha256 name

/-- The header: one entry, no directory and no write in progress. -/
def tagHeader : Array (BitVec 8) :=
  (bytes 1 ++ bytes 0 ++ bytes tagGroup ++ List.replicate 24 0).toArray

/-- The control bytes, the entry and seven free slots. -/
def tagEntries : Array (BitVec 8) :=
  (0x12 :: List.replicate 7 0x80 ++ bytes btcdAMD64TapSighashTextBase ++ bytes 10 ++
    (List.ofFn fun i : Fin 32 => (digest.getD i 0).toBitVec) ++ List.replicate 336 0).toArray

/-- The table that the start of the example process built. -/
def tagTables : List (Word × Array (BitVec 8)) := [(tagTable, tagHeader), (tagGroup, tagEntries)]

variable {p : Permissions} {I : Word → Prop} {m : Memory}

private theorem entry_digest {i : Nat} (lt : i < 32) :
    tagEntries[24 + i]! = (digest.getD i 0).toBitVec := by
  have size : (0x12 :: List.replicate 7 (0x80 : BitVec 8) ++ bytes btcdAMD64TapSighashTextBase ++
      bytes 10).length = 24 := by decide
  rw [tagEntries, List.getElem!_toArray, List.append_assoc, List.getElem!_eq_getElem?_getD,
    List.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using lt), List.getElem?_ofFn]
  simp [lt]

/-- The table meets the premise of TaggedHash. -/
theorem tag_map (loaded : ∀ t ∈ tagTables, Constant p I m t)
    (text : Constant p I m (btcdAMD64TapSighashTextBase, btcdAMD64TapSighashText)) :
    TagMap p I m tagTable := by
  have header := loaded _ (.head _)
  have group := loaded _ (.tail _ (.head _))
  have both {t : Word × Array (BitVec 8)} (h : Constant p I m t) :
      Span (fun x => p.readable x ∧ I x) t.1 t.2.size :=
    ⟨h.1.1, fun i hi => ⟨h.1.2 i hi, h.2.1.2 i hi⟩⟩
  have base : readLE m (tagTable + 16) 8 = tagGroup :=
    (readText (by decide) header.2.2 16 8 (by decide)).trans (by decide +kernel)
  refine ⟨both header, (readText (by decide) header.2.2 24 8 (by decide)).trans
    (by decide +kernel), (readText (by decide) header.2.2 34 1 (by decide)).trans
    (by decide +kernel), base ▸ both group, fun j lt => ?_⟩
  rw [base]
  have at_ (i : Nat) (lt : i < 392) : m (tagGroup + word i) = tagEntries[i]! := group.2.2 i lt
  by_cases zero : j = 0
  · subst zero
    have key : readLE m (tagGroup + word 8) 8 = btcdAMD64TapSighashTextBase :=
      (readText (by decide) group.2.2 8 8 (by decide)).trans (by decide +kernel)
    have size : readLE m (tagGroup + word 16) 8 = word 10 :=
      (readText (by decide) group.2.2 16 8 (by decide)).trans (by decide +kernel)
    refine .inr ⟨name, by decide, size, ?_, ?_, ?_⟩
    · erw [key]
      exact both text
    · erw [key]
      refine ShaReply.reads rfl (by decide) fun i lt => (text.2.2 i lt).trans ?_
      have lt : i < 10 := lt
      interval_cases i <;> rfl
    have long : (Sha256.sha256 name).length = 32 := Sha256.sha256_length _
    refine ShaReply.reads (by rw [long]; rfl) (by omega) fun i lt => ?_
    have lt : i < 32 := long ▸ lt
    rw [BitVec.add_assoc, show word (8 + 48 * 0 + 16) + word i = word (24 + i) from
      (BitVec.ofNat_add _ _).symm]
    refine ((at_ (24 + i) (by omega)).trans (entry_digest lt)).trans ?_
    exact congrArg UInt8.toBitVec (List.getElem_eq_getD 0).symm
  · have := Nat.pos_of_ne_zero zero
    refine .inl ?_
    rw [at_ j (by omega)]
    interval_cases j <;> decide +kernel

end BtcLean.Impl.ISA.X86.Model
