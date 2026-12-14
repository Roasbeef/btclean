import BtcLean.Impl.ISA.RV64.EngineResponderPositive

/-!
  # Loading the linked RV64 entry image

  A segment records its base, byte count and byte function. The
  kernel checks that the list is ordered and nonoverlapping. One
  loader then serves text, descriptors, the opcode table and the
  small caller data in the replay fixture.

  Checked claims:
  * Every loaded byte of each listed segment matches its source.
  * A linked byte array is mapped and a word reads back unchanged.
  * The opcode table is installed as the linked 32-byte records.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word RecordsMapped)

set_option maxRecDepth 16384

/-- A section of memory described in address order. -/
structure Segment where
  /-- First address. -/
  start : Word
  /-- Size in bytes. -/
  size : Nat
  /-- Byte at an offset within the section. -/
  byte : Nat → BitVec 8

namespace Segment

/-- A linked image maps every byte in the original array. -/
def image (base : Word) (code : Array (BitVec 8)) : Segment :=
  ⟨base, code.size, fun i => code[i]!⟩

/-- Each opcode record occupies 32 little-endian bytes. -/
def table (base : Word) (records : Array (BitVec 256)) : Segment :=
  ⟨base, records.size * 32, fun i => (records[i / 32]! >>> (8 * (i % 32))).truncate 8⟩

/-- A little-endian word in the caller's memory or the initialized BSS. -/
def field (base value : Word) : Segment :=
  ⟨base, 8, fun i => (value >>> (8 * i)).truncate 8⟩

/-- Ordered segments do not wrap or overlap. -/
def ordered (lower : Nat) : List Segment → Bool
  | [] => true
  | seg :: rest =>
    let stop := seg.start.toNat + seg.size
    decide (lower ≤ seg.start.toNat ∧ stop ≤ 2 ^ 64) && ordered stop rest

/-- Install the segments in a zero-filled address space. -/
def load : List Segment → Memory
  | [] => fun _ => 0
  | seg :: rest => fun x =>
    if x.toNat < seg.start.toNat + seg.size then
      if seg.start.toNat ≤ x.toNat then seg.byte (x.toNat - seg.start.toNat) else 0
    else load rest x

variable {parts : List Segment} {lower : Nat} {seg : Segment} {i : Nat}

private theorem bounds (ok : ordered lower parts) (mem : seg ∈ parts) :
    lower ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 2 ^ 64 := by
  induction parts generalizing lower with
  | nil => cases mem
  | cons hd tl ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with eq | later
    · exact eq.symm ▸ ok.1
    have bound := ih ok.2 later
    exact ⟨by omega, bound.2⟩

/-- Loading an ordered list installs every byte of every member. -/
theorem installed (ok : ordered lower parts) (mem : seg ∈ parts) (j : Nat) (hj : j < seg.size) :
    load parts (seg.start + word j) = seg.byte j := by
  have cap := (bounds ok mem).2
  have pos : (seg.start + word j).toNat = seg.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  induction parts generalizing lower with
  | nil => cases mem
  | cons hd tl ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [load, pos]
    rcases List.mem_cons.mp mem with eq | later
    · subst hd
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · have next := (bounds ok.2 later).1
      rw [ite_eq_right (by omega)]
      exact ih ok.2 later

/-- The entry at a given index is a member of the installed list. -/
theorem listed (idx : parts[i]? = some seg) : seg ∈ parts :=
  List.mem_of_getElem? idx

/-- The linked image at that index is mapped byte for byte. -/
theorem mapped {base : Word} {code : Array (BitVec 8)} (ok : ordered lower parts)
    (idx : parts[i]? = some (image base code)) : Text.Mapped base code (load parts) :=
  installed ok (listed idx)

/-- Every word field loads the value whose bytes were installed. -/
theorem readField {base value : Word} (ok : ordered lower parts)
    (idx : parts[i]? = some (field base value)) :
    readLE (load parts) base 8 = value := by
  have bytes : ∀ j : Nat, j < 8 → load parts (base + word j) =
      (value >>> (8 * j)).truncate 8 := installed ok (listed idx)
  have same : store64 (load parts) base value = load parts := by
    funext x
    unfold store64 storeLE
    dsimp only
    split
    · rename_i fit
      have h := bytes _ fit
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
      exact h.symm
    · rfl
  exact same ▸ readLE_store64 (load parts) base value

/-- A linked opcode table supplies every record at its 32-byte stride. -/
theorem records {base : Word} {data : Array (BitVec 256)} (ok : ordered lower parts)
    (idx : parts[i]? = some (table base data)) :
    RecordsMapped base data (load parts) := by
  intro n hn j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : n * 32 + j < data.size * 32 := by omega
  have h := installed ok (listed idx) (n * 32 + j) fit
  dsimp only [table] at h
  rw [show (n * 32 + j) / 32 = n by omega, show (n * 32 + j) % 32 = j by omega] at h
  exact h

end Segment

end BtcLean.Impl.ISA.RV64.EngineWitness
