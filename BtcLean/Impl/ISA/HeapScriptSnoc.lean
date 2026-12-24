import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.Slices

/-!
  # Adding one byte to a script object with room

  Checked claims:
  * Counting the byte and storing it behind the script gives the longer
    script in the same storage.
  * Both stores stay inside the object and its block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {obj data v : Word} {cap : Nat} {bytes : List UInt8} {b : UInt8}

/-- There is room for `n` bytes in all. -/
def ScriptFits (cap n : Nat) : Prop := cap = 0 ∧ n ≤ 28 ∨ 28 < cap ∧ n ≤ cap

/-- The stored size field: the length, biased by 29 for a script with a
block. -/
def sizeField (cap n : Nat) : Nat := if cap = 0 then n else n + 29

/-- The size field of a script object. -/
theorem HeapScript.field (h : HeapScript m obj data cap bytes) :
    readLE m (obj + 28#64) 4 = word (sizeField cap bytes.length) := by
  rcases h.form with ⟨-, -, rfl, size⟩ | ⟨some, block⟩
  · exact size
  · rw [sizeField, ite_eq_right (by omega)]
    exact block.size

/-- The place of the next byte. -/
def nextSlot (data : Word) (n : Nat) : Word × Nat := (data + word n, 1)

/-- The next byte lies in the object or its block. -/
theorem HeapScript.next_part (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + 1)) :
    ∃ r ∈ (obj, 32) :: scriptBlocks data cap, Part (nextSlot data bytes.length) r := by
  have value : (word bytes.length).toNat = bytes.length := by
    have := h.short
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases h.form with ⟨-, rfl, rfl, -⟩ | ⟨some, block⟩
  · refine ⟨(data, 32), by simp, .at_ (s := (data, 32)) _ 1 ?_⟩
    rcases fits with ⟨-, le⟩ | ⟨bad, -⟩ <;> dsimp only <;> omega
  · refine ⟨(data, cap), by simp [scriptBlocks_some some], .at_ (s := (data, cap)) _ 1 ?_⟩
    rcases fits with ⟨bad, -⟩ | ⟨-, le⟩ <;> dsimp only <;> omega

/-- The memory after the byte has been counted and stored. -/
def snocMemory (m : Memory) (obj data v : Word) (cap n : Nat) : Memory :=
  storeLE 1 (storeLE 4 m (obj + 28#64) (word (sizeField cap n + 1))) (data + word n) v

/-- Only the object and the next slot change. -/
theorem snocMemory_changes (m : Memory) (obj data v : Word) (cap n : Nat) :
    Changes [(obj, 32), nextSlot data n] m (snocMemory m obj data v cap n) :=
  (Changes.store (off := 28) (List.mem_cons_self) (by norm_num) rfl _ _).trans
    (.store (off := 0) (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by simp) _ _)

/-- The object holds the longer script. -/
theorem HeapScript.snoc (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + 1)) (apart : 28 < cap → Apart (data, cap) (obj, 32))
    (value : v.truncate 8 = b.toBitVec) :
    HeapScript (snocMemory m obj data v cap bytes.length) obj data cap (bytes ++ [b]) := by
  have short := h.short
  have field := h.field
  have count : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have c1 : Changes [(obj + 28#64, 4)] m
      (storeLE 4 m (obj + 28#64) (word (sizeField cap bytes.length + 1))) :=
    .store (off := 0) (List.mem_singleton.mpr rfl) (by decide) (by simp) _ _
  have c2 : Changes [nextSlot data bytes.length]
      (storeLE 4 m (obj + 28#64) (word (sizeField cap bytes.length + 1)))
      (snocMemory m obj data v cap bytes.length) :=
    .store (off := 0) (List.mem_singleton.mpr rfl) (by decide) (by simp) _ _
  have own : Part (obj + 28#64, 4) (obj, 32) :=
    .at_ (s := (obj, 32)) _ 4 (by norm_num)
  -- the size field is apart from the old and the new bytes
  have far : Apart (obj + 28#64, 4) (data, bytes.length + 1) := by
    rcases h.form with ⟨-, rfl, rfl, -⟩ | ⟨some, block⟩
    · have le : bytes.length + 1 ≤ 28 := by
        rcases fits with ⟨-, le⟩ | ⟨bad, -⟩
        · exact le
        · omega
      exact .behind _ le (by decide)
    · have le : bytes.length + 1 ≤ cap := by
        rcases fits with ⟨bad, -⟩ | ⟨-, le⟩
        · omega
        · exact le
      exact ((apart some).symm.mono own).mono_right (.head le)
  have slot : Part (nextSlot data bytes.length) (data, bytes.length + 1) :=
    .at_ (s := (data, bytes.length + 1)) _ 1 (by rw [count])
  have size : readLE (snocMemory m obj data v cap bytes.length) (obj + 28#64) 4 =
      word (sizeField cap bytes.length + 1) := by
    rw [c2.read (.single (far.mono_right slot).symm.reads), ← readLE_half]
    have low := Btcd.RiscV.readLE_store32 m (obj + 28#64) (word (sizeField cap bytes.length + 1))
    simp only [BitVec.truncate_eq_setWidth] at low
    rw [low]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
    have : sizeField cap bytes.length ≤ bytes.length + 29 := by unfold sizeField; split <;> omega
    omega
  have whole : ShaReply.argument (snocMemory m obj data v cap bytes.length) data
      (word (bytes ++ [b]).length) = bytes ++ [b] := by
    rw [List.length_append]
    refine slice_snoc (by omega) h.bytes (fun i lt => ?_) ?_
    · have hit : Hits (data, bytes.length + 1) (data + word i) := hits_offset (by omega)
      have old := c1 _ (outside_iff.mpr fun r mem => List.mem_singleton.mp mem ▸ far.symm _ hit)
      refine (c2 _ (outside_iff.mpr fun r mem => List.mem_singleton.mp mem ▸ ?_)).trans old
      exact (Apart.behind (a := data) (word bytes.length) (n := 1) (k := bytes.length)
        (by rw [count]) (by omega)).symm _ (hits_offset lt)
    · rw [← value]
      simp [snocMemory, storeLE]
  refine ⟨h.form.imp (fun f => ?_) fun f => ⟨f.1, ?_⟩, whole⟩
  · have room : bytes.length + 1 ≤ 28 := by
      rcases fits with ⟨-, le⟩ | ⟨bad, -⟩ <;> omega
    refine ⟨by simpa using room, f.2.1, f.2.2.1, size.trans ?_⟩
    simp [sizeField, f.2.2.1]
  · have room : bytes.length + 1 ≤ cap := by
      rcases fits with ⟨bad, -⟩ | ⟨-, le⟩ <;> omega
    have head (o : Word) (n : Nat) (fit : o.toNat + n ≤ 28) :
        readLE (snocMemory m obj data v cap bytes.length) (obj + o) n = readLE m (obj + o) n := by
      have part : Part (obj + o, n) (obj, 32) := .at_ (s := (obj, 32)) o n (by dsimp only; omega)
      have gap := ((apart f.1).mono ((Part.trans slot (.head room)))).mono_right part
      rw [c2.read (.single gap.reads), c1.read (.single ?_)]
      exact ((Apart.behind (a := obj) 28#64 (n := 4) (k := 28) (by decide) (by decide)).mono_right
        (.at_ (s := (obj, 28)) o n fit)).reads
    have ptr := head 0 8 (by decide)
    rw [show obj + 0 = obj by simp] at ptr
    refine ⟨size.trans ?_, ptr.trans f.2.ptr, (head 8 4 (by decide)).trans f.2.room,
      by simpa using room, f.2.small⟩
    rw [sizeField, ite_eq_right (by omega), List.length_append]
    exact congrArg word (by simp only [List.length_singleton])

end BtcLean.Impl.ISA
