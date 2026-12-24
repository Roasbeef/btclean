import BtcLean.Impl.ISA.HeapScriptSnoc

/-!
  # Appending a byte string to a script object

  Core's range insertion first counts the new bytes and then copies them.
  The object may already have grown.

  Checked claims:
  * The new bytes lie in the object or its block.
  * After the size store and the copy the object holds both parts.
  * Another local of the routine may change at the same time.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {obj data : Word} {cap n : Nat} {bytes new : List UInt8}

private theorem place (small : n < 2 ^ 31) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The place of the next `n` bytes lies in the object or its block. -/
theorem HeapScript.tail_part (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + n)) :
    ∃ r ∈ (obj, 32) :: scriptBlocks data cap, Part (data + word bytes.length, n) r := by
  have value := place h.short
  rcases h.form with ⟨-, rfl, rfl, -⟩ | ⟨some, block⟩
  · refine ⟨(data, 32), by simp, .at_ (s := (data, 32)) _ n ?_⟩
    rcases fits with ⟨-, le⟩ | ⟨bad, -⟩ <;> dsimp only <;> omega
  · refine ⟨(data, cap), by simp [scriptBlocks_some some], .at_ (s := (data, cap)) _ n ?_⟩
    rcases fits with ⟨bad, -⟩ | ⟨-, le⟩ <;> dsimp only <;> omega

/-- The new bytes miss the size field. -/
theorem HeapScript.tail_field (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + n)) (apart : 28 < cap → Apart (data, cap) (obj, 32)) :
    Apart (data + word bytes.length, n) (obj + 28#64, 4) := by
  have value := place h.short
  rcases h.form with ⟨-, rfl, rfl, -⟩ | ⟨some, block⟩
  · have le : bytes.length + n ≤ 28 := by
      rcases fits with ⟨-, le⟩ | ⟨bad, -⟩ <;> omega
    exact (Apart.behind (a := data) 28#64 (n := 4) (k := 28) (by decide) (by decide)).symm.mono
      (.at_ (s := (data, 28)) _ n (by rw [value]; exact le))
  · have le : bytes.length + n ≤ cap := by
      rcases fits with ⟨bad, -⟩ | ⟨-, le⟩ <;> omega
    exact ((apart some).mono (.at_ (s := (data, cap)) _ n (by rw [value]; exact le))).mono_right
      (.at_ (s := (obj, 32)) _ 4 (by norm_num))

/-- The object holds the longer script. -/
theorem HeapScript.append (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + new.length))
    (apart : 28 < cap → Apart (data, cap) (obj, 32))
    (keep : Changes [(obj + 28#64, 4), (data + word bytes.length, new.length)] m heap)
    (size : readLE heap (obj + 28#64) 4 = word (sizeField cap (bytes.length + new.length)))
    (tail : ShaReply.argument heap (data + word bytes.length) (word new.length) = new) :
    HeapScript heap obj data cap (bytes ++ new) := by
  have short := h.short
  have count := place short
  have total : bytes.length + new.length < 2 ^ 31 := by
    rcases fits with ⟨-, le⟩ | ⟨some, le⟩
    · omega
    · rcases h.form with ⟨-, -, rfl, -⟩ | ⟨-, block⟩
      · omega
      · exact lt_of_le_of_lt le block.small
  have clear {a : Word} {k : Nat} (one : Apart (obj + 28#64, 4) (a, k))
      (two : Apart (data + word bytes.length, new.length) (a, k)) :
      Clear [(obj + 28#64, 4), (data + word bytes.length, new.length)] a k :=
    .apart (r := (a, k)) (by simp [one, two])
  have own : Part (obj + 28#64, 4) (obj, 32) := .at_ (s := (obj, 32)) _ 4 (by norm_num)
  have head : ShaReply.argument heap data (word bytes.length) = bytes := by
    refine (keep.argument ?_).trans h.bytes
    rw [count]
    refine clear ?_ (.behind _ (by rw [count]) (by omega))
    rcases h.form with ⟨small, rfl, -, -⟩ | ⟨some, block⟩
    · exact .behind _ (by simpa using small) (by decide)
    · exact ((apart some).symm.mono own).mono_right (.head block.fits)
  have whole : ShaReply.argument heap data (word (bytes ++ new).length) = bytes ++ new := by
    rw [List.length_append, slice_append heap data (by omega), head, tail]
  refine ⟨h.form.imp (fun f => ?_) fun f => ⟨f.1, ?_⟩, whole⟩
  · refine ⟨?_, f.2.1, f.2.2.1, ?_⟩
    · rw [List.length_append]
      rcases fits with ⟨-, le⟩ | ⟨bad, -⟩ <;> omega
    · rw [size, List.length_append, sizeField, ite_eq_left f.2.2.1]
  · have room : bytes.length + new.length ≤ cap := by
      rcases fits with ⟨bad, -⟩ | ⟨-, le⟩ <;> omega
    have slot : Part (data + word bytes.length, new.length) (data, cap) :=
      .at_ (s := (data, cap)) _ _ (by rw [count]; exact room)
    have field (o : Word) (k : Nat) (fit : o.toNat + k ≤ 28) :
        readLE heap (obj + o) k = readLE m (obj + o) k := by
      have part : Part (obj + o, k) (obj, 32) := .at_ (s := (obj, 32)) o k (by dsimp only; omega)
      refine keep.read (clear ?_ (((apart f.1).mono slot).mono_right part))
      exact (Apart.behind (a := obj) 28#64 (n := 4) (k := 28) (by decide) (by decide)).mono_right
        (.at_ (s := (obj, 28)) o k fit)
    have ptr := field 0 8 (by decide)
    rw [show obj + 0 = obj by simp] at ptr
    refine ⟨?_, ptr.trans f.2.ptr, (field 8 4 (by decide)).trans f.2.room, ?_, f.2.small⟩
    · rw [size, List.length_append, sizeField, ite_eq_right (by omega)]
    · rwa [List.length_append]

/-- One range of a bound can be taken out as a last step. -/
theorem Changes.last {rs : List (Word × Nat)} {side : Word × Nat}
    (h : Changes (side :: rs) m heap) : ∃ mid, Changes rs m mid ∧ Changes [side] mid heap := by
  refine ⟨fun x => if (x - side.1).toNat < side.2 then m x else heap x, fun x gap => ?_,
    fun x gap => ?_⟩
  · dsimp only
    split
    · rfl
    · rename_i out
      exact h x (List.forall_mem_cons.mpr ⟨not_lt.mp out, gap⟩)
  · exact (ite_eq_right (not_lt.mpr (gap side List.mem_cons_self))).symm

/-- The same while a local elsewhere also changes. -/
theorem HeapScript.append_beside {side : Word × Nat} (h : HeapScript m obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + new.length))
    (apart : 28 < cap → Apart (data, cap) (obj, 32)) (gap : Apart side (obj, 32))
    (gap' : 28 < cap → Apart side (data, cap))
    (keep : Changes [side, (obj + 28#64, 4), (data + word bytes.length, new.length)] m heap)
    (size : readLE heap (obj + 28#64) 4 = word (sizeField cap (bytes.length + new.length)))
    (tail : ShaReply.argument heap (data + word bytes.length) (word new.length) = new) :
    HeapScript heap obj data cap (bytes ++ new) := by
  obtain ⟨mid, one, two⟩ := keep.last
  have short := h.short
  have fit : bytes.length + new.length < 2 ^ 31 := by
    rcases fits with ⟨-, le⟩ | ⟨some, le⟩
    · omega
    · rcases h.form with ⟨-, -, rfl, -⟩ | ⟨-, block⟩
      · omega
      · exact lt_of_le_of_lt le block.small
  have value := place (n := new.length) (by omega)
  have total := place fit
  obtain ⟨r, mem, part⟩ := h.tail_part fits
  have gapTail : Apart side (data + word bytes.length, new.length) := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact gap.mono_right part
    · rcases h.form with ⟨-, -, rfl, -⟩ | ⟨some, -⟩
      · simp [scriptBlocks] at mem
      · rw [scriptBlocks_some some, List.mem_singleton] at mem
        exact (mem ▸ gap' some).mono_right part
  have whole := h.append fits apart one
    ((two.read (.single (gap.mono_right
      (.at_ (s := (obj, 32)) 28#64 4 (by norm_num))).reads)).symm.trans size)
    ((two.argument (.single (value.symm ▸ gapTail.reads))).symm.trans tail)
  refine whole.after two (.single gap.reads) (.single ?_)
  rw [List.length_append]
  rcases h.form with ⟨-, rfl, rfl, -⟩ | ⟨some, block⟩
  · rcases fits with ⟨-, le⟩ | ⟨bad, -⟩
    · exact gap.heads le_rfl (by omega)
    · omega
  · rcases fits with ⟨bad, -⟩ | ⟨-, le⟩
    · omega
    · exact (gap' some).heads le_rfl le

end BtcLean.Impl.ISA
