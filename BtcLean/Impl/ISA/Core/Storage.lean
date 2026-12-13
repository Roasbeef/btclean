import BtcLean.Impl.ISA.Core.Count
import BtcLean.Impl.ISA.Core.ReaderFrame

/-!
  # Core's prevector at the signature counter

  The size word at offset 28 distinguishes inline storage from
  storage reached through the pointer at offset zero. Heap storage
  can hold a short script too. The counter rereads the size after
  every successful call, so its loop needs the original end pointer
  even after the cursor has moved.

  Checked claims:
  * Both representations determine the same end as the script range.
  * Frame writes preserve the size and any external pointer.
  * Both machines subtract the external bias and recover the exact
    length even when the encoded size has bit 31 set.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open BtcLean.Impl.ISA.Scan (Framed)
open Count

/-- A prevector stores at most 28 inline bytes or a pointer with the
size biased by 29. The size field itself is four bytes. -/
def Storage (m : Memory) (obj data : Word) (n : Nat) : Prop :=
  (readLE m (obj + 28) 4 = word n ∧ n ≤ 28 ∧ obj = data) ∨
  (readLE m (obj + 28) 4 = word (n + 29) ∧ readLE m obj 8 = data)

/-- The header identifies the fixed end pointer for all later cursors. -/
def EndAt (m : Memory) (obj stop : Word) : Prop :=
  ∃ data n, Storage m obj data n ∧ n < 2 ^ 31 ∧ data + word n = stop

variable {m out : Memory} {obj data stop sp : Word} {n size : Nat} {bytes : List UInt8}

/-- Any frame disjoint from the object preserves both forms of storage. -/
theorem Storage.after (h : Storage m obj data n) (frame : Framed m out sp size)
    (safe : DisjointRead sp size obj 32) : Storage out obj data n := by
  have ptr : readLE out obj 8 = readLE m obj 8 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      frame _ _ (safe.field 0 8 (by decide))
  unfold Storage
  erw [ptr, frame _ _ (safe.field 28 4 (by decide))]
  exact h

/-- The header at entry gives the very same end as the represented script. -/
theorem Storage.endAt (h : Storage m obj data bytes.length)
    (view : ScriptRange m data stop bytes) : EndAt m obj stop :=
  ⟨data, bytes.length, h, view.bound, by rw [← view.distance, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

/-- A disjoint frame preserves the end pointer computed from the object. -/
theorem EndAt.after (h : EndAt m obj stop) (frame : Framed m out sp size)
    (safe : DisjointRead sp size obj 32) : EndAt out obj stop := by
  obtain ⟨p, len, storage, bound, last⟩ := h
  exact ⟨p, len, storage.after frame safe, bound, last⟩

namespace Count

/-- A natural number in the unsigned 32-bit range survives a low word load. -/
theorem zeroWord (fit : n < 2 ^ 32) : zx (word n) = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [zx, BitVec.toNat_setWidth_of_le (by decide)]
  simp [BitVec.truncate, word]
  omega

private theorem unbias (x : Word) :
    sx (sx (x + 29) + -29) = sx x ∧ sx (zx (zx (x + 29) - 29)) = sx x := by
  unfold sx zx
  bv_decide

/-- The size discriminator selects pointer storage on RV64 and the ADDIW
recovers the unencoded length. -/
theorem externalS (fit : n < 2 ^ 31) :
    (28 : Word).toNat < (sx (word (n + 29))).toNat ∧
    sx (sx (word (n + 29)) + -29) = word n := by
  constructor
  · have large : 28 < (word (n + 29)).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have eq : zx (sx (word (n + 29))) = word (n + 29) := by
      rw [← zeroWord (n := n + 29) (by omega)]
      unfold zx sx
      bv_decide
    have small : (zx (sx (word (n + 29)))).toNat ≤ (sx (word (n + 29))).toNat := by
      rw [zx, BitVec.toNat_setWidth_of_le (by decide), BitVec.truncate, BitVec.toNat_setWidth]
      exact Nat.mod_le _ _
    rw [eq] at small
    exact lt_of_lt_of_le large small
  · rw [show word (n + 29) = word n + 29 from BitVec.ofNat_add ..,
      (unbias _).1]
    exact extend_small fit

/-- The unsigned size comparison selects pointer storage on x86-64
and SUB followed by MOVSXD recovers the unencoded length. -/
theorem externalZ (fit : n < 2 ^ 31) :
    (28 : Word).toNat < (word (n + 29)).toNat ∧
    sx (zx (word (n + 29) - 29)) = word n := by
  constructor
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change 28 < n + 29
    omega
  · have h := (unbias (word n)).2
    rw [show word n + 29 = word (n + 29) from (BitVec.ofNat_add ..).symm,
      zeroWord (by omega)] at h
    exact h.trans (extend_small fit)

end Count
end BtcLean.Impl.ISA.Core
