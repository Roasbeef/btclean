import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The cached hashes of a transaction in btcd's memory

  The structure btcutil.Tx has three pointers that btcd sets when it first computes
  a value: the id, the id with witnesses and the answer whether there are witnesses.
  The values are small objects on the heap. The list `hs` names their ranges.

  Checked claims:
  * `Cached.same`, `Caches.same`: writes to other ranges keep the cached values.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The pointer at `cell` is nil, or it points to these bytes in a range of `hs`. -/
def Cached (G : Program) (m : Memory) (hs : List (Word × Nat)) (cell : Word) (bytes : List UInt8) :
    Prop :=
  readLE m cell 8 = 0#64 ∨ (readLE m cell 8 ≠ 0#64 ∧ (readLE m cell 8, bytes.length) ∈ hs ∧
    Shown G.p.readable 1 (readLE m cell 8, bytes.length) ∧
      Symbolic.Bytes m (readLE m cell 8) bytes)

/-- The answer whether a transaction has witnesses, as a Go bool. -/
def flagBytes (tx : Tx) : List UInt8 := [if carries tx then 1 else 0]

/-- The caches of the structure at `b` are nil or right. -/
structure Caches (G : Program) (m : Memory) (hs : List (Word × Nat)) (b : Word) (tx : Tx) :
    Prop where
  /-- The id. -/
  id : Cached G m hs (b + 8#64) tx.txid.bytes
  /-- The id with witnesses. -/
  wid : Cached G m hs (b + 16#64) tx.wtxid.bytes
  /-- The answer whether there are witnesses. -/
  flag : Cached G m hs (b + 24#64) (flagBytes tx)

variable {G : Program} {m heap : Memory} {hs hs' : List (Word × Nat)} {cell : Word}
  {bytes : List UInt8}

/-- Writes to other ranges keep a cached value. -/
theorem Cached.same (h : Cached G m hs cell bytes) (same : readLE heap cell 8 = readLE m cell 8)
    (more : hs ⊆ hs') (kept : ∀ s ∈ hs, Same s m heap) : Cached G heap hs' cell bytes := by
  unfold Cached
  rw [same]
  exact h.imp_right fun ⟨ne, mem, shown, value⟩ =>
    ⟨ne, more mem, shown, value.same rfl (kept _ mem)⟩

/-- They keep all caches of a structure. -/
theorem Caches.same {b : Word} {tx : Tx} (h : Caches G m hs b tx)
    (cells : Same (b + 8#64, 24) m heap) (more : hs ⊆ hs') (kept : ∀ s ∈ hs, Same s m heap) :
    Caches G heap hs' b tx where
  id := h.id.same (cells.read (.head (by decide))) more kept
  wid := h.wid.same (cells.read (.offsets (by decide))) more kept
  flag := h.flag.same (cells.read (.offsets (by decide))) more kept

/-- A new value is in the cache. -/
theorem Cached.new {o : Word} (at_ : readLE heap cell 8 = o) (some : o ≠ 0#64)
    (mem : (o, bytes.length) ∈ hs) (shown : Shown G.p.readable 1 (o, bytes.length))
    (value : Symbolic.Bytes heap o bytes) : Cached G heap hs cell bytes :=
  .inr (by rw [at_]; exact ⟨some, mem, shown, value⟩)

/-- The answer in the cache as a word. -/
theorem flag_word {tx : Tx} {f : Word} : Symbolic.Bytes m f (flagBytes tx) ↔
    readLE m f 1 = if carries tx then 1#64 else 0#64 := by
  rw [readByte]
  have one : Symbolic.Bytes m f (flagBytes tx) ↔
      m f = (if carries tx then 1 else 0 : UInt8).toBitVec := by
    constructor
    · intro h
      simpa [flagBytes] using h 0 (by simp [flagBytes])
    · intro h i lt
      obtain rfl : i = 0 := by simpa [flagBytes] using lt
      simpa [flagBytes] using h
  rw [one]
  cases carries tx
  · constructor
    · intro h
      rw [h]
      rfl
    · intro h
      have := congrArg (BitVec.setWidth 8) h
      simpa using this
  · constructor
    · intro h
      rw [h]
      rfl
    · intro h
      have := congrArg (BitVec.setWidth 8) h
      simpa using this

end BtcLean.Impl.ISA.RV64.Go
