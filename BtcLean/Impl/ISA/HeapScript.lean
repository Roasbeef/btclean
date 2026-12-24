import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.ScriptBlock
import BtcLean.Impl.ISA.ShaReply

/-!
  # A script object and the block behind it

  Core keeps a script of up to 28 bytes inside its 32-byte object. A
  longer script lives in a heap block that belongs to the object. The
  size field is biased by 29 in that case.

  Checked claims:
  * The object has the storage form that the reading code expects.
  * It survives every change that misses it and its block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The object at `obj` holds `bytes` at `data`. A script that does not
fit inline has a block of `cap` bytes. -/
structure HeapScript (m : Memory) (obj data : Word) (cap : Nat) (bytes : List UInt8) :
    Prop where
  /-- The inline form or the external form. -/
  form : (bytes.length ≤ 28 ∧ data = obj ∧ readLE m (obj + 28#64) 4 = word bytes.length) ∨
    (28 < bytes.length ∧ ScriptBlock m obj data cap bytes.length)
  /-- The contents. -/
  bytes : ShaReply.argument m data (word bytes.length) = bytes

/-- The heap blocks that belong to such an object. -/
def scriptBlocks (data : Word) (cap : Nat) (bytes : List UInt8) : List (Word × Nat) :=
  if bytes.length ≤ 28 then [] else [(data, cap)]

variable {m heap : Memory} {obj data : Word} {cap : Nat} {bytes : List UInt8}
  {rs : List (Word × Nat)}

/-- The storage form without the capacity. -/
theorem HeapScript.storage (h : HeapScript m obj data cap bytes) :
    Core.Storage m obj data bytes.length := by
  rcases h.form with ⟨small, rfl, size⟩ | ⟨-, block⟩
  · exact .inl ⟨size, small, rfl⟩
  · exact .inr ⟨block.size, block.ptr⟩

/-- Every script fits in 31 bits. -/
theorem HeapScript.short (h : HeapScript m obj data cap bytes) : bytes.length < 2 ^ 31 := by
  rcases h.form with ⟨small, -⟩ | ⟨-, block⟩
  · omega
  · exact lt_of_le_of_lt block.fits block.small

/-- The object survives changes that miss it and its contents. -/
theorem HeapScript.after (h : HeapScript m obj data cap bytes) (keep : Changes rs m heap)
    (gap : Clear rs obj 32) (gap' : Clear rs data bytes.length) :
    HeapScript heap obj data cap bytes := by
  have value : (word bytes.length).toNat = bytes.length := by
    have := h.short
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h.form.imp (fun f => ⟨f.1, f.2.1, ?_⟩) fun f => ⟨f.1, f.2.after keep gap⟩,
    (keep.argument (value.symm ▸ gap')).trans h.bytes⟩
  exact (keep.read (gap.field 28 4 (by decide))).trans f.2.2

end BtcLean.Impl.ISA
