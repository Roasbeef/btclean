import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves
import BtcLean.Impl.ISA.RV64.ScriptHashPayload

/-!
  # A script in a new object on RV64

  Checked claims:
  * A script that Step built in a new object is a script that the engine can
    run.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record OutsideTables)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack (front)

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {m : Memory}
  {old g vm pair main data cap o room : Word} {bytes inner : List UInt8} {depth n : Nat}

private theorem together {a b : Word} {n k : Nat}
    (h : ∀ i, i < k → DisjointRead a n (b + word i) 1) : DisjointRead a n b k := fun i hi => by
  have := h i hi 0 Nat.one_pos
  rwa [show b + word i + BitVec.ofNat 64 0 = b + word i from BitVec.add_zero _] at this

/-- The object lies outside the frames, and the tables are those of a script
that the engine can already run. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.fresh
    (w : World p H I m old g vm pair main depth)
    (h : ParseInput p I m old g data cap bytes) (some_ : 0 < bytes.length)
    (own : GoOwned p H ⟨base old, depth, 392⟩ I o n m)
    (table : ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8)
    (fits : inner.length ≤ n) (live : ∀ x, Inner o n x → J x)
    (contents : ∀ i (hi : i < inner.length), m (o + word i) = inner[i].toBitVec)
    (size : inner.length ≤ room.toNat) (limit : room.toNat < 2 ^ 63)
    (valid : Spend.Parses inner) : ParseInput p J m old g o room inner := by
  have quiet (i : Nat) (hi : i < inner.length) :=
    (area_quiet w.frame.held w.deep (own.off.2 i (by omega))).1
  have first := h.access.lookup 0 some_
  have read : Span p.readable o inner.length := front own.read fits
  exact {
    access := { h.access with
      tables := ⟨together fun i hi => (quiet i hi).2.1, h.access.tables.2⟩
      spill := ⟨together fun i hi => (quiet i hi).2.2, h.access.spill.2⟩
      lookup := fun i hi => ⟨first.1, first.2.1, read, table _⟩ }
    outside := ⟨together fun i hi => (quiet i hi).1, h.outside.2⟩
    backing := ⟨read.1, fun i hi => live _ (by
      rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact (Nat.mod_le _ _).trans_lt (hi.trans_le fits))⟩
    contents := contents
    fits := size
    limit := limit
    valid := valid }

end BtcLean.Impl.ISA.RV64.ScriptHash
