import BtcLean.Impl.ISA.RV64.CloneLoopSite

/-!
  # The memory inside an RV64 shallowCopyTx loop

  Checked claims:
  * Writes to the new arrays keep everything that the loop reads.
  * An aligned table can be read at each entry.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k j : Nat} {a b x row table : Word} {s t : State}

variable {d : TableCopy} {from_ : Word}

/-- What holds after some writes to the arrays. -/
structure Mid (p : Permissions) (H : GoHeap) (c : Call) (m heap out : Memory) (spent : Nat) :
    Prop where
  /-- Nothing else changed. -/
  still : Still H c spent m out
  /-- The frame is the same. -/
  same : c.Same heap out
  /-- The code and the data are in place. -/
  site : Site p H c m out
  /-- What was in use stays in use. -/
  live : ∀ x, H.live heap x → H.live out x

/-- Writes to the arrays keep everything that the loop reads. -/
theorem Loop.mid (loop : Loop p H c d from_ s.mem heap) (entry : Entry p H c s)
    (still : Still H c spent s.mem heap) (writes : Changes d.writes heap out) :
    Mid p H c s.mem heap out spent := by
  have next := still.fill loop.fresh writes
  have view := H.view _ _ fun x mine => spare loop.fresh writes (H.self _ _ mine)
  exact ⟨next, fun i hi => spare loop.fresh writes (entry.area.2 i hi).live, entry.site next,
    fun x used => by rwa [view.1]⟩

/-- An aligned table can be read at each entry. -/
theorem slot_access {P : Word → Prop} {t : Word} {n : Nat} (table : Span P t (8 * n))
    (even : t.toNat % 8 = 0) (lt : j < n) : DataAccess P (t + word (8 * j)) 8 := by
  refine ⟨?_, table.field (8 * j) 8 (by omega)⟩
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Clone
