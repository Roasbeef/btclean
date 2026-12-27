import BtcLean.Impl.ISA.RV64.Chain.Go.CoinEntryAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # Slices of pointers to entries of the coin cache in btcd's memory

  Checked claims:
  * `EntriesAt.same`: the entries stay while their memory does.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- The pointer `a` is nil, or it points to this entry. -/
def EntryAt (G : Program) (S : Given) (m : Memory) (a : Word) (e : Option CoinEntry) : Prop :=
  match e with
  | none => a = 0#64
  | some e => CoinEntryAt G S m a e

/-- The slice at `d` has the pointers to these entries, which lie in the ranges `cs`. No function
changes the slice. -/
structure EntriesAt (G : Program) (S : Given) (m : Memory) (d : Word) (cs : List (Word × Nat))
    (es : List (Option CoinEntry)) : Prop where
  /-- The slice can be read. -/
  shown : Shown G.p.readable 8 (d, 8 * es.length)
  /-- No function changes it. -/
  own : Within S.I (d, 8 * es.length)
  /-- The entries. -/
  entries : ∀ (i : Nat) (lt : i < es.length),
    EntryAt G S m (S.data (d + BitVec.ofNat 64 (8 * i))) es[i]
  /-- They lie in the ranges. -/
  mem : ∀ (i : Nat) (lt : i < es.length), es[i].isSome →
    (S.data (d + BitVec.ofNat 64 (8 * i)), 40) ∈ cs

variable {G : Program} {S : Given} {m : Memory} {i : Nat}

/-- The entries stay while their memory does. -/
theorem EntriesAt.same {heap : Memory} {d : Word} {cs : List (Word × Nat)}
    {es : List (Option CoinEntry)} (h : EntriesAt G S m d cs es)
    (same : ∀ s ∈ cs, Same s m heap) : EntriesAt G S heap d cs es :=
  { h with
    entries := fun i lt => by
      have here := h.entries i lt
      have mem := h.mem i lt
      cases at_ : es[i] with
      | none => rwa [at_] at here
      | some e =>
        rw [at_] at here mem
        exact CoinEntryAt.same here (same _ (mem rfl)) }

end BtcLean.Impl.ISA.RV64.Go
