import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Sealed

/-!
  # The header table with other names or other sealed bytes on RV64

  Checked claims:
  * `TableAt.renamed`: the block hashes of other nodes do not matter.
  * `TableAt.resealed`: more bytes can be sealed if the program does not need them to change
    the table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h b l : Word} {n : Nat}
  {ks : List Word} {name name' : Word → Hash256} {m : Memory} {word : Nat → Word}
  {slot slot' : Word → Nat} {gs : Groups} {S T : List (Word × Nat)}

/-- The groups depend only on the buckets of their nodes. -/
theorem Bucketed.slots (h : Bucketed word slot l gs) (same : ∀ x ∈ gs.nodes, slot' x = slot x) :
    Bucketed word slot' l gs := by
  induction gs generalizing l with
  | nil => trivial
  | cons e gs ih =>
    obtain ⟨i, g⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    simp only [Groups.nodes, List.flatMap_cons, List.mem_append] at same
    exact ⟨first, some, fun x mem => (same x (.inl mem)).trans (all x mem),
      ih rest fun x mem => same x (.inr mem)⟩

/-- So does the row. -/
theorem RowAt.slots (row : RowAt m b l n slot ks) (same : ∀ x ∈ ks, slot' x = slot x) :
    RowAt m b l n slot' ks := by
  obtain ⟨gs, rfl, once, placed, none⟩ := row.groups
  exact ⟨row.chain, gs, rfl, once, placed.slots same, none⟩

/-- The block hashes of other nodes do not matter. -/
theorem TableAt.renamed (table : TableAt p H h b n ks name m) (same : ∀ x ∈ ks, name' x = name x) :
    TableAt p H h b n ks name' m :=
  { table with
    row := table.row.slots fun x mem => by rw [same x mem]
    nodes := fun x mem => by
      rw [same x mem]
      exact table.nodes x mem
    distinct := by
      rw [List.map_congr_left same]
      exact table.distinct }

/-- More bytes can be sealed if they are apart from the links of the table. -/
theorem TableAt.resealed (table : TableAt (p.sealed S) H h b n ks name m)
    (more : ∀ s ∈ S, s ∈ T) (object : ∀ s ∈ T, Apart s (h, 56))
    (gap : ∀ s ∈ T, ∀ q ∈ linkParts h b n ks, Apart s q) :
    TableAt (p.sealed T) H h b n ks name m := by
  have fixed {al : Nat} {r : Word × Nat} (given : Given (p.sealed S) al r) :
      Given (p.sealed T) al r := ⟨given.shown, fun x hit write => given.fixed x hit
    ⟨write.1, outside_iff.mpr fun s mem => outside_iff.mp write.2 s (more s mem)⟩⟩
  exact { table with
    object := table.object.unsealed.sealed object
    array := table.array.unsealed.sealed fun s mem => gap s mem _ (.tail _ (.head _))
    nodes := fun x mem =>
      have node := table.nodes x mem
      { node with
        next := node.next.unsealed.sealed fun s inside => gap s inside _ (by simp [linkParts, mem])
        given := fixed node.given
        tail := fixed node.tail } }

end BtcLean.Impl.ISA.RV64.Chain
