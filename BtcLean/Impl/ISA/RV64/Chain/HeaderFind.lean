import BtcLean.Impl.ISA.RV64.Chain.HeaderBefore

/-!
  # The lookup in the header table in Core on RV64

  Checked claims:
  * `leads_headerFind`: `find` returns the node with the block hash, or zero if the
    table has no such node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h b cell : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {k : Hash256} {m : Memory} {r : Nat → Word}

/-- The node `a` of the table has the block hash `k`. The result is zero if there is no such
node. -/
def Found (ks : List Word) (name : Word → Hash256) (k : Hash256) (a : Word) : Prop :=
  a = 0#64 ∧ k ∉ ks.map name ∨ a ∈ ks ∧ name a = k

set_option maxRecDepth 65536 in
/-- `find` returns the node with the block hash at A1 in the table A0. -/
theorem leads_headerFind (host : Host p lib cell m) (code : Linked p CoreIndexRV64.image m)
    (cover : lib.Covers (compareLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4224#64, 4224))
    (table : TableAt p H h b n ks name m)
    (stackTaken : H.Owned m (r 2 - 4224#64) 4224)
    (gap : ∀ q ∈ tableParts h b n ks, Apart (r 2 - 4224#64, 4224) q)
    (key : Spells (r 11) k.bytes m) (shown : Shown p.readable 1 (r 11, 32))
    (keyGap : Apart (r 2 - 4224#64, 4224) (r 11, 32)) (r10 : r 10 = h) :
    Leads p lib ⟨coreRV64HeaderFindBase, r, m⟩
      (Returned ⟨coreRV64HeaderFindBase, r, m⟩ [(r 2 - 4224#64, 4224)] fun q _ =>
        Found ks name k (q 10)) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerFind
  have object := table.object
  have size := table.size
  have small := table.small
  have count := table.count
  have off := gap (h, 48) (by simp [tableParts])
  rv_run code'
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := List.length_eq_zero_iff.mp (ofNat_zero (by omega) none)
    have head : readLE m (h + 16#64) 8 = 0#64 := table.row.chain
    rv_run code'
    rv_run code'
    rv_run code'
    rv_return
    exact .inl ⟨rfl, List.not_mem_nil⟩
  · rv_run code'
    rw [hashCode_read key, bucket_word table.some table.few]
    refine leads_pause (known := fun heap => Changes [(r 2 - 48#64, 48)] m heap ∧
      readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
      readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
      readLE heap (r 2 - 40#64) 8 = readLE m cell 8 ∧ Host p lib cell heap ∧
      Linked p CoreIndexRV64.image heap)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, host, code⟩ ?_
    rintro heap ⟨changes, s1, s8, s9, s18, sg, host, code⟩
    have same : Frozen p m heap := changes_frozen changes (by simpa using by region)
    have part : Part (r 2 - 48#64, 48) (r 2 - 4224#64, 4224) := by region
    have low : Part (r 2 - 48#64 - 4176#64, 4176) (r 2 - 4224#64, 4224) := by region
    have front (xs : List Word) (y : Word) (ys : List Word) (order : ks = xs ++ y :: ys) :
        Shown p.readable 8 (xs.getLastD (h + 16#64), 8) ∧
          Apart (r 2 - 4224#64, 4224) (xs.getLastD (h + 16#64), 8) ∧
          readLE m (xs.getLastD (h + 16#64)) 8 = y := by
      obtain ⟨own, q, mem, part⟩ := table.front order
      exact ⟨own.toShown, (gap q mem).mono_right part, (table.row.chain.next order).1⟩
    have step : Since H [] [(r 2 - 48#64, 48)] 0 m heap :=
      .changes changes (by simpa using taken_part stackTaken part)
    have table := table.since step same null fun s mem q inside => by
      rw [List.mem_singleton.mp mem]
      exact (gap q inside).mono part
    have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
    have code' := code .headerFind
    have key : Spells (r 11) k.bytes heap := fun j lt =>
      (changes_copy changes (by simpa using keyGap.mono part) j (k.length_val ▸ lt)).trans
        (key j lt)
    have fixed := fixed_copy same guardFixed
    rv_call (leads_headerBefore (h := h) (b := b) (n := n) (ks := ks) (name := name) (k := k)
      (cell := cell) (site := by
        refine ⟨host, code, cover, ?_, ?_, table, fun q mem => (gap q mem).mono ?_, ?_, ?_, ?_⟩ <;>
        first | (simp only [↓readPut]; exact key) | rv_side)) with q out changes1 found
    rcases found with ⟨q10, absent⟩ | ⟨xs, y, ys, order, same, q10⟩
    · rv_run code'
      rv_run code'
      rv_run code'
      rv_return
      exact .inl ⟨rfl, absent⟩
    · obtain ⟨shown, away, value⟩ := front xs y ys order
      have live := host.live (a := xs.getLastD (h + 16#64)) (by region)
      rv_run code'
      refine leads_branch (fun zero => absurd zero live) fun _ => ?_
      rv_run code'
      rv_run code'
      rv_return
      exact .inr ⟨by simp [order], same⟩

end BtcLean.Impl.ISA.RV64.Chain
