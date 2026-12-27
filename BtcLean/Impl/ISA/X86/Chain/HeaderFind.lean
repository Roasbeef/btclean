import BtcLean.Impl.ISA.RV64.Chain.HeaderFind
import BtcLean.Impl.ISA.X86.Chain.HeaderBefore

/-!
  # The lookup in the header table in Core on x86-64

  Checked claims:
  * `leads_headerFind`: `find` returns the node with the block hash, or zero if the
    table has no such node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host BeforeSite Probing leads_headerBefore leads_headerFind
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {ok : Word → Prop} {H : Heap ok} {h b fs : Word}
  {n : Nat} {ks : List Word} {name : Word → Hash256} {k : Hash256} {m : Memory} {r : Nat → Word}
  {f : Flags}

set_option maxRecDepth 65536 in
/-- `find` returns the node with the block hash at RSI in the table RDI. -/
theorem leads_headerFind (host : Host p lib fs) (code : Linked p CoreIndexAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (table : TableAt (user p) H h b n ks name m) (stackTaken : H.Owned m (r 4 - 56#64) 56)
    (gap : ∀ q ∈ tableParts h b n ks, Apart (r 4 - 56#64, 56) q)
    (key : Spells (r 6) k.bytes m) (shown : Shown (reads p) 1 (r 6, 32))
    (keyGap : Apart (r 4 - 56#64, 56) (r 6, 32)) (r7 : r 7 = h) :
    Leads p lib ⟨coreAMD64HeaderFindBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64HeaderFindBase, r, f, m, fs⟩ [(r 4 - 56#64, 56)] fun q _ =>
        Found ks name k (q 0)) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .headerFind
  have object : Owned (reads p) (writes p) 8 (h, 56) := table.object
  have size := table.size
  have small := table.small
  have count := table.count
  have off := gap (h, 48) (by simp [tableParts])
  have divides := bucket_divides table.some table.few
  x_run code' 96
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := List.length_eq_zero_iff.mp (ofNat_zero (by omega) none)
    have head : readLE m (h + 16#64) 8 = 0#64 := table.row.chain
    x_run code' 96
    x_run code'
    x_run code'
    x_return
    exact .inl ⟨rfl, List.not_mem_nil⟩
  · have hash := hashCode_read key
    x_run code' 96
    simp only [bucket_umod table.some table.few]
    refine leads_pause (known := fun heap => Changes [(r 4 - 32#64, 32)] m heap ∧
      readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8 ∧
      readLE heap (r 4 - 32#64) 8 = 2234799#64 ∧ Linked p CoreIndexAMD64.image heap)
      ⟨by region, by x_fact, by x_fact, ‹_›⟩ ?_
    rintro heap ⟨changes, sg, back, code⟩
    have same : Frozen (user p) m heap :=
      changes_frozen (p := user p) changes (by simpa using by region)
    have part : Part (r 4 - 32#64, 32) (r 4 - 56#64, 56) := by region
    have low : Part (r 4 - 56#64, 24) (r 4 - 56#64, 56) := by region
    have front (xs : List Word) (y : Word) (ys : List Word) (order : ks = xs ++ y :: ys) :
        Owned (reads p) (writes p) 8 (xs.getLastD (h + 16#64), 8) ∧
          Apart (r 4 - 56#64, 56) (xs.getLastD (h + 16#64), 8) ∧
          readLE m (xs.getLastD (h + 16#64)) 8 = y := by
      obtain ⟨own, q, mem, part⟩ := table.front order
      exact ⟨own, (gap q mem).mono_right part, (table.row.chain.next order).1⟩
    have step : Since H [] [(r 4 - 32#64, 32)] 0 m heap :=
      .changes changes (by simpa using used_part stackTaken part)
    have table := table.since step same (fun zero => null zero.2) fun s mem q inside => by
      rw [List.mem_singleton.mp mem]
      exact (gap q inside).mono part
    have code' := code .headerFind
    have key : Spells (r 6) k.bytes heap := fun j lt =>
      (changes_copy changes (by simpa using keyGap.mono part) j (k.length_val ▸ lt)).trans
        (key j lt)
    have fixed := fixed_copy (p := user p) same guardFixed
    x_call (leads_headerBefore (h := h) (b := b) (n := n) (ks := ks) (name := name) (k := k)
      (site := by
        refine ⟨host, code, ?_, ?_, ?_, ?_, table, fun q mem => (gap q mem).mono ?_, ?_, ?_, ?_⟩
        all_goals first | (simp only [↓readPut]; exact key) | x_side)) with q out changes1 found
    have code' := code .headerFind
    rcases found with ⟨q0, absent⟩ | ⟨xs, y, ys, order, same, q0⟩
    · x_run code' 96
      x_run code'
      x_run code'
      x_return
      exact .inl ⟨rfl, absent⟩
    · obtain ⟨own, away, value⟩ := front xs y ys order
      have live := host.live (a := xs.getLastD (h + 16#64)) (by region)
      x_run code' 96
      refine leads_branch (fun zero => absurd zero live) fun _ => ?_
      x_run code' 96
      x_run code'
      x_run code'
      x_return
      exact .inr ⟨by simp [order], same⟩

end BtcLean.Impl.ISA.X86.Chain
