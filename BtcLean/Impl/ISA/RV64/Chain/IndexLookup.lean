import BtcLean.Impl.ISA.RV64.Chain.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.HeaderBefore
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Site

/-!
  # The start and the end of `AddToBlockIndex` in Core on RV64

  The function hashes the header and searches the hash in the table of all headers. If the
  table has it, the function returns the entry.

  Checked claims:
  * `index_lookup`: the function goes on exactly if the hash is new.
  * `index_exit`: the function returns the entry in register 21.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word} {x : BlockHeader}
  {rest : Branch} {r u : Nat → Word} {m heap : Memory}

/-- The ranges that the function may change, apart from new blocks. -/
def indexRanges (M b : Word) (n : Nat) (ks : List Word) (t : Shape) (r : Nat → Word) :
    List (Word × Nat) := (r 2 - 5088#64, 5088) :: (r 12, 8) :: indexParts M b n ks t

set_option maxRecDepth 65536 in
/-- The return of the function. -/
theorem index_exit {out : (Nat → Word) → Memory → Prop} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 5088#64, 5088))
    (frame : IndexFrame p lib cell r heap) (u2 : u 2 = r 2 - 320#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4, 26, 27] u r) (since : H.Keeps (indexRanges M b n ks t r) m heap)
    (result : ∀ q, q 10 = u 21 → out q heap) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 100#64, u, heap⟩
      (Handed H ⟨coreRV64AddToBlockIndexBase, r, m⟩ (indexRanges M b n ks t r) out) := by
  have ⟨host, code, _, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .addToBlockIndex
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) since (result _ (by rv_fact))

set_option maxRecDepth 65536 in
/-- The function looks for the hash of the header. -/
theorem index_lookup (site : IndexSite p lib H M b n ks name t key x rest best cell r m) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase, r, m⟩ fun s =>
      IndexFrame p lib cell r s.mem ∧ Linked p hasherImage s.mem ∧ Frozen p m s.mem ∧
        Changes [(r 2 - 5088#64, 5088)] m s.mem ∧ s.regs 2 = r 2 - 320#64 ∧ s.regs 20 = cell ∧
        Keeps [3, 4, 26, 27] s.regs r ∧
        (s.pc = coreRV64AddToBlockIndexBase + 100#64 ∧
            (∃ y ∈ ks, name y = x.hash ∧ s.regs 21 = y + 40#64) ∨
          s.pc = coreRV64AddToBlockIndexBase + 142#64 ∧ x.hash ∉ ks.map name ∧
            IndexRegs cell M r s.regs ∧ s.regs 25 = r 2 - 296#64 ∧
            s.regs 22 = BitVec.ofNat 64 (bucketOf n x.hash) ∧ s.regs 23 = hashCode x.hash ∧
            Spells (r 2 - 296#64) x.hash.bytes s.mem) := by
  obtain ⟨host, code, header, uint, hasher, cover, link, stack, stackTaken, table, more, set,
    setGap, slot, slotTaken, slotValue, bestWork, slotGap, gap, head, chain, small, parent, proper,
    r10, room⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .addToBlockIndex
  rv_run code'
  have frame : Part (r 2 - 320#64, 320) (r 2 - 5088#64, 5088) := by region
  refine leads_pause (known := fun heap => Changes [(r 2 - 320#64, 320)] m heap ∧
    IndexFrame p lib cell r heap ∧ Linked p hasherImage heap ∧ HeaderAt p (r 11) x heap)
    ⟨by region, ?_, hasher, head⟩ ?_
  · constructor <;> first | assumption | rv_fact
  rintro heap ⟨stores, saved, hasher, head⟩
  have ⟨host, _, header, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have same : Frozen p m heap := changes_frozen stores (by simpa using by region)
  rv_call leads_blockHash host header cover.sha hasher (x := x) with q out changes result
  obtain ⟨_, spelled⟩ := result
  have spelled' : Spells (r 2 - 296#64) x.hash.bytes out := by
    rwa [show r 2 - 296#64 = r 2 + 18446744073709551320#64 by bv_omega]
  have saved := saved.copied (changes_frozen changes (by simpa using ⟨by region, by region⟩))
    (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have all : Changes [(r 2 - 5088#64, 5088)] m out :=
    (changes_parts stores (by simpa using frame)).trans (changes_parts changes (by
      simpa using ⟨by region, by region⟩))
  have step : Since H [] _ 0 m out := .changes all (by simpa using stackTaken)
  have tableGap (q : Word × Nat) (mem : q ∈ tableParts (M + 480#64) b n ks) :
      Apart (r 2 - 5088#64, 5088) q := gap q (by simp [indexParts, mem])
  have front (xs : List Word) (y : Word) (ys : List Word) (order : ks = xs ++ y :: ys) :
      Owned p.readable p.writable 8 (xs.getLastD (M + 480#64 + 16#64), 8) ∧
        Apart (r 2 - 5088#64, 5088) (xs.getLastD (M + 480#64 + 16#64), 8) ∧
        readLE m (xs.getLastD (M + 480#64 + 16#64)) 8 = y := by
    obtain ⟨own, q, mem, part⟩ := table.front order
    exact ⟨own, (tableGap q mem).mono_right part, (table.row.chain.next order).1⟩
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have null := host.null
  have table := table.since step same null fun s mem q inside => by
    rw [List.mem_singleton.mp mem]
    exact tableGap q inside
  have code' := code .addToBlockIndex
  have count := table.count
  have object := table.object
  rv_run code'
  rw [hashCode_read spelled, bucket_word table.some table.few]
  rv_call (leads_headerBefore (h := M + 480#64) (b := b) (n := n) (ks := ks) (name := name)
    (k := x.hash) (cell := cell) (site := by
      refine ⟨host, code, cover.compare, ?_, ?_, table, fun q mem => (tableGap q mem).mono ?_,
        ?_, ?_, ?_⟩ <;>
      first | (simp only [↓readPut]; exact spelled) | rv_side)) with q' fin changes1 found
  have last := changes_frozen (p := p) changes1 (by simpa using by region)
  have saved := saved.copied last (changes_copy changes1 (by simpa using by region))
  have all := all.trans (changes_parts changes1 (by simpa using by region))
  rcases found with ⟨q10, absent⟩ | ⟨xs, y, ys, order, same', q10⟩
  · rv_run code'
    have key : Spells (r 2 - 296#64) x.hash.bytes fin :=
      spells_across spelled' changes1 x.hash.length_val (clear_cons (by region) clear_nil)
    have regs : IndexRegs cell M r q' := by constructor <;> rv_fact
    have v25 : q' 25 = r 2 - 296#64 := by rv_fact
    have v22 : q' 22 = BitVec.ofNat 64 (bucketOf n x.hash) := by rv_fact
    have v23 : q' 23 = hashCode x.hash := by rv_fact
    exact .done ⟨saved, by assumption, by assumption, all, regs.u2, regs.u20, regs.kept,
      .inr ⟨rfl, absent, regs, v25, v22, v23, key⟩⟩
  · obtain ⟨own, away, value⟩ := front xs y ys order
    have live := host.live (a := xs.getLastD (M + 480#64 + 16#64)) (by region)
    have node := (table.nodes y (by simp [order])).shown
    have some := host.live (a := y) (by region)
    rw [BitVec.add_assoc, show 480#64 + 16#64 = 496#64 from rfl] at own away value live
    rv_run code'
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    rv_run code'
    refine leads_branch (fun zero => absurd zero some) fun _ => ?_
    rv_run code' 100
    have v2 : q' 2 = r 2 - 320#64 := by rv_fact
    have v20 : q' 20 = cell := by rv_fact
    have kept : Keeps [3, 4, 26, 27] q' r := by rv_keeps
    refine .done ?_
    dsimp only
    exact ⟨saved, by assumption, by assumption, all, by rv_fact, by rv_fact, by rv_keeps,
      .inl ⟨rfl, y, by simp [order], same', by rv_fact⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
