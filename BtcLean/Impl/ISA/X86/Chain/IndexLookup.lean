import BtcLean.Impl.ISA.X86.Chain.BlockHash
import BtcLean.Impl.ISA.X86.Chain.HeaderBefore
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Site

/-!
  # The start and the end of `AddToBlockIndex` in Core on x86-64

  The function hashes the header and searches the hash in the table of all headers. If the
  table has it, the function returns the entry.

  Checked claims:
  * `index_lookup`: the function goes on exactly if the hash is new.
  * `index_exit`: the function returns the entry in RBX.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite
  leads_headerBefore leads_pause handed_back BeforeSite Handed
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word} {x : BlockHeader}
  {rest : Branch} {r u : Nat → Word} {m heap : Memory} {f g : Flags}

/-- The ranges that the function may change, apart from new blocks. -/
def indexRanges (M b : Word) (n : Nat) (ks : List Word) (t : Shape) (r : Nat → Word) :
    List (Word × Nat) := (r 4 - 4568#64, 4568) :: (r 2, 8) :: indexParts M b n ks t

set_option maxRecDepth 65536 in
/-- The return of the function. -/
theorem index_exit {out : (Nat → Word) → Memory → Prop} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4568)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : IndexFrame p fs r m heap) (u4 : u 4 = r 4 - 296#64) (df : Forward u)
    (since : H.Keeps (indexRanges M b n ks t r) m heap) (result : ∀ q, q 0 = u 3 → out q heap) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 129#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64AddToBlockIndexBase, r, f, m, fs⟩ (indexRanges M b n ks t r) out) := by
  have ⟨code, _, _, _, _, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .addToBlockIndex
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) since (result _ (by x_fact))

set_option maxRecDepth 65536 in
/-- The function looks for the hash of the header. -/
theorem index_lookup (site : IndexSite p lib H M b n ks name t key x rest best fs r m) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase, r, f, m, fs⟩ fun s => s.fsBase = fs ∧
      IndexFrame p fs r m s.mem ∧ Frozen (user p) m s.mem ∧
        Changes [(r 4 - 4568#64, 4568)] m s.mem ∧ s.regs 4 = r 4 - 296#64 ∧ Forward s.regs ∧
        (s.pc = coreAMD64AddToBlockIndexBase + 129#64 ∧
            (∃ y ∈ ks, name y = x.hash ∧ s.regs 3 = y + 40#64) ∨
          s.pc = coreAMD64AddToBlockIndexBase + 176#64 ∧ x.hash ∉ ks.map name ∧
            IndexRegs M r s.regs ∧ s.regs 5 = r 6 ∧
            readLE s.mem (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash) ∧
            s.regs 13 = hashCode x.hash ∧ Spells (r 4 - 264#64) x.hash.bytes s.mem) := by
  obtain ⟨host, code, header, uint, hasher, ones, one, cover, link, df, stack, top, stackTaken,
    table, more, set, setGap, slot, slotTaken, slotValue, bestWork, slotGap, gap, head, chain,
    small, parent, proper, r7, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun heap => Changes [(r 4 - 304#64, 304)] m heap ∧
    readLE heap (r 4 - 304#64) 8 = 2192358#64 ∧
    IndexFrame p fs r m heap ∧ Linked p hasherImage heap ∧ HeaderAt (user p) (r 6) x heap)
    ⟨by region, by x_fact, ?_, hasher, head⟩ ?_
  · constructor <;> first | assumption | x_fact
  clear code code' header uint ones one hasher head
  rintro heap ⟨stores, ret, frame, hasher, head⟩
  have same : Frozen (user p) m heap :=
    changes_frozen (p := user p) stores (by simpa using by region)
  x_call (leads_blockHash (x := x) host cover.sha (hasher := hasher) (code := frame.header)
    (header := by simp only [↓readPut]; exact head)) with q out changes result
  obtain ⟨_, spelled⟩ := result
  have spelled : Spells (r 4 - 264#64) x.hash.bytes out := by
    rwa [show r 4 - 264#64 = r 4 + 18446744073709551352#64 by bv_omega]
  have same1 : Frozen (user p) heap out :=
    changes_frozen (p := user p) changes (by simpa using ⟨by region, by region⟩)
  have frame := frame.copied host same1
    (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have all : Changes [(r 4 - 4568#64, 4568)] m out :=
    (changes_parts stores (by simpa using by region)).trans (changes_parts changes (by
      simpa using ⟨by region, by region⟩))
  have low : Part (r 4 - 4568#64, 4568) (r 4 - 4568#64, 4576) := .head (by decide)
  have step : Since H [] _ 0 m out := .changes all (by simpa using used_part stackTaken low)
  have tableGap (q : Word × Nat) (mem : q ∈ tableParts (M + 480#64) b n ks) :
      Apart (r 4 - 4568#64, 4568) q := (gap q (by simp [indexParts, mem])).mono low
  have front (xs : List Word) (y : Word) (ys : List Word) (order : ks = xs ++ y :: ys) :
      Owned (reads p) (writes p) 8 (xs.getLastD (M + 480#64 + 16#64), 8) ∧
        Apart (r 4 - 4568#64, 4568) (xs.getLastD (M + 480#64 + 16#64), 8) ∧
        readLE m (xs.getLastD (M + 480#64 + 16#64)) 8 = y := by
    obtain ⟨own, q, mem, part⟩ := table.front order
    exact ⟨own, (tableGap q mem).mono_right part, (table.row.chain.next order).1⟩
  have code' := frame.code .addToBlockIndex
  have count : readLE out (M + 488#64) 8 = BitVec.ofNat 64 n := by
    have table := table.since step same (fun zero => null zero.2) fun s mem q inside => by
      rw [List.mem_singleton.mp mem]
      exact tableGap q inside
    have := table.count
    rwa [BitVec.add_assoc] at this
  have object : Owned (reads p) (writes p) 8 (M + 480#64, 56) := table.object
  have divides := bucket_divides table.some table.few
  have hash := hashCode_read spelled
  x_run code'
  simp only [bucket_umod table.some table.few] at same ⊢
  refine leads_pause (known := fun mid => Changes [(r 4 - 304#64, 24)] out mid ∧
    readLE mid (r 4 - 304#64) 8 = 2192400#64 ∧
    readLE mid (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash) ∧ Frozen (user p) m mid)
    ⟨by region, by x_fact, by x_fact, same⟩ ?_
  clear code'
  clear same
  rintro mid ⟨stores1, ret1, index, same⟩
  have same2 : Frozen (user p) out mid :=
    changes_frozen (p := user p) stores1 (by simpa using by region)
  have frame := frame.copied host same2 (changes_copy stores1 (by simpa using by region))
  have all := all.trans (changes_parts stores1 (by simpa using by region))
  have spelled : Spells (r 4 - 264#64) x.hash.bytes mid :=
    spells_across spelled stores1 x.hash.length_val (clear_cons (by region) clear_nil)
  have step : Since H [] _ 0 m mid := .changes all (by simpa using used_part stackTaken low)
  have table := table.since step same (fun zero => null zero.2) fun s mem q inside => by
    rw [List.mem_singleton.mp mem]
    exact tableGap q inside
  have code := frame.code
  have place : r 4 + 18446744073709551352#64 = r 4 - 264#64 := by bv_omega
  x_call (leads_headerBefore (h := M + 480#64) (b := b) (n := n) (ks := ks) (name := name)
    (k := x.hash) (site := by
      refine ⟨host, code, ?_, ?_, ?_, ?_, table, fun q mem => (tableGap q mem).mono ?_, ?_, ?_,
        ?_⟩ <;> first
          | (simp only [↓readPut, place]; exact spelled)
          | x_side)) with q' fin changes1 found
  have same3 : Frozen (user p) mid fin :=
    changes_frozen (p := user p) changes1 (by simpa using by region)
  have frame := frame.copied host same3 (changes_copy changes1 (by simpa using by region))
  have all := all.trans (changes_parts changes1 (by simpa using by region))
  have spelled : Spells (r 4 - 264#64) x.hash.bytes fin :=
    spells_across spelled changes1 x.hash.length_val (clear_cons (by region) clear_nil)
  have index : readLE fin (r 4 - 288#64) 8 = BitVec.ofNat 64 (bucketOf n x.hash) := by x_fact
  have code' := frame.code .addToBlockIndex
  have q4 : q' 4 = r 4 - 296#64 := by x_fact
  have df : Forward q' := by x_fact
  rcases found with ⟨q0, absent⟩ | ⟨xs, y, ys, order, same', q0⟩
  · have regs : IndexRegs M r q' := by constructor <;> x_fact
    have q5 : q' 5 = r 6 := by x_fact
    have q13 : q' 13 = hashCode x.hash := by x_fact
    x_run code' 176
    exact .done ⟨rfl, frame, same, all, by x_fact, by x_fact, .inr ⟨rfl, absent,
      by constructor <;> x_fact, by x_fact, index, by x_fact, spelled⟩⟩
  · obtain ⟨own, away, value⟩ := front xs y ys order
    have live := host.live (a := xs.getLastD (M + 480#64 + 16#64)) (by region)
    have node := (table.nodes y (by simp [order])).shown
    have node : Shown (reads p) 8 (y, 200) := node
    have some := host.live (a := y) (by region)
    rw [BitVec.add_assoc, show 480#64 + 16#64 = 496#64 from rfl] at own away value live
    x_run code' 176
    refine leads_branch (fun zero => absurd zero live) fun _ => ?_
    x_run code' 176
    refine leads_branch (fun zero => absurd zero some) fun _ => ?_
    x_run code' 129
    exact .done ⟨rfl, frame, same, all, by x_fact, by x_fact, .inl ⟨rfl, y, by simp [order],
      same', by x_fact⟩⟩

end BtcLean.Impl.ISA.X86.Chain
