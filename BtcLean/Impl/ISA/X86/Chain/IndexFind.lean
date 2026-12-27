import BtcLean.Impl.ISA.RV64.Chain.IndexFind
import BtcLean.Impl.ISA.X86.Chain.HeaderFind
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryNew
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SealedRun

/-!
  # The search for the previous entry in `AddToBlockIndex` of Core on x86-64

  Checked claims:
  * `index_find`: the function finds the entry at the tip of the branch below the header, or
    the branch is empty.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite IndexRegs
  insertParts entryParts EntryRun EntryNew LateRegs leads_headerFind leads_pause handed_back Handed
  Reached reached leads_unsealed linked_sealed sealed_bytes Host.sealed
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {f g : Flags}
  {gone : List (Word × Nat)}

/-- The search finds the tip of the branch. -/
private theorem parent_found (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name) (perm : ks'.Perm (z :: ks)) {a : Word}
    (found : Found ks' (Function.update name z x.hash) x.prevBlockHash a)
    (fresh : z ∉ ks) : Parent rest a := by
  have other (y : Word) (mem : y ∈ ks) : Function.update name z x.hash y = name y :=
    Function.update_of_ne (by rintro rfl; exact fresh mem) ..
  rcases found with ⟨none, out⟩ | ⟨mem, named⟩
  · refine .inl ⟨none, ?_⟩
    rcases site.parent new with ⟨_, _, empty⟩ | ⟨y, mem, eq, _⟩
    · exact empty
    · exact absurd (List.mem_map.mpr ⟨y, perm.mem_iff.mpr (.tail _ mem), (other y mem).trans eq⟩)
        out
  · rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | mem
    · rw [Function.update_self] at named
      rcases site.parent new with ⟨proper, _⟩ | ⟨y, inside, eq, _⟩
      · exact absurd named proper
      · exact absurd (List.mem_map.mpr ⟨y, inside, eq.trans named.symm⟩) new
    · rw [other a mem] at named
      rcases site.parent new with ⟨_, out, _⟩ | ⟨y, inside, eq, tip, some⟩
      · exact absurd (List.mem_map.mpr ⟨a, mem, named⟩) out
      · obtain rfl := List.inj_on_of_nodup_map site.table.distinct mem inside (named.trans eq.symm)
        refine .inr ⟨?_, some, tip⟩
        rintro rfl
        exact site.host.null ((site.table.nodes _ mem).shown.read.2 0 (by decide)).2

/-- The search in the table with a sealed node. -/
private theorem find_sealed {h : Word} {k : Hash256} {S : List (Word × Nat)}
    (table : TableAt ((user p).sealed S) H h b n ks name m) (host : Host p lib fs)
    (code : Linked p CoreIndexAMD64.image m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 56#64, 56)) (top : Shown (reads p) 8 (r 4, 8))
    (away : ∀ s ∈ S, Apart s (r 4 - 56#64, 56)) (taken : H.Owned m (r 4 - 56#64) 56)
    (gap : ∀ q ∈ tableParts h b n ks, Apart (r 4 - 56#64, 56) q)
    (spelled : Spells (r 6) k.bytes m) (shown : Shown (reads p) 1 (r 6, 32))
    (keyGap : Apart (r 4 - 56#64, 56) (r 6, 32)) (r7 : r 7 = h) :
    Leads p lib ⟨coreAMD64HeaderFindBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64HeaderFindBase, r, f, m, fs⟩ [(r 4 - 56#64, 56)] fun q _ =>
        Found ks name k (q 0)) := by
  have stack : Owned (reads (p.sealed S)) (writes (p.sealed S)) 16 (r 4 - 56#64, 56) := by
    have own := Owned.sealed (p := user p) stack away
    rwa [← user_sealed] at own
  rw [← user_sealed] at table
  exact leads_unsealed (leads_headerFind host.sealed (linked_sealed code) link df stack top table
    taken gap spelled shown keyGap r7)

set_option maxRecDepth 65536 in
/-- The function looks for the previous header in the table. -/
theorem index_find (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name)
    (made : EntryNew p lib H M b n ks name t x fs r m z c n' ks' gone heap)
    (regs : IndexRegs M r u) (u5 : u 5 = r 6) (u0 : u 0 = z) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 374#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 417#64) fs fun v out =>
        EntryRun p lib H M b n ks name t x fs r m z c n' ks' gone (insertCost ks) out ∧
          EntryFields z x out ∧ readLE out (z + 40#64) 8 = z + 8#64 ∧
          readLE out (z + 48#64) 8 = 0#64 ∧ readLE out (z + 56#64) 8 = 0#64 ∧
          readLE out (z + 64#64) 4 = 0#64 ∧ readLE out (z + 128#64) 4 = 0#64 ∧
          readLE out (r 4 - 272#64) 8 = z + 40#64 ∧ LateRegs M z r v ∧
          Parent rest (v 0)) := by
  obtain ⟨run, fields, previous, skip, height, status⟩ := made
  obtain ⟨u4, u12, u14, u15, df⟩ := regs
  have host := site.host
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have own := run.own
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have head := (site.head.frozen run.same)
  have code' := run.frame.code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun e => Changes [(z + 40#64, 8), (z + 180#64, 4),
    (r 4 - 272#64, 8), (r 4 - 304#64, 8)] heap e ∧ HeaderAt (user p) (r 6) x e ∧
    readLE e (z + 40#64) 8 = z + 8#64 ∧ readLE e (r 4 - 272#64) 8 = z + 40#64 ∧
    readLE e (r 4 - 304#64) 8 = 2192705#64)
    ⟨by region, by assumption, by x_fact, by x_fact, by x_fact⟩ ?_
  clear head code'
  rintro e ⟨stores, head, named, saved, ret⟩
  have same : Frozen (user p) heap e := changes_frozen (p := user p) stores (by
    simpa using ⟨by region, by region, by region, by region⟩)
  have within : ∀ s ∈ [(z + 40#64, 8), (z + 180#64, 4), (r 4 - 272#64, 8), (r 4 - 304#64, 8)],
      ∃ q ∈ entryParts z r, Part s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, .tail _ (.head _), by region⟩, ⟨_, .tail _ (.head _), by region⟩,
      ⟨_, .head _, by region⟩, ⟨_, .head _, by region⟩⟩
  have run := run.step site (run.stores site stores within) same within
  have area : H.Owned e (r 4 - 4568#64) 4504 := run.late site _ (.head _)
  have taken : H.Owned e (r 4 + 18446744073709551312#64 - 56#64) 56 := used_part area (by region)
  have gap : ∀ q ∈ tableParts (M + 480#64) c n' ks',
      Apart (r 4 + 18446744073709551312#64 - 56#64, 56) q :=
    fun q mem => (run.clear (q := (r 4 - 4568#64, 4576)) site.stackTaken (fun s mem =>
      site.gap s (by simp [indexParts, mem])) q mem).mono (by region)
  have away : ∀ s ∈ nodeSeal z, Apart s (r 4 + 18446744073709551312#64 - 56#64, 56) := by
    simp only [nodeSeal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨by region, by region⟩
  have ⟨shown, fixed⟩ := head.object.user
  have key := head.previous
  have table := run.table
  have code := run.frame.code
  x_call (find_sealed table host code (k := x.prevBlockHash)) with q out changes found
  have late : ∀ s ∈ [(r 4 + 18446744073709551256#64, 56)],
      ∃ q ∈ entryParts z r, Part s q :=
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  have run := run.step site (run.stores site changes late) (changes_frozen (p := user p) changes
    (by simpa using by region)) late
  have fresh : z ∉ ks := fun mem => run.fresh z (by simp [Hits]) (by
    simpa using site.table.live z mem 0 (by decide))
  refine .done ⟨rfl, rfl, run, fields.copied ?_ ?_, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by constructor <;> x_fact, parent_found site new run.perm found fresh⟩
  · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region,
      by region⟩)) changes (by simpa using by region)
  · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region,
      by region⟩)) changes (by simpa using by region)

end BtcLean.Impl.ISA.X86.Chain
