import BtcLean.Impl.ISA.RV64.Chain.HeaderFind
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryNew
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.LateRegs
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Regs
import BtcLean.Impl.ISA.RV64.Chain.SealedRun

/-!
  # The search for the previous entry in `AddToBlockIndex` of Core on RV64

  Checked claims:
  * `index_find`: the function finds the entry at the tip of the branch below the header, or
    the branch is empty.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z c : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory}
  {gone : List (Word × Nat)}

/-- The node `a` is that of the tip of the branch, or there is no node and the branch is
empty. -/
def Parent (rest : Branch) (a : Word) : Prop :=
  a = 0#64 ∧ rest = [] ∨ a ≠ 0#64 ∧ rest ≠ [] ∧ rest.tip = a + 40#64

/-- The search finds the tip of the branch. -/
private theorem parent_found (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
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
        exact site.host.null ((site.table.nodes _ mem).shown.read.2 0 (by decide))

/-- The search in the table with a sealed node. -/
private theorem find_sealed {h : Word} {k : Hash256} {S : List (Word × Nat)}
    (table : TableAt (p.sealed S) H h b n ks name m) (host : Host p lib cell m)
    (code : Linked p CoreIndexRV64.image m) (cover : lib.Covers (compareLibrary p))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 4224#64, 4224))
    (away : ∀ s ∈ S, Apart s (r 2 - 4224#64, 4224))
    (taken : H.Owned m (r 2 - 4224#64) 4224)
    (gap : ∀ q ∈ tableParts h b n ks, Apart (r 2 - 4224#64, 4224) q)
    (spelled : Spells (r 11) k.bytes m) (shown : Shown p.readable 1 (r 11, 32))
    (keyGap : Apart (r 2 - 4224#64, 4224) (r 11, 32)) (r10 : r 10 = h) :
    Leads p lib ⟨coreRV64HeaderFindBase, r, m⟩
      (Returned ⟨coreRV64HeaderFindBase, r, m⟩ [(r 2 - 4224#64, 4224)] fun q _ =>
        Found ks name k (q 10)) :=
  leads_unsealed (leads_headerFind host.sealed (linked_sealed code) (sealed_compare cover) link
    (stack.sealed away) table taken gap spelled shown keyGap r10)

set_option maxRecDepth 65536 in
/-- The function looks for the previous header in the table. -/
theorem index_find (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (new : x.hash ∉ ks.map name)
    (made : EntryNew p lib H M b n ks name t x cell r m z c n' ks' gone heap)
    (regs : IndexRegs cell M r u) (u10 : u 10 = z) :
    Leads p lib ⟨coreRV64AddToBlockIndexBase + 334#64, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 362#64) fun v out =>
        EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone (insertCost ks) out ∧
          EntryFields z x out ∧ readLE out (z + 40#64) 8 = z + 8#64 ∧
          readLE out (z + 48#64) 8 = 0#64 ∧ readLE out (z + 56#64) 8 = 0#64 ∧
          readLE out (z + 64#64) 4 = 0#64 ∧ readLE out (z + 128#64) 4 = 0#64 ∧
          readLE out (r 2 - 320#64) 8 = z + 40#64 ∧ LateRegs cell M z r v ∧
          Parent rest (v 10)) := by
  obtain ⟨run, fields, previous, skip, height, status⟩ := made
  obtain ⟨u2, u9, u18, u19, u20, u24, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := run.frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have own := run.own
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have stack := site.stack
  have head := (site.head.frozen run.same)
  have code' := code .addToBlockIndex
  rv_run code'
  have low : Part (r 2 - 4544#64, 4224) (r 2 - 5088#64, 5088) := by region
  refine leads_pause (known := fun e => Changes [(z + 40#64, 8), (z + 180#64, 4),
    (r 2 - 320#64, 8)] heap e ∧ Host p lib cell e ∧ Linked p CoreIndexRV64.image e ∧
    HeaderAt p (r 11) x e ∧ readLE e (z + 40#64) 8 = z + 8#64 ∧
    readLE e (r 2 - 320#64) 8 = z + 40#64)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact⟩ ?_
  rintro e ⟨stores, host, code, head, named, saved⟩
  have same : Frozen p heap e := changes_frozen stores (by
    simpa using ⟨by region, by region, by region⟩)
  have within : ∀ s ∈ [(z + 40#64, 8), (z + 180#64, 4), (r 2 - 320#64, 8)],
      ∃ q ∈ entryParts z r, Part s q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, .tail _ (.head _), by region⟩, ⟨_, .tail _ (.head _), by region⟩,
      ⟨_, .head _, by region⟩⟩
  have run := run.step site (run.stores site stores within) same within
  have area : H.Owned e (r 2 - 5088#64) 4984 := run.late site _ (.head _)
  have taken : H.Owned e (r 2 - 320#64 - 4224#64) 4224 := used_part area (by region)
  have gap : ∀ q ∈ tableParts (M + 480#64) c n' ks', Apart (r 2 - 320#64 - 4224#64, 4224) q :=
    fun q mem => (run.clear (q := (r 2 - 5088#64, 5088)) site.stackTaken (fun s mem =>
      site.gap s (by simp [indexParts, mem])) q mem).mono (by region)
  have away : ∀ s ∈ nodeSeal z, Apart s (r 2 - 320#64 - 4224#64, 4224) := by
    simp only [nodeSeal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨by region, by region⟩
  have ⟨shown, fixed⟩ := head.object
  have key := head.previous
  have table := run.table
  rv_call (find_sealed table host code site.cover.compare (k := x.prevBlockHash)) with
    q out changes found
  have late : ∀ s ∈ [(r 2 - 320#64 - 4224#64, 4224)], ∃ q ∈ entryParts z r, Part s q :=
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  have run := run.step site (run.stores site changes late) (changes_frozen changes
    (by simpa using by region)) late
  have fresh : z ∉ ks := fun mem => run.fresh z (by simp [Hits]) (by
    simpa using site.table.live z mem 0 (by decide))
  refine reached ⟨run, fields.copied ?_ ?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩, parent_found site new run.perm found fresh⟩
  · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region⟩))
      changes (by simpa using by region)
  · exact copy_keep (changes_copy stores (by simpa using ⟨by region, by region, by region⟩))
      changes (by simpa using by region)

end BtcLean.Impl.ISA.RV64.Chain
