import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Renamed
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryNew
import BtcLean.Impl.ISA.RV64.Chain.IndexNode

/-!
  # The new node goes into the header table of Core on RV64

  Checked claims:
  * `index_insert`: after the insertion the table holds the new node, and the fields of the
    new index entry are as before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M b best cell z : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word} {x : BlockHeader}
  {rest : Branch} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function adds the node to the table. -/
theorem index_insert (site : IndexSite p lib H M b n ks name t key x rest best cell r m)
    (new : x.hash ∉ ks.map name) (node : NodeMade p lib H cell z x r m heap)
    (regs : IndexRegs cell M r u) (u1 : u 1 = coreRV64AddToBlockIndexBase + 334#64)
    (u10 : u 10 = M + 480#64) (u11 : u 11 = BitVec.ofNat 64 (bucketOf n x.hash))
    (u12 : u 12 = hashCode x.hash) (u13 : u 13 = z) (u14 : u 14 = 1#64) :
    Leads p lib ⟨coreRV64HeaderInsertBase, u, heap⟩
      (Reached (coreRV64AddToBlockIndexBase + 334#64) fun v out => ∃ c n' ks' gone,
        EntryNew p lib H M b n ks name t x cell r m z c n' ks' gone out ∧
          IndexRegs cell M r v ∧ v 10 = z) := by
  obtain ⟨frame, same, since, own, live, fresh, hash, fields, previous, skip, height, status⟩ :=
    node
  obtain ⟨u2, u9, u18, u19, u20, u24, kept⟩ := regs
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := frame
  have taken := since.owned site.stackTaken
  have low : Part (r 2 - 4560#64, 4240) (r 2 - 5088#64, 5088) := by region
  have nodeStack : Apart (r 2 - 5088#64, 5088) (z, 200) := (fresh.apart site.stackTaken).symm
  have stack := site.stack
  have tableGap (q : Word × Nat) (mem : q ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks) :
      Apart (r 2 - 5088#64, 5088) q := site.gap q (by
        simp only [indexParts, List.mem_cons, List.mem_append] at mem ⊢
        tauto)
  have used (q : Word × Nat) (mem : q ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks) :
      H.Owned m q.1 q.2 := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.table.taken
    · exact site.table.used q mem
  have nodeGap (q : Word × Nat) (mem : q ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks) :
      Apart (z, 200) q := fresh.apart (used q mem)
  have other (y : Word) (mem : y ∈ ks) : Function.update name z x.hash y = name y :=
    Function.update_of_ne (fun eq => by
      subst eq
      exact absurd (nodeGap (y, 200) (by simp [tableParts, mem])) (apart_ne · (by decide)
        (by decide) rfl)) ..
  have names : ks.map (Function.update name z x.hash) = ks.map name := List.map_congr_left other
  have table : TableAt p H (M + 480#64) b n ks (Function.update name z x.hash) heap :=
    (site.table.since since same site.host.null fun s mem q inside => by
      rw [List.mem_singleton.mp mem]
      exact tableGap q (.tail _ inside)).renamed other
  have add : AddSite p lib H (M + 480#64) b n ks (Function.update name z x.hash) z cell u heap := {
    host := host
    code := code
    heaps := site.cover.heaps
    bytes := host.bytes
    growth := site.cover.growth
    link := by rw [u1]; decide
    stack := by
      rw [u2, BitVec.sub_sub]
      region
    stackTaken := by
      rw [u2, BitVec.sub_sub]
      exact used_part taken low
    table := table
    more := site.more
    gap := fun q mem => by
      rw [u2, BitVec.sub_sub]
      exact (tableGap q mem).mono low
    own := by region
    live := live
    nodeStack := by
      rw [u2, BitVec.sub_sub]
      exact nodeStack.mono low
    nodeGap := nodeGap
    key := by rwa [Function.update_self]
    fresh := by rwa [Function.update_self, names]
    r10 := u10
    r11 := by rwa [Function.update_self]
    r12 := by rwa [Function.update_self]
    r13 := u13
    r14 := u14
    room := by
      obtain ⟨k, room⟩ := site.room
      refine since.left ⟨k + 1, ?_⟩
      rw [show k + 1 + (1 + units (8 * (4 * ks.length + 32))) =
        k + (units (8 * (4 * ks.length + 32)) + 2) by omega]
      exact room }
  have keep := host.keep
  rv_heap (leads_headerInsert add) with q out same1 kept1
    ⟨q10, c, n', ks', gone, perm, old, array, inserted, table1⟩
  have copy (a : Word) (k : Nat) (own : H.Owned heap a k)
      (first : Apart (r 2 - 5088#64, 4768) (a, k))
      (links : ∀ q ∈ linkParts (M + 480#64) b n ks, Apart q (a, k)) (next : Apart (z, 8) (a, k))
      (code : Apart (z + 192#64, 8) (a, k)) : Copy heap out a a k := by
    refine keeps_copy kept1 own fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem]
        exact links _ (.tail _ (.head _))
    · simp only [addRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | mem
      · rw [u2, BitVec.sub_sub]
        exact first.mono (by region)
      · exact links _ (.head _)
      · exact links _ (.tail _ (.head _))
      · exact next
      · exact code
      · exact links _ (.tail _ (.tail _ mem))
  have linkGap (q : Word × Nat) (mem : q ∈ linkParts (M + 480#64) b n ks) :
      ∃ a ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks, Part q a := by
    obtain ⟨a, mem, part⟩ := link_part mem
    exact ⟨a, .tail _ mem, part⟩
  have node := H.inside heap z 200 live
  have entry : Copy heap out (z + 8#64) (z + 8#64) 184 := by
    refine copy _ _ (used_part node (by region)) ?_ (fun q mem => ?_) (by region) (by region)
    · exact (nodeStack.mono (by region)).mono_right (by region)
    · obtain ⟨a, inside, part⟩ := linkGap q mem
      exact ((nodeGap a inside).symm.mono part).mono_right (by region)
  have saves : Copy heap out (r 2 - 104#64) (r 2 - 104#64) 104 := by
    refine copy _ _ (used_part taken (by region)) (by region) (fun q mem => ?_) ?_ ?_
    · obtain ⟨a, inside, part⟩ := linkGap q mem
      exact ((tableGap a inside).symm.mono part).mono_right (by region)
    · exact (nodeStack.symm.mono (by region)).mono_right (by region)
    · exact (nodeStack.symm.mono (by region)).mono_right (by region)
  have frame := frame.copied same1 saves
  have alive : H.block out z 200 := inserted.blocks z 200 (by decide) (by
      rintro rfl
      exact host.null (own.read.2 0 (by decide))) live fun a mem => by
    have some := site.table.some
    rcases old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem]
        exact apart_ne (nodeGap (b, 8 * n) (by simp [tableParts])) (by decide) (by omega)
  have whole : Since H gone (wroteParts M b n ks t r) (insertCost ks) m out := by
    have first := since.parts (T := wroteParts M b n ks t r) fun q mem => ⟨_, .head _, by
      rw [List.mem_singleton.mp mem]
      region⟩
    refine first.front inserted fun q mem => ?_
    simp only [addRanges, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | mem
    · refine .inl ⟨_, .head _, ?_⟩
      rw [u2, BitVec.sub_sub]
      region
    · exact .inl ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
    · exact .inl ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩
    · exact .inr fun a hit => fresh a ((show Part (z, 8) (z, 200) by region) a hit)
    · exact .inr fun a hit => fresh a ((show Part (z + 192#64, 8) (z, 200) by region) a hit)
    · exact .inl ⟨q, by simp only [wroteParts, linkParts, List.mem_cons, List.mem_append]; tauto,
        .refl⟩
  refine reached ⟨c, n', ks', gone, ⟨⟨frame, same, own, alive, fresh, perm, old,
    array.imp_right (·.since since), whole, table1 (nodeSeal z) (fun s mem => ?_) fun _ mem => mem⟩,
    fields.copied ?_ ?_, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, q10⟩
  · simp only [nodeSeal, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> region
  · have := copy_slice (o := 104) (k := 16) entry (by decide)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 104 = 112#64 from rfl] at this
  · have := copy_slice (o := 124) (k := 48) entry (by decide)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 124 = 132#64 from rfl] at this

end BtcLean.Impl.ISA.RV64.Chain
