import BtcLean.Impl.ISA.RV64.Chain.IndexInsert
import BtcLean.Impl.ISA.X86.Chain.HeaderInsert
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryNew
import BtcLean.Impl.ISA.X86.Chain.IndexNode

/-!
  # The new node goes into the header table of Core on x86-64

  Checked claims:
  * `index_insert`: after the insertion the table holds the new node, and the fields of the
    new index entry are as before.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host hasherImage IndexCover IndexFrame IndexSite IndexRegs
  NodeMade insertParts EntryRun EntryNew AddSite leads_headerInsert leads_pause handed_back Handed
  Reached reached addRanges
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z : Word}
  {n : Nat} {ks : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r u : Nat → Word} {m heap : Memory} {g : Flags}

set_option maxRecDepth 65536 in
/-- The function adds the node to the table. -/
theorem index_insert (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (new : x.hash ∉ ks.map name) (node : NodeMade p H fs z x r m heap) (regs : IndexRegs M r u)
    (u7 : u 7 = M + 480#64) (u6 : u 6 = BitVec.ofNat 64 (bucketOf n x.hash))
    (u2 : u 2 = hashCode x.hash) (u1 : u 1 = z) (u8 : u 8 = 1#64) :
    Leads p lib ⟨coreAMD64AddToBlockIndexBase + 369#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddToBlockIndexBase + 374#64) fs fun v out => ∃ c n' ks' gone,
        EntryNew p lib H M b n ks name t x fs r m z c n' ks' gone out ∧
          IndexRegs M r v ∧ v 5 = u 5 ∧ v 0 = z) := by
  obtain ⟨frame, same, since, own, live, fresh, hash, fields, previous, skip, height, status⟩ :=
    node
  obtain ⟨u4, u12, u14, u15, df⟩ := regs
  have host := site.host
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have null' : ¬(user p).readable 0#64 := fun zero => null zero.2
  have stack := site.stack
  have code' := frame.code .addToBlockIndex
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 304#64, 8)] heap mid ∧
    readLE mid (r 4 - 304#64) 8 = 2192662#64 ∧ Frozen (user p) m mid)
    ⟨by region, by x_fact, same⟩ ?_
  clear code' same
  rintro mid ⟨stores, ret, same⟩
  have taken := since.owned site.stackTaken
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (fresh.apart site.stackTaken).symm
  have first : Since H [] [(r 4 - 304#64, 8)] 0 heap mid :=
    .changes stores (by simpa using used_part taken (by region))
  have same1 : Frozen (user p) heap mid :=
    changes_frozen (p := user p) stores (by simpa using by region)
  have frame := frame.copied host same1 (changes_copy stores (by simpa using by region))
  have still (a : Word) (k : Nat) (part : Part (a, k) (z, 200)) : Copy heap mid a a k :=
    changes_copy stores (by simpa using (nodeStack.mono (by region)).mono_right part)
  have hash := spells_across hash stores x.hash.length_val (clear_cons
    ((nodeStack.mono (by region)).mono_right (by region)) clear_nil)
  have fields := fields.copied (still _ _ (by region)) (still _ _ (by region))
  have links := still (z + 48#64) 20 (by region)
  have state := still (z + 128#64) 4 (by region)
  have previous : readLE mid (z + 48#64) 8 = 0#64 := by x_fact
  have skip : readLE mid (z + 56#64) 8 = 0#64 := by x_fact
  have height : readLE mid (z + 64#64) 4 = 0#64 := by x_fact
  have status : readLE mid (z + 128#64) 4 = 0#64 := by x_fact
  have live : H.block mid z 200 := first.blocks _ _ (by decide) (by
    rintro rfl
    exact null (own.read.2 0 (by decide)).2) live (by simp)
  have since : Since H [] [(r 4 - 4568#64, 4568)] 1 m mid := (since.trans first (by simp)
    fun q mem => .inl ⟨_, .head _, by
      rw [List.mem_singleton.mp mem]
      region⟩).less (by decide)
  have taken := since.owned site.stackTaken
  clear first same1 still links state stores
  have low : Part (r 4 + 18446744073709551312#64 - 4232#64, 4240)
    (r 4 - 4568#64, 4576) := by region
  have tableGap (q : Word × Nat) (mem : q ∈ (M + 480#64, 56) :: tableParts (M + 480#64) b n ks) :
      Apart (r 4 - 4568#64, 4576) q := site.gap q (by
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
  have table : TableAt (user p) H (M + 480#64) b n ks (Function.update name z x.hash) mid :=
    (site.table.since since same null' fun s mem q inside => by
      rw [List.mem_singleton.mp mem]
      exact (tableGap q (.tail _ inside)).mono (.head (by decide))).renamed other
  have add : AddSite p lib H (M + 480#64) b n ks (Function.update name z x.hash) z fs
      (put u 4 (r 4 + 18446744073709551312#64)) mid := {
    host := host
    code := frame.code
    heaps := site.cover.heaps
    growth := site.cover.growth
    link := by x_side
    df := by x_side
    stack := by x_side
    top := by x_side
    stackTaken := by
      simp only [↓readPut]
      exact used_part taken low
    table := table
    more := site.more
    gap := fun q mem => by
      simp only [↓readPut]
      exact (tableGap q mem).mono low
    own := by region
    live := live
    nodeStack := by
      simp only [↓readPut]
      exact nodeStack.mono low
    nodeGap := nodeGap
    key := by rwa [Function.update_self]
    fresh := by rwa [Function.update_self, names]
    r7 := by x_fact
    r6 := by rw [Function.update_self]; x_fact
    r2 := by rw [Function.update_self]; x_fact
    r1 := by x_fact
    r8 := by x_fact
    room := by
      obtain ⟨k, room⟩ := site.room
      refine since.left ⟨k + 1, ?_⟩
      rw [show k + 1 + (1 + units (8 * (4 * ks.length + 32))) =
        k + (units (8 * (4 * ks.length + 32)) + 2) by omega]
      exact room }
  x_heap (leads_headerInsert add) with q out same1 kept1
    ⟨q0, c, n', ks', gone, perm, old, array, inserted, table1⟩
  have copy (a : Word) (k : Nat) (own : H.Owned mid a k)
      (first : Apart (r 4 - 4568#64, 4264) (a, k))
      (links : ∀ q ∈ linkParts (M + 480#64) b n ks, Apart q (a, k)) (next : Apart (z, 8) (a, k))
      (code : Apart (z + 192#64, 8) (a, k)) : Copy mid out a a k := by
    refine keeps_copy kept1 own fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem]
        exact links _ (.tail _ (.head _))
    · simp only [addRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | mem
      · simp only [↓readPut]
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
  have node := H.inside mid z 200 live
  have entry : Copy mid out (z + 8#64) (z + 8#64) 184 := by
    refine copy _ _ (used_part node (by region)) ?_ (fun q mem => ?_) (by region) (by region)
    · exact (nodeStack.mono (by region)).mono_right (by region)
    · obtain ⟨a, inside, part⟩ := linkGap q mem
      exact ((nodeGap a inside).symm.mono part).mono_right (by region)
  have saves : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine copy _ _ (used_part taken (by region)) (by region) (fun q mem => ?_) ?_ ?_
    · obtain ⟨a, inside, part⟩ := linkGap q mem
      exact ((tableGap a inside).symm.mono part).mono_right (by region)
    · exact (nodeStack.symm.mono (by region)).mono_right (by region)
    · exact (nodeStack.symm.mono (by region)).mono_right (by region)
  have frame := frame.copied host same1 saves
  have alive : H.block out z 200 := inserted.blocks z 200 (by decide) (by
      rintro rfl
      exact null (own.read.2 0 (by decide)).2) live fun a mem => by
    have some := site.table.some
    rcases old with rfl | rfl
    · exact absurd mem List.not_mem_nil
    · rw [oldArray] at mem
      split at mem
      · exact absurd mem List.not_mem_nil
      · rw [List.mem_singleton.mp mem]
        exact apart_ne (nodeGap (b, 8 * n) (by simp [tableParts])) (by decide) (by omega)
  have whole : Since H gone (insertParts M b n ks r) (insertCost ks) m out := by
    have first := since.parts (T := insertParts M b n ks r) fun q mem => ⟨_, .head _, by
      rw [List.mem_singleton.mp mem]
      region⟩
    refine first.front inserted fun q mem => ?_
    simp only [addRanges, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | mem
    · refine .inl ⟨_, .head _, ?_⟩
      simp only [↓readPut]
      region
    · exact .inl ⟨_, .tail _ (.head _), .refl⟩
    · exact .inl ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
    · exact .inr fun a hit => fresh a ((show Part (z, 8) (z, 200) by region) a hit)
    · exact .inr fun a hit => fresh a ((show Part (z + 192#64, 8) (z, 200) by region) a hit)
    · exact .inl ⟨q, by simp only [insertParts, linkParts, List.mem_cons]; tauto,
        .refl⟩
  have table2 := table1 (nodeSeal z) (fun s mem => by
    simp only [nodeSeal, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> region) fun _ mem => mem
  rw [user_sealed] at table2
  refine .done ⟨rfl, rfl, c, n', ks', gone, ⟨⟨frame, same, own, alive, fresh, perm, old,
    array.imp_right (·.since since), whole, table2⟩, fields.copied ?_ ?_, by x_fact, by x_fact,
    by x_fact, by x_fact⟩, by constructor <;> x_fact, by x_fact, q0⟩
  · have := copy_slice (o := 104) (k := 16) entry (by decide)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 104 = 112#64 from rfl] at this
  · have := copy_slice (o := 124) (k := 48) entry (by decide)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 124 = 132#64 from rfl] at this

end BtcLean.Impl.ISA.X86.Chain
