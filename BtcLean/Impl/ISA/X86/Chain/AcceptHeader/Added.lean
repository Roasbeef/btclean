import BtcLean.Impl.ISA.RV64.Chain.IndexGrown
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.FailedScan
import BtcLean.Impl.ISA.X86.Chain.AddToBlockIndex

/-!
  # The new entry in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `accept_added`: the function calls `AddToBlockIndex` for the header. After that the index has
    the header on top of the branch of the previous one.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host IndexCover IndexSite
  insertParts wroteParts handed_back Reached reached leads_pause
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The memory of the index that the function may change when it adds an entry: the pointer to
the best entry, the links of the table and the set of changed entries. -/
def growParts (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  (c + 3312#64, 8) :: (linkParts (c + 2528#64) I.array I.buckets I.nodes ++
    setParts (c + 2176#64) I.changed.list)

/-- The number of requests for a new entry. -/
def growCost (I : HeaderIndex) : Nat := units (8 * (4 * I.nodes.length + 32)) + 2

/-- `J` is the index `I` with the header `x` in the new node `z`, on top of the header in the
node `y`. -/
def Enlarged (I : HeaderIndex) (x : BlockHeader) (y z : Word) (m : Memory) (J : HeaderIndex) :
    Prop :=
  ∃ b n ks t key, ks.Perm (z :: I.nodes) ∧
    J = I.grown z x (I.branch y) (nextBest m I.best (z + 40#64)
      (coreChainWork (x :: (I.branch y).headers))) b n ks t key

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c y log : Word}
  {R : List (Word × Nat)} {d e cost : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

/-- The memory `out` behind the call that made the entry in the node `z`. The memory was `m` at
the start. The table may have returned its old array. -/
def Growth (p : Permissions) (H : Heap (UserData p)) (I J : HeaderIndex) (x : BlockHeader)
    (c y z : Word) (R : List (Word × Nat)) (d : Nat) (m out : Memory) : Prop :=
  Enlarged I x y z m J ∧ Unused H m (z, 200) ∧ Frozen (user p) m out ∧
    ∃ gone, (gone = [] ∨ gone = [(I.array, 8 * I.buckets)]) ∧
      Since H gone (R ++ growParts I c) (d + growCost I) m out

/-- The number in fixed bytes is the same. -/
private theorem work_kept (same : Frozen (user p) m heap) {b : Word}
    (given : Given (user p) 4 (b, 32)) : number heap b 32 = number m b 32 := by
  have all (n : Nat) (le : n ≤ 32) : number heap b n = number m b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [number, number, ih (by omega), given.byte same (by omega)]
  exact all 32 (le_refl _)

/-- The entry that comes out as the best one depends only on fixed bytes. -/
private theorem best_kept (index : HeaderIndexAt (user p) H c I m) (same : Frozen (user p) m heap)
    (b : Word) (w : Nat) : nextBest heap I.best b w = nextBest m I.best b w := by
  by_cases none : I.best = 0#64
  · simp [nextBest, none]
  · rw [nextBest, nextBest, work_kept same (index.bestWork none)]

/-- The facts behind the call. -/
private theorem added_site {z b : Word} {n k : Nat} {ks : List Word} {gone W : List (Word × Nat)}
    {old out : Memory}
    (site : Site p (user p) lib H P genesis I x fs a c (d + growCost I + e) r m)
    (all : stackOf r ∈ R) (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (mem : y ∈ I.nodes)
    (now : Inside p H fs x R d [] r m old) (fresh : FreshState (user p) H (r 2) old)
    (new : NewEntry (user p) H (c + 2048#64) I.array I.buckets I.nodes I.name I.changed
      I.changedKey x (I.branch y) I.best (c + 3312#64) old z b n ks gone W k out)
    (cost : k = growCost I) (parts : W = (r 4 - 4808#64, 4568) :: (c + 3312#64, 8) ::
      (linkParts (c + 2048#64 + 480#64) I.array I.buckets I.nodes ++
        setParts (c + 2048#64 + 128#64) I.changed.list)) :
    ∃ J, Growth p H I J x c y z R d m out ∧
      Site p ((user p).sealed (entrySeal z)) lib H P genesis J x fs a c e r out ∧
        Inside p H fs x R 0 [] r out out ∧
          Copy old out (r 4 - 232#64) (r 4 - 232#64) 64 := by
  have stack := site.stack
  have null : ¬(user p).readable 0#64 := fun zero => site.host.null zero.2
  have index := now.index site gap
  have area : Part (r 4 - 4808#64, 4568) (wholeOf r) := by region
  obtain ⟨t, key, grown, places⟩ := index.grown null mem new parts fun s inside =>
    (site.indexGap s inside).1.mono area
  rw [best_kept site.index now.same] at grown places
  have table_at : c + 2048#64 + 480#64 = c + 2528#64 := by rw [BitVec.add_assoc]; rfl
  have set_at : c + 2048#64 + 128#64 = c + 2176#64 := by rw [BitVec.add_assoc]; rfl
  have which := new.old
  rw [table_at] at which parts
  rw [set_at] at parts
  have returned : gone = [] ∨ gone = [(I.array, 8 * I.buckets)] := by
    rcases which with rfl | rfl
    · exact .inl rfl
    · rw [oldArray]
      split
      · exact .inl rfl
      · exact .inr rfl
  have array : (I.array, 8 * I.buckets) ∈ I.parts c := I.table_part (.tail _ (.head _))
  have goneIn (s : Word × Nat) (inside : s ∈ gone) : s ∈ I.parts c := by
    rcases returned with rfl | rfl
    · exact absurd inside List.not_mem_nil
    · exact List.mem_singleton.mp inside ▸ array
  have clear (s : Word × Nat) (inside : s ∈ gone) := site.indexGap s (goneIn s inside)
  have away (q s : Word × Nat) (inside : s ∈ gone ++ W) (off : ∀ s ∈ I.parts c, Apart q s)
      (stack : Apart (r 4 - 4808#64, 4568) q) : Apart s q := by
    rcases List.mem_append.mp inside with inside | inside
    · exact (off s (goneIn s inside)).symm
    · rw [parts] at inside
      simp only [List.mem_cons, List.mem_append] at inside
      rcases inside with rfl | rfl | inside | inside
      · exact stack
      · exact (off _ (.head _)).symm
      · obtain ⟨b, inside, part⟩ := link_part inside
        exact (off b (I.table_part inside)).symm.mono part
      · exact (off s (I.changed_part inside)).symm
  have used {b : Word} {k : Nat} (own : H.Owned old b k)
      (off : ∀ s ∈ gone, Apart (b, k) s) : H.Owned out b k := fun i lt =>
    new.since.used _ (own i lt) (outside_iff.mpr fun s mem hit =>
      off s mem _ (hits_offset lt) hit)
  have taken := now.texts.step.owned site.stackTaken
  have stays (b : Word) (k : Nat) (part : Part (b, k) (wholeOf r))
      (off : Apart (r 4 - 4808#64, 4568) (b, k)) : Copy old out b b k :=
    keeps_copy new.since.keeps (taken_part taken part) fun s inside => away _ s inside
      (fun s inside => (site.indexGap s inside).1.mono part) off
  have frame := now.frame.copied site.host new.same (stays (r 4 - 64#64) 72 (by region)
    (by region))
  have size : x.hash.bytes.length = 32 := x.hash.length_val
  have hash : Spells (r 4 - 168#64) x.hash.bytes out := Spells.copied now.hash (by
    rw [size]
    exact stays (r 4 - 168#64) 32 (by region) (by region))
  have fresh : FreshState (user p) H (r 2) out := by
    obtain ⟨object, own, mode, reason, message⟩ := fresh
    have copy : Copy old out (r 2) (r 2) 72 := keeps_copy new.since.keeps own fun s inside =>
      away _ s inside (fun s inside => (site.indexGap s inside).2.1) (site.stateGap.mono area)
    exact ⟨object, used own fun s inside => (clear s inside).2.1, by x_fact, by x_fact,
      by x_fact⟩
  have whole : Since H gone (R ++ growParts I c) (d + growCost I) m out := by
    have first := now.texts.step.parts (T := R ++ growParts I c) fun s inside =>
      ⟨s, List.mem_append_left _ inside, .refl⟩
    refine cost ▸ first.front new.since fun s inside => .inl ?_
    rw [parts] at inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨_, List.mem_append_left _ all, by region⟩
    · exact ⟨s, List.mem_append_right _ inside, .refl⟩
  have outsider : z ∉ I.nodes := fun inside =>
    apart_ne (new.fresh.apart (index.table.live z inside)) (by decide) (by decide) rfl
  have site' := site.after whole (now.same.trans new.same) clear frame.link fresh grown
    ((HeaderIndex.grown_has new.perm outsider).mpr (.inr site.known)) fun s inside =>
      ⟨places _ _ taken (fun s inside => (site.indexGap s inside).1) s inside,
        places _ _ (now.texts.step.owned site.state.taken)
          (fun s inside => (site.indexGap s inside).2.1) s inside,
        fun some => places _ _ (now.texts.step.owned (site.place some).2.1)
          (fun s inside => (site.indexGap s inside).2.2 some) s inside⟩
  exact ⟨_, ⟨⟨b, n, ks, t, key, new.perm, rfl⟩, new.fresh.since now.texts.step,
    now.same.trans new.same, gone, returned, whole⟩, site',
    .start { frame with link := rfl } .refl hash .refl,
    stays (r 4 - 232#64) 64 (by region) (by region)⟩

set_option maxRecDepth 65536 in
/-- The function adds the header to the index. -/
theorem accept_added (site : Site p (user p) lib H P genesis I x fs a c (d + growCost I + e) r m)
    (cover : IndexCover p lib H) (all : stackOf r ∈ R)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (mem : y ∈ I.nodes)
    (named : I.name y = x.prevBlockHash) (new : ¬I.Has x.hash)
    (more : I.nodes.length + 1 < 2 ^ 22) (ready : Ready c r u heap)
    (now : Inside p H fs x R d [] r m heap) (fresh : FreshState (user p) H (r 2) heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 400#64, u, g, heap, fs⟩ fun s =>
      ∃ z J, Growth p H I J x c y z R d m s.mem ∧
        Site p ((user p).sealed (entrySeal z)) lib H P genesis J x fs a c e r s.mem ∧
          Reached (coreAMD64AcceptBlockHeaderBase + 422#64) fs (fun v out => v 0 = z + 40#64 ∧
            Ready c r v out ∧ Inside p H fs x R 0 [] r out out) s := by
  have ⟨u4, u5, u3, u12, u13, u14, df, s2, s8⟩ := ready
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s2 s8
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 240#64, 8)] heap out ∧
    readLE out (r 4 - 240#64) 8 = 4208278#64) ⟨by region, by x_fact⟩ ?_
  clear code'
  rintro old ⟨push, back⟩
  obtain ⟨now, stay, locals⟩ := now.pushed site all (changes_parts push (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  have index := now.index site gap
  have null' : ¬(user p).readable 0#64 := fun zero => null zero.2
  have table_at : c + 2048#64 + 480#64 = c + 2528#64 := by rw [BitVec.add_assoc]; rfl
  have set_at : c + 2048#64 + 128#64 = c + 2176#64 := by rw [BitVec.add_assoc]; rfl
  have short : (I.branch y).length ≤ I.nodes.length := index.low y mem
  have taken := now.texts.step.owned site.stackTaken
  have area : Part (r 4 - 4808#64, 4576) (wholeOf r) := by region
  have low : r 4 + 18446744073709551376#64 - 4568#64 = r 4 - 4808#64 := by
    simp only [subLiteral, BitVec.add_assoc, addLiterals]
  simp only [subLiteral] at back locals
  have s2 : readLE old (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s8 : readLE old (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  have code := now.frame.code
  have tables : ∀ q ∈ indexParts (c + 2048#64) I.array I.buckets I.nodes I.changed,
      q ∈ I.parts c := fun q mem => .tail _ (List.mem_append_left _ mem)
  x_heap (leads_addToBlockIndex (H := H) (M := c + 2048#64) (b := I.array) (n := I.buckets)
    (ks := I.nodes) (name := I.name) (t := I.changed) (key := I.changedKey) (x := x)
    (rest := I.branch y) (best := I.best) (by
      constructor <;> try simp only [↓readPut]
      case host => exact site.host
      case code => exact code.index
      case header => exact code.checks.header
      case uint => exact code.checks.uint
      case hasher => exact code.checks.hasher
      case ones => exact code.ones
      case one => exact code.one
      case cover => exact cover
      case link => x_side
      case df => x_side
      case stack => rw [low]; region
      case top => region
      case stackTaken => rw [low]; exact taken_part taken area
      case table => rw [table_at]; exact index.table
      case more => exact more
      case set => rw [set_at]; exact index.changed
      case setGap => rw [table_at, set_at]; exact index.changedGap
      case slot => exact index.slot
      case slotTaken => exact index.slotTaken
      case slotValue => exact index.slotValue
      case bestWork => exact index.bestWork
      case slotGap => exact fun q mem => index.slotGap q (List.mem_append_left _ mem)
      case gap =>
        rw [low]
        exact List.forall_mem_cons.mpr ⟨(site.indexGap _ (.head _)).1.mono area,
          fun q mem => (site.indexGap q (tables q mem)).1.mono area⟩
      case head => exact site.header.frozen now.same
      case chain => exact index.entries y mem
      case small => omega
      case parent => exact fun _ => .inr ⟨y, mem, named, rfl, by simp [HeaderIndex.branch]⟩
      case room => exact now.room site (growCost I) (by omega))) with q out same1 keeps1 which
  rcases which with ⟨w, node, same, _⟩ | ⟨_, z, b, n, ks, gone, q0, entry⟩
  · exact absurd (List.mem_map.mpr ⟨w, node, same⟩) new
  obtain ⟨J, growth, site', now', locals⟩ := added_site site all gap mem now fresh entry rfl (by
    simp only [wroteParts, ↓readPut, low])
  simp only [subLiteral] at locals
  refine .done ⟨z, J, growth, site', rfl, rfl, q0,
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩, now'⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
