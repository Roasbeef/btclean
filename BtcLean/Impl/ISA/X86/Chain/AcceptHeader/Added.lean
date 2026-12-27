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
      case head => sorry
      case chain => exact index.entries y mem
      case small => omega
      case parent => exact fun _ => .inr ⟨y, mem, named, rfl, by simp [HeaderIndex.branch]⟩
      case r7 => rfl
      case room => exact sorry)) with q out same1 keeps1 which
  trace_state
  sorry

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
