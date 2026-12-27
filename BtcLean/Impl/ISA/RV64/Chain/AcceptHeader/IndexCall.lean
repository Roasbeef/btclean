import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Tail
import BtcLean.Impl.ISA.RV64.Chain.AddToBlockIndex

/-!
  # The call of `AddToBlockIndex` in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `index_site`: the conditions of the call hold.
  * `index_call`: the call returns the entry of the header. The entry is new, or the index had it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word}
  {R : List (Word × Nat)} {rest : Branch} {d cost : Nat} {r w u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

/-- The number of requests of the function. -/
abbrev indexCost (I : HeaderIndex) : Nat := units (8 * (4 * I.nodes.length + 32)) + 2

/-- The conditions of the call. The header belongs on top of the branch `rest`. -/
theorem index_site (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + indexCost I ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (chain : BranchAt p rest heap)
    (small : rest.length < 2 ^ 31)
    (parent : x.hash ∉ I.nodes.map I.name →
      ∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ rest.tip = y + 40#64 ∧ rest ≠ [])
    (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 544#64) (w10 : w 10 = c + 2048#64)
    (w11 : w 11 = r 11) (w12 : w 12 = c + 3312#64) :
    IndexSite p lib H (c + 2048#64) I.array I.buckets I.nodes I.name I.changed I.changedKey x rest
      I.best cell w heap := by
  have stack := site.stack
  have index := now.index site gap
  have checks := now.frame.code.checks
  have table_at : c + 2048#64 + 480#64 = c + 2528#64 := by rw [BitVec.add_assoc]; rfl
  have set_at : c + 2048#64 + 128#64 = c + 2176#64 := by rw [BitVec.add_assoc]; rfl
  have low : r 2 - 544#64 - 5088#64 = r 2 - 5632#64 := by rw [BitVec.sub_sub]; rfl
  constructor
  case host => exact now.frame.host
  case code => exact now.frame.code.index
  case header => exact checks.header
  case uint => exact checks.uint
  case hasher => exact checks.hasher
  case cover => exact cover.index
  case link => exact w1
  case stack => rw [w2, low]; region
  case stackTaken =>
    rw [w2, low]
    exact taken_part (now.texts.step.owned site.stackTaken) (by region)
  case table => rw [table_at]; exact index.table
  case more => exact more
  case set => rw [set_at]; exact index.changed
  case setGap => rw [table_at, set_at]; exact index.changedGap
  case slot => rw [w12]; exact index.slot
  case slotTaken => rw [w12]; exact index.slotTaken
  case slotValue => rw [w12]; exact index.slotValue
  case bestWork => exact index.bestWork
  case slotGap =>
    rw [w12]
    exact fun q mem => index.slotGap q (List.mem_append_left _ mem)
  case gap =>
    rw [w2, low, w12]
    refine fun q mem => ((site.indexGap q ?_).1).mono (by region)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_left _ mem)
  case head => rw [w11]; exact site.header.frozen now.same
  case chain => exact chain
  case small => exact small
  case parent => exact fun new => .inr (parent new)
  case r10 => exact w10
  case room => exact now.room site _ few

/-- The memory of the caller that the call may change. -/
abbrev calledParts (I : HeaderIndex) (c : Word) (r : Nat → Word) : List (Word × Nat) :=
  (r 2 - 5632#64, 5088) :: (c + 3312#64, 8) ::
    (linkParts (c + 2048#64 + 480#64) I.array I.buckets I.nodes ++
      setParts (c + 2048#64 + 128#64) I.changed.list)

set_option maxRecDepth 65536 in
/-- The call returns the entry of the header. -/
theorem index_call (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (gap : ∀ s ∈ R, ∀ q ∈ I.parts c, Apart s q) (few : d + indexCost I ≤ cost)
    (more : I.nodes.length + 1 < 2 ^ 22) (chain : BranchAt p rest heap)
    (small : rest.length < 2 ^ 31)
    (parent : x.hash ∉ I.nodes.map I.name →
      ∃ y ∈ I.nodes, I.name y = x.prevBlockHash ∧ rest.tip = y + 40#64 ∧ rest ≠ [])
    (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 342#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 366#64) fun v out =>
        Regs cell c r v ∧ Frozen p heap out ∧
          ((∃ y ∈ I.nodes, I.name y = x.hash ∧ v 10 = y + 40#64 ∧
              Changes [(r 2 - 5632#64, 5088)] heap out) ∨
            x.hash ∉ I.nodes.map I.name ∧ ∃ z b n ks gone, v 10 = z + 40#64 ∧
              NewEntry p H (c + 2048#64) I.array I.buckets I.nodes I.name I.changed I.changedKey x
                rest I.best (c + 3312#64) heap z b n ks gone (calledParts I c r) (indexCost I)
                out)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have low : r 2 - 544#64 - 5088#64 = r 2 - 5632#64 := by rw [BitVec.sub_sub]; rfl
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rw [BitVec.add_comm 2048#64 c, BitVec.add_comm 3312#64 c]
  rv_heap (leads_addToBlockIndex (index_site (rest := rest) now site cover gap few more chain
    small parent (by simp only [↓readPut]; decide) (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact))) with q out same keeps answer
  rw [low] at answer
  simp only [wroteParts, ↓readPut, low] at answer
  refine reached ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_keeps⟩, same, ?_⟩
  rcases answer with ⟨y, mem, named, at_, _, stores⟩ | answer
  · exact .inl ⟨y, mem, named, at_, stores⟩
  · exact .inr answer

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
