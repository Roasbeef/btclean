import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Chunk
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Cut
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Link
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Look
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Pop
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.BlankNode
import BtcLean.Impl.ISA.RV64.Chain.SetGrow

/-!
# A new node of a coin cache on RV64

`_M_allocate_node` takes 120 bytes from the memory pool and makes an entry for an outpoint
without a coin.

Checked claims:

* `leads_allocateNode`: the function returns a cell that was not in use. It holds the outpoint and
  an empty entry. The rest of the pool keeps its description, and the cells in use keep their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a x cell : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {m heap : Memory}

/-- The function holds a cell for the node. -/
private theorem nodeCell (site : NodeSite p lib H P a o cells free rest links chunks cell r m) :
    Leads p lib ⟨coreRV64AllocateNodeBase, r, m⟩
      (Reached (coreRV64AllocateNodeBase + 38#64) fun w out =>
        ∃ x, NodeHolds p lib H P cells free rest links chunks cell x r w m out) := by
  refine (nodeStart site).bind fun t hold => ?_
  obtain ⟨at_, frame, u8, u10, pooled⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  subst at_
  dsimp only at frame u8 u10 pooled
  have object := pooled.object
  have code' := frame.setting.code .allocateNode
  have cut {q : Word × Nat} {w : Nat → Word} {out : Memory}
      (ready : NodeReady p lib H P cells free rest links chunks cell q r w m out) :=
    nodeCut site ready
  rv_run code' 34 166
  refine leads_branch (fun zero => ?_) fun some => ?_
  · refine nodeLook site frame u8 pooled (fun _ _ => cut) fun w out frame w8 idle => ?_
    obtain ⟨free', rest', idle⟩ := idle
    refine (nodeChunk site frame w8 idle).bind fun t hold => ?_
    obtain ⟨at_, frame, u8, b, held, first, last, new⟩ := hold
    obtain ⟨_, w, out⟩ := t
    subst at_
    refine (nodeLink site frame u8 held first last new).bind fun t hold => ?_
    obtain ⟨at_, ready⟩ := hold
    obtain ⟨_, w, out⟩ := t
    subst at_
    exact cut ready
  · exact nodePop site frame u8 u10 pooled (by rwa [u10])

/-- What the function returns. -/
def NewNode (p : Permissions) (H : Heap (Data p)) (P : Word) (o : OutPoint)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (r : Nat → Word) (m : Memory) (x : Word) (heap : Memory) : Prop :=
  BlankNode p x o heap ∧
    (∃ free' rest' links' chunks', PoolAt p H P ((x, 120) :: cells) free' rest' links' chunks' heap
    ∧
      Spread H m (poolParts P links chunks) (poolParts P links' chunks')) ∧
    Since H [] ((r 2 - 4144#64, 4144) :: poolIdle P free rest links) 6 m heap

set_option maxRecDepth 65536 in
/-- The constructor of the entry and the return. -/
private theorem nodeFill (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (holds : NodeHolds p lib H P cells free rest links chunks cell x r u m heap)
    (still : Frozen p m heap) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 38#64, u, heap⟩
      (Handed H ⟨coreRV64AllocateNodeBase, r, m⟩
        ((r 2 - 4144#64, 4144) :: poolIdle P free rest links)
        fun q out => NewNode p H P o cells free rest links chunks r m (q 10) out) := by
  have link := site.link
  have taken := site.stackTaken
  have stack := site.stack
  have arg := site.arg
  have shown := site.point.shown
  obtain ⟨⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩, u10, ⟨free', rest', links',
    chunks', pooled, spread⟩, origin⟩ := holds
  have clear {q : Word × Nat} (own : H.Owned m q.1 q.2)
      (off : ∀ f ∈ poolParts P links chunks, Apart q f) (gap : Apart (r 2 - 4144#64, 4144) q) :
      Copy m heap q.1 q.1 q.2 ∧ Apart (x, 120) q := by
    have idle : ∀ c ∈ poolIdle P free rest links, Apart c q := fun c mem =>
      ((site.pooled.idle mem).2.2 q off).symm
    refine ⟨since.copy own (List.forall_mem_cons.mpr ⟨gap, idle⟩), ?_⟩
    rcases origin with ⟨c, mem, part⟩ | new
    · exact (idle c mem).mono part
    · exact new.apart own
  obtain ⟨argCopy, argGap⟩ := clear (q := (r 11, 8)) site.argTaken site.argOff site.one
  have cellOwn := (pooled.cell (c := (x, 120)) (by simp)).1
  obtain ⟨pointCopy, pointGap⟩ : Copy m heap a a 36 ∧ Apart (x, 120) (a, 36) := by
    rcases site.pointStill with fixed | own
    · refine ⟨fixed_copy still fixed, fun y hit other => fixed y other ?_⟩
      obtain ⟨i, lt, rfl⟩ := Hits.offset hit
      exact cellOwn.write.2 i lt
    · exact clear (q := (a, 36)) own site.pointOff site.two
  have key : readLE heap (r 11) 8 = a := (read_copied argCopy).trans site.key
  have own := (pooled.cell (c := (x, 120)) (by simp)).1
  have stackGap : Apart (x, 120) (r 2 - 4144#64, 4144) := by
    rcases origin with ⟨c, mem, part⟩ | new
    · exact ((site.pooled.idle mem).2.2 _ site.stackOff).symm.mono part
    · exact new.apart taken
  obtain ⟨-, -, -, guard, guardFixed, -, _⟩ := id setting.host
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  clear argCopy
  replace pointCopy := fun _ : Unit => pointCopy
  rv_run code' 152
  refine leads_pause (known := fun out => Changes [(x, 120)] heap out ∧
    Copy heap out (x + 8#64) a 36 ∧ readLE out (x + 64#64) 8 = 0#64 ∧
    readLE out (x + 72#64) 8 = spentValue ∧ readLE out (x + 108#64) 4 = 0#64 ∧
    readLE out (x + 112#64) 8 = 0#64) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rv_fact
    · refine copy_four (n := 32) (copy_four (n := 28) (copy_four (n := 24) (copy_four (n := 20)
        (copy_four (n := 16) (copy_four (n := 12) (copy_four (n := 8) (copy_four (n := 4)
        (copy_four (n := 0) copy_zero ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      all_goals
        simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
        rv_fact
        exact low_signed _ _
    · rv_fact
    · rv_fact
    · rv_fact
      rfl
    · rv_fact
  rintro out ⟨changes, copied, flags, value, size, code⟩
  have step := one_since changes (pooled.cell (c := (x, 120)) (by simp)).2
  have same := one_frozen changes own
  have pooled' := pooled.through (F := []) step.plain (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨(x, 120), .head _, .refl⟩))
  have total := since.trans step (by simp) (List.forall_mem_singleton.mpr
    (origin.imp (fun ⟨c, mem, part⟩ => ⟨c, .tail _ mem, part⟩) id))
  have point := site.point.copied (pointCopy ())
  have code' := ((start ()).frozen same).code .allocateNode
  rv_run code'
  rv_run code'
  have blank : BlankNode p x o out := by
    have shown' : Shown p.readable 4 (x + 8#64, 36) := by region
    refine ⟨⟨shown', fun i lt => ?_, ?_⟩, flags, ⟨value, ?_⟩, code⟩
    · rw [copied i (by rw [Hash256.bytes, Hash256.length_val] at lt; omega)]
      exact point.txid i lt
    · rw [← point.vout]
      exact read_copied (copy_slice copied (o := 32) (k := 4) (by omega))
    · rw [BitVec.add_assoc]
      exact size
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) total.keeps ?_
  rw [show Btcd.RiscV.put _ _ _ 10 = x by rv_fact]
  exact ⟨blank, ⟨_, _, _, _, pooled', spread⟩, total⟩

/-- `_M_allocate_node` for the outpoint `o`. -/
theorem leads_allocateNode
    (site : NodeSite p lib H P a o cells free rest links chunks cell r m) :
    Leads p lib ⟨coreRV64AllocateNodeBase, r, m⟩ (Handed H ⟨coreRV64AllocateNodeBase, r, m⟩
      ((r 2 - 4144#64, 4144) :: poolIdle P free rest links)
      fun q out => NewNode p H P o cells free rest links chunks r m (q 10) out) := by
  refine ((nodeCell site).frozen site.setting.host.keep).bind fun t hold => ?_
  obtain ⟨⟨at_, x, holds⟩, still⟩ := hold
  obtain ⟨_, w, out⟩ := t
  subst at_
  exact nodeFill site holds still

end BtcLean.Impl.ISA.RV64.Chain
