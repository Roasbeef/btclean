import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.BlankNode
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.SetGrow
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Chunk
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Cut
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Link
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Look
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Pop

/-!
# A new node of a coin cache on x86-64

`_M_allocate_node` takes 120 bytes from the memory pool and makes an entry for an outpoint
without a coin.

Checked claims:

* `leads_allocateNode`: the function returns a cell that was not in use. It holds the outpoint and
  an empty entry. The rest of the pool keeps its description, and the cells in use keep their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (BlankNode OutPointAt PoolAt Since Spread Unused fixed_copy
  copy_four copy_slice mem_cells one_frozen one_since poolIdle poolParts spentValue taken_part)
open BtcLean.Impl.ISA.RV64.Go (copy_words)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a x fs : Word}
  {o : OutPoint} {cells free : List (Word × Nat)} {rest : Word × Nat}
  {links chunks : List (Word × Nat)} {r u : Nat → Word} {f : Flags} {m heap : Memory}

/-- The function holds a cell for the node. -/
private theorem nodeCell (site : NodeSite p lib H P a o cells free rest links chunks fs r m) :
    Leads p lib ⟨coreAMD64AllocateNodeBase, r, f, m, fs⟩
      (Reached (coreAMD64AllocateNodeBase + 50#64) fs fun w out =>
        ∃ x, NodeHolds p lib H P fs cells free rest links chunks x r w m out) := by
  refine (nodeStart site).bind fun t hold => ?_
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, frame, pooled⟩ := hold
  dsimp only at at_ tls frame pooled
  subst at_
  obtain rfl := tls.symm
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have cut {q : Word × Nat} {w : Nat → Word} {g : Flags} {out : Memory}
      (ready : NodeReady p lib H P fs cells free rest links chunks q r w m out) :
      Leads p lib ⟨coreAMD64AllocateNodeBase + 175#64, w, g, out, fs⟩
        (Reached (coreAMD64AllocateNodeBase + 50#64) fs fun w out =>
          ∃ x, NodeHolds p lib H P fs cells free rest links chunks x r w m out) :=
    nodeCut site ready
  have code' := frame.setting.code .allocateNode
  have u3 := frame.u3
  obtain ⟨y, head⟩ : ∃ y, readLE heap (P + 152#64) 8 = y := ⟨_, rfl⟩
  x_run code' 40 152
  have loaded : NodeFrame p lib H P fs [] 0 r (put u 0 y) m heap :=
    frame.after site.stackTaken .refl .refl (T := []) (by simp) (by simp) (by x_keeps)
      (by have := frame.df; x_fact)
  refine leads_branch (fun _ => ?_) fun some => ?_
  · refine nodeLook site loaded pooled (fun _ _ _ ready => cut ready) fun _ _ _ frame idle => ?_
    obtain ⟨free', rest', idle⟩ := idle
    refine (nodeChunk site frame idle).bind fun t hold => ?_
    obtain ⟨_, w, g, out, seg⟩ := t
    obtain ⟨at_, tls, frame, w7, b, held, first, last, new⟩ := hold
    dsimp only at at_ tls frame w7 held first last new
    subst at_
    obtain rfl := tls.symm
    refine (nodeLink site frame w7 held first last new).bind fun t hold => ?_
    obtain ⟨_, w, g, out, seg⟩ := t
    obtain ⟨at_, tls, ready⟩ := hold
    dsimp only at at_ tls ready
    subst at_
    obtain rfl := tls.symm
    exact cut ready
  · exact nodePop site loaded (y := y) (by x_fact) head pooled some

/-- What the function returns. -/
def NewNode (p : Permissions) (H : Heap (UserData p)) (P : Word) (o : OutPoint)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (r : Nat → Word) (m : Memory) (x : Word) (heap : Memory) : Prop :=
  BlankNode (user p) x o heap ∧
    (∃ free' rest' links' chunks', PoolAt (user p) H P ((x, 120) :: cells) free' rest' links'
      chunks' heap ∧ Spread H m (poolParts P links chunks) (poolParts P links' chunks')) ∧
    Since H [] ((r 4 - 4152#64, 4152) :: poolIdle P free rest links) 6 m heap

set_option maxRecDepth 65536 in
/-- The constructor of the entry and the return. -/
private theorem nodeFill (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (holds : NodeHolds p lib H P fs cells free rest links chunks x r u m heap)
    (still : Frozen (user p) m heap) {g : Flags} :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 50#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64AllocateNodeBase, r, f, m, fs⟩
        ((r 4 - 4152#64, 4152) :: poolIdle P free rest links)
        fun q out => NewNode p H P o cells free rest links chunks r m (q 0) out) := by
  have link := site.link
  have taken := site.stackTaken
  have stack := site.stack
  have top := site.top
  have arg : Shown (reads p) 8 (r 6, 8) := site.arg
  have shown : Shown (reads p) 4 (a, 36) := site.point.shown
  have frame := holds.toNodeFrame
  have u0 := holds.u0
  have origin := holds.origin
  obtain ⟨free', rest', links', chunks', pooled, spread⟩ := holds.pooled
  obtain ⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩ := id frame
  have clear {q : Word × Nat} (own : H.Owned m q.1 q.2)
      (off : ∀ f ∈ poolParts P links chunks, Apart q f)
      (gap : Apart (r 4 - 4152#64, 4160) q) :
      Copy m heap q.1 q.1 q.2 ∧ Apart (x, 120) q := by
    have idle : ∀ c ∈ poolIdle P free rest links, Apart c q := fun c mem =>
      ((site.pooled.idle mem).2.2 q off).symm
    refine ⟨since.copy own (List.forall_mem_cons.mpr
      ⟨gap.mono (.head (by omega)), idle⟩), ?_⟩
    rcases origin with ⟨c, mem, part⟩ | new
    · exact (idle c mem).mono part
    · exact new.apart own
  obtain ⟨argCopy, argGap⟩ := clear (q := (r 6, 8)) site.argTaken site.argOff site.one
  have cellOwn := (pooled.cell (c := (x, 120)) (by simp)).1
  have cell : Owned (reads p) (writes p) 8 (x, 120) := cellOwn
  obtain ⟨pointCopy, pointGap⟩ : Copy m heap a a 36 ∧ Apart (x, 120) (a, 36) := by
    rcases site.pointStill with fixed | own
    · refine ⟨fixed_copy (p := user p) still fixed, fun y hit other => fixed y other ?_⟩
      obtain ⟨i, lt, rfl⟩ := Hits.offset hit
      exact cell.write.2 i lt
    · exact clear (q := (a, 36)) own site.pointOff site.two
  have key : readLE heap (r 6) 8 = a := (read_copied argCopy).trans site.key
  have stackGap : Apart (x, 120) (r 4 - 4152#64, 4160) := by
    rcases origin with ⟨c, mem, part⟩ | new
    · exact ((site.pooled.idle mem).2.2 _ site.stackOff).symm.mono part
    · exact new.apart taken
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  clear argCopy
  replace pointCopy := fun _ : Unit => pointCopy
  x_run code' 120
  refine leads_pause (known := fun out => Changes [(x, 120)] heap out ∧
    Copy heap out (x + 8#64) a 36 ∧ readLE out (x + 64#64) 8 = 0#64 ∧
    readLE out (x + 72#64) 8 = spentValue ∧ readLE out (x + 108#64) 4 = 0#64 ∧
    readLE out (x + 112#64) 8 = 0#64) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · region
    · refine copy_four (n := 32) (copy_words (n := 4) fun k lt => ?_) ?_
      · interval_cases k
        all_goals
          simp only [BitVec.add_assoc]
          x_fact
      · x_fact
        rw [BitVec.ushiftRight_zero, clip_four]
    · x_fact
    · x_fact
    · x_fact
      rfl
    · x_fact
  rintro out ⟨changes, copied, flags, value, size, code⟩
  have inUse := (pooled.cell (c := (x, 120)) (by simp)).2
  have step := one_since changes inUse
  have same := one_frozen (p := user p) changes cell
  have inside := origin.imp
    (fun ⟨c, mem, part⟩ => (⟨c, List.mem_cons_of_mem (r 4 - 4152#64, 4152) mem, part⟩ :
      ∃ c ∈ (r 4 - 4152#64, 4152) :: poolIdle P free rest links, Part (x, 120) c)) id
  obtain ⟨setting', -, u4', kept', -, df', back', s5', s3', sg', total⟩ :=
    frame.after taken same step
      (List.forall_mem_singleton.mpr (stackGap.symm.mono (by region)).symm)
      (List.forall_mem_singleton.mpr inside) (fun _ _ => rfl) frame.df
  have pooled' := pooled.through (F := []) step.plain (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨(x, 120), .head _, .refl⟩))
  have point := site.point.copied (pointCopy ())
  have code'' := setting'.code .allocateNode
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  x_run code'' 150
  x_run code'' 200
  have blank : BlankNode (user p) x o out := by
    have shown' : Shown (reads p) 4 (x + 8#64, 36) := by region
    refine ⟨⟨shown', fun i lt => ?_, ?_⟩, flags, ⟨value, ?_⟩, code⟩
    · rw [copied i (by rw [Hash256.bytes, Hash256.length_val] at lt; omega)]
      exact point.txid i lt
    · rw [← point.vout]
      exact read_copied (copy_slice copied (o := 32) (k := 4) (by omega))
    · rw [BitVec.add_assoc]
      exact size
  refine handed_back rfl (by x_fact) (by x_keeps) (by x_fact) total.keeps ?_
  have made : NewNode p H P o cells free rest links chunks r m x out :=
    ⟨blank, ⟨_, _, _, _, pooled', spread⟩, total⟩
  convert made using 1
  x_fact

/-- `_M_allocate_node` for the outpoint `o`. -/
theorem leads_allocateNode
    (site : NodeSite p lib H P a o cells free rest links chunks fs r m) :
    Leads p lib ⟨coreAMD64AllocateNodeBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64AllocateNodeBase, r, f, m, fs⟩
        ((r 4 - 4152#64, 4152) :: poolIdle P free rest links)
        fun q out => NewNode p H P o cells free rest links chunks r m (q 0) out) := by
  refine ((nodeCell site).frozen site.setting.host.keep).bind fun t hold => ?_
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨⟨at_, tls, x, holds⟩, still⟩ := hold
  dsimp only at at_ tls holds still
  subst at_
  obtain rfl := tls.symm
  exact nodeFill site holds still

end BtcLean.Impl.ISA.X86.Chain
