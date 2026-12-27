import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanLookup

/-!
  # btcd's processOrphans returns the error of maybeAcceptBlock

  Checked claims:
  * `leads_orphanError`: if maybeAcceptBlock refuses a block that waited, the function returns that
    error. It reads nothing from the block and it looks at no other block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {F ms os : List (Word × Nat)} {s : BestStore} {t d g w : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k e depth : Nat} {P : Orphans} {l : List BlockHeader}
  {q u : Nat → Word} {m : Memory} {Z : SetView} {times : Nat → Prop}

/-- maybeAcceptBlock has returned an error. So the function returns it. -/
theorem leads_orphanError (fixed : OrphanFixed G V C O E d g w Z times u)
    (run : HoldRun G V C S H F [] s t l W c depth e q m) (code : ProcessCode G C O m)
    (site : H.b = E.site.b ∧ H.i = E.site.i ∧ H.v = E.site.v)
    (next : HoldNext G E.site H.entry H.old)
    (news : ∃ N, NewInputs G E.site.entry.mem E.inputs S N)
    (blocks : BlocksAt G V C S m H.b H.i H.v s t c W f T ms k)
    (pool : O.holds S m E.site.b os P)
    (lock : LockAt m (E.site.b + 124#64) 1#64 0xc0000000#64 0#64)
    (origin : ∀ r ∈ ms ++ os, Fresh G H.entry.mem m H.old r)
    (stored : ∀ K B, E.coins.stored K = some B → c.stored K = some B)
    (only : ∀ K B, c.stored K = some B → E.coins.stored K = some B ∨
      ∃ o ∈ E.waiting, o.block = B ∧ B.header.hash = K)
    (less : ∀ K x, P K = some x → E.pool K = some x)
    (ret : readLE m H.sp 8 = E.ret) (sp : H.sp = E.site.sp) (error : q 11 = ruleErrorTable) :
    Leads G.p G.lib ⟨0x2e9f52#64, q, m⟩ (orphanReturn G V C O E u) := by
  have link := code.block
  have jumps := code.best.jumps
  have thread := run.thread
  have frame : Owned G.p.readable G.p.writable 8 (H.sp, 256) := sp ▸ fixed.frame
  hold_facts
  go_run
  rw [show E.ret &&& 18446744073709551614#64 = E.ret from
    BtcLean.Impl.ISA.Symbolic.even_target _ fixed.even]
  refine Leads.done (orphanReturn_of (S := S) fixed (o := ⟨E.ret, _, m⟩) site next news run
    blocks pool lock origin stored only less fixed.ret.symm ?top ?thread (.inr ?_))
  case top =>
    change H.sp + 224#64 = u 2
    rw [sp]
    exact fixed.top.symm
  case thread =>
    change q 27 = u 27
    exact thread.trans fixed.thread.symm
  · rfl

end BtcLean.Impl.ISA.RV64.Chain
