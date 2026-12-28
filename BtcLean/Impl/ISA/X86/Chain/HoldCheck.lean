import BtcLean.Impl.ISA.X86.Chain.HoldUndo

/-!
  # btcd's check of a block in a reorganization on x86-64

  Checked claims:
  * `HoldCall.accepted`: `checkConnectBlock` accepts a block and adds it to the view.
  * `HoldCall.refused`: it refuses a block and returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t p fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e T : Nat} {q : Nat → Word} {o : Flags}
  {m : Memory}
  {post : State → Prop} {B : BtcLean.Block} {vs : List BtcLean.Block}

/-- `checkConnectBlock` accepts a block and adds it to the view. -/
theorem HoldCall.accepted (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (yes : C.accepts (C.after vs) B) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 40)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 40)) (chain : q 0 = H.b)
    (node : ChainAt G.base S (q 3) (B.header :: (C.after vs).headers)) (settled : c.ahead = none)
    (block : c.blocks (q 1) B (vs.length + 1)) (place : q 7 = p) (view : c.view = some (p, vs))
    (none : q 6 = 0#64) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (start : B.header.hash ≠ C.params.genesis.header.hash) (fits : c.count + B.size ≤ T)
      (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 40)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = 0#64)
      (fun _ _ => { c with view := some (p, B :: vs), inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x7cc8a0#64, q, o, m, fs⟩ post := by
  subst place
  exact run.grown lib coins ((coins.check S q o m fs s.coins c B vs (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill chain node run.coins settled block view
      none passes start code).mono fun _ h => h.imp fun _ _ out => ⟨out.1.1 yes, out.2.1 yes⟩)
    sub fits cheap next

/-- `checkConnectBlock` refuses a block and returns a RuleError. -/
theorem HoldCall.refused (run : HoldCall G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (no : ¬C.accepts (C.after vs) B) (deep : C.deep ≤ depth) (sub : Covered [(q 4 + 8#64, 40)] f)
    (spill : Owned (reads G.p) (writes G.p) 8 (q 4 + 8#64, 40)) (chain : q 0 = H.b)
    (node : ChainAt G.base S (q 3) (B.header :: (C.after vs).headers)) (settled : c.ahead = none)
    (block : c.blocks (q 1) B (vs.length + 1)) (place : q 7 = p) (view : c.view = some (p, vs))
    (none : q 6 = 0#64) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (start : B.header.hash ≠ C.params.genesis.header.hash) (fits : c.count + B.size ≤ T)
      (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 4 + 8#64, 40)] s t l W (c.count + B.size) depth
      (e - C.cost T) m fs (fun q _ => q 0 = ruleErrorTable)
      (fun _ _ => { c with view := Option.none, inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x7cc8a0#64, q, o, m, fs⟩ post := by
  subst place
  exact run.grown lib coins ((coins.check S q o m fs s.coins c B vs (run.ready (qs := []) sub
    (fun _ mem => nomatch mem) (by rw [run.regs.top]; region) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill chain node run.coins settled block view
      none passes start code).mono fun _ h => h.imp fun _ _ out => ⟨out.1.2 no, out.2.2 no⟩)
    sub fits cheap next

end BtcLean.Impl.ISA.X86.Chain
