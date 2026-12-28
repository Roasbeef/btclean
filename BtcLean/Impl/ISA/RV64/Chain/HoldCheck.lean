import BtcLean.Impl.ISA.RV64.Chain.HoldUndo

/-!
  # btcd's check of a block in a reorganization

  Checked claims:
  * `HoldRun.accepted`: `checkConnectBlock` accepts a block and adds it to the view.
  * `HoldRun.refused`: it refuses a block and returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t p : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e T : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {B : BtcLean.Block} {vs : List BtcLean.Block}

/-- `checkConnectBlock` accepts a block and adds it to the view. -/
theorem HoldRun.accepted (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (yes : C.accepts (C.after vs) B) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 40)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 40)) (chain : q 10 = H.b)
    (node : ChainAt G S (q 11) (B.header :: (C.after vs).headers)) (settled : c.ahead = none)
    (block : c.blocks (q 12) B (vs.length + 1)) (place : q 13 = p) (view : c.view = some (p, vs))
    (none : q 14 = 0#64) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (start : B.header.hash ≠ C.params.genesis.header.hash) (link : (q 1).toNat % 2 = 0)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 40)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = 0#64)
      (fun _ _ => { c with view := some (p, B :: vs), inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x2fc0d0#64, q, m⟩ post := by
  subst place
  exact run.grown lib coins ((coins.check S q m s.coins c B vs (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill chain node run.coins settled block view
      none passes start code).mono fun _ h => h.imp fun _ _ out => ⟨out.1.1 yes, out.2.1 yes⟩)
    sub fits cheap next

/-- `checkConnectBlock` refuses a block and returns a RuleError. -/
theorem HoldRun.refused (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : Linked G.p C.code m)
    (no : ¬C.accepts (C.after vs) B) (deep : C.deep ≤ depth) (sub : Covered [(q 2 + 8#64, 40)] f)
    (spill : Owned G.p.readable G.p.writable 8 (q 2 + 8#64, 40)) (chain : q 10 = H.b)
    (node : ChainAt G S (q 11) (B.header :: (C.after vs).headers)) (settled : c.ahead = none)
    (block : c.blocks (q 12) B (vs.length + 1)) (place : q 13 = p) (view : c.view = some (p, vs))
    (none : q 14 = 0#64) (passes : BlockPasses C.pow C.params (C.after vs) B)
    (start : B.header.hash ≠ C.params.genesis.header.hash) (link : (q 1).toNat % 2 = 0)
    (fits : c.count + B.size ≤ T) (cheap : C.cost T ≤ e)
    (next : HoldTurns G V C S H f n [(q 2 + 8#64, 40)] s t l W (c.count + B.size) depth
      (e - C.cost T) m (q 1) (fun q _ => q 10 = ruleErrorTable)
      (fun _ _ => { c with view := Option.none, inputs := Option.none }) post) :
    Leads G.p G.lib ⟨0x2fc0d0#64, q, m⟩ post := by
  subst place
  exact run.grown lib coins ((coins.check S q m s.coins c B vs (run.ready (qs := []) link sub
    (fun _ mem => nomatch mem) deep ((coins.mono fits).trans cheap)
    ⟨fun _ mem => (nomatch mem), trivial⟩) run.able spill chain node run.coins settled block view
      none passes start code).mono fun _ h => h.imp fun _ _ out => ⟨out.1.2 no, out.2.2 no⟩)
    sub fits cheap next

end BtcLean.Impl.ISA.RV64.Chain
