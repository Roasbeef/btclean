import BtcLean.Impl.ISA.X86.Chain.BlockContextLibs
import BtcLean.Impl.ISA.X86.Chain.BlockContextState
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.Go.BoxTactic

/-!
  # The start of btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextEntry`: the function sets up its frame and goes to the check of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Caches DeploymentView Given boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs ds : List (Word × Nat)} {cost : Nat} {b : BtcLean.Block} {D : DeploymentView} {f : Flags}
  {fs : Word}

/-- The run that a call with these registers and this memory starts. -/
abbrev contextCall (r : Nat → Word) (m : Memory) (bs : List Word) (txs : List Tx)
    (hs ds : List (Word × Nat)) (cost : Nat) : SanityCall :=
  ⟨r, m, [(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs ++ ds, cost, bs, txs, hs⟩

/-- The registers at the call of the check of the header. -/
def HeaderCall (S : Given) (r q : Nat → Word) : Prop :=
  q 0 = S.data (r 3) ∧ q 3 = nodeTable ∧ q 1 = r 1 ∧ q 7 = r 7 ∧ q 6 = chainTable ∧
    q 8 = r 0 ∧ q 9 = 0#64

set_option maxRecDepth 65536 in
/-- The function calls the check of the header at `0x7cb71a`. -/
theorem leads_contextEntry {post : State → Prop} (code : BlockContextCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs)
      (hs ++ ds) (max D.deep (G.deep + 832) + 216) cost)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (box : BlockBoxAt G S (r 3) b)
    (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val) (holds : D.holds m ds)
    (same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds)
    (able : ∀ s ∈ ds, Able G.base S s) (far : ∀ s ∈ ds, Away s hs)
    (slot : ∀ s ∈ ds, Apart s (r 4, 8))
    (next : BlockContextRoom G (contextCall r m bs b.txs.val hs ds cost) → ∀ q g heap,
      BlockContextState G S D ds (contextCall r m bs b.txs.val hs ds cost) [] cost q heap →
      readLE heap (r 0 + 240#64) 8 = readLE m (r 0 + 240#64) 8 →
      readLE heap (r 0 + 248#64) 8 = readLE m (r 0 + 248#64) 8 →
      readLE heap (r 4 + 32#64) 4 = ((r 7).setWidth 32).setWidth 64 →
      HeaderCall S r q →
      Leads G.p G.lib ⟨0x7cb71a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩ post := by
  obtain ⟨work, header, context, points, time, code, witness, merkle, sizes⟩ := code
  have entered := ready.enter_stock (d := max D.deep (G.deep + 832)) (n := 216) caches holds same
    able far slot (by omega) (by decide) rfl
  have apart' : Apart (r 4 + 8#64, 32) (r 0 + 240#64, 16) := ready.separate.1 _ (.head _)
  clear same
  xgo_start 208
  simp only [subLiteral] at entered
  have fa : Away (r 4 + 18446744073709551400#64, 216)
      [(r 4 + 8#64, 32), (r 0 + 240#64, 16), (r 4, 8)] :=
    away_cons (away _ (.head _)) (away_cons (away _ (.tail _ (.head _))) (away_cons
      (away _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))) away_nil))
  have apart'' : Apart (r 4, 8) (r 0 + 240#64, 16) := clear _ (.tail _ (.head _))
  have cells : Away (r 4, 8) (boxCells bs) := fun s mem => clear s (.tail _ (.tail _ mem))
  clear now away clear
  obtain ⟨now, stock⟩ := entered
  replace skirts := now.skirts
  have shown : Shown (reads G.p) 8 _ := box.shown
  have own := box.own
  have shown' : Shown (reads G.p) 8 _ := box.msg.shown
  xgo_run 90
  have apart := fa _ (.tail _ (.head _))
  refine next ⟨frame, args, apart, apart', apart'', below, top, link, thread,
    ⟨low_zero, high_zero⟩, cells⟩ _ _ _ (by xcontext_state) ?_ ?_ ?_ ⟨by xtx_fact, by xtx_fact,
    by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
    simp only [BitVec.ushiftRight_zero, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]

end BtcLean.Impl.ISA.X86.Chain
