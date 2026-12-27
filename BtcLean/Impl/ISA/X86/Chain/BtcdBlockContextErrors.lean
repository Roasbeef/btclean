import BtcLean.Impl.ISA.X86.Chain.BlockContextLibs
import BtcLean.Impl.ISA.X86.Chain.BlockContextState
import BtcLean.Impl.ISA.X86.Chain.BtcdRootStep
import BtcLean.Impl.ISA.X86.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdTxHashCached

/-!
  # The errors of checkBlockContext in btcd on x86-64

  Checked claims:
  * `contextError_final`: the error for a transaction that is not final is a RuleError.
  * `contextError_weight`: so is the error for a block that is too heavy.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Held BoxAt Caches boxCells)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {e : Nat}
  {q : Nat → Word} {heap : Memory} {tx : Tx} {b : Word} {f g : Flags} {fs : Word}

/-- From this place on the function returns a RuleError. -/
def ContextError (G : Program) (c : SanityCall) (f : Flags) (at_ : Word) (q : Nat → Word)
    (g : Flags) (heap : Memory) (fs : Word) : Prop :=
  Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
    (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
      q 0 = ruleErrorTable)

set_option maxRecDepth 65536 in
/-- The block is too heavy. -/
theorem contextError_weight (libs : BlockContextLibs G S) (room : BlockContextRoom G c)
    (st : BlockContextState G S c more (3 * G.fee + e) q heap) :
    ContextError G c f 0x7c4415#64 q g heap fs := by
  have rt := libs.witness.rt
  have gl := libs.witness.gl
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  context_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  unfold ContextError
  dsimp only
  replace now := now.input limits
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- A transaction is not final. The frame has its address. -/
theorem contextError_final (libs : BlockContextLibs G S) (room : BlockContextRoom G c)
    (st : BlockContextState G S c more (idCost G tx + 2 * G.fee + e) q heap) {i : Nat}
    (at_b : c.bs[i]? = some b) (one : c.txs[i]? = some tx) (box : BoxAt G.base S b tx)
    (small : tx.strippedSize < 2 ^ 31)
    (slot : readLE heap (c.u 4 + 18446744073709551512#64) 8 = b) :
    ContextError G c f 0x7c42d1#64 q g heap fs := by
  have rt := libs.witness.rt
  have gl := libs.witness.gl
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  context_open room st
  have mem : (b + 8#64, 24) ∈ boxCells c.bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? at_b, rfl⟩
  have far : Apart (c.u 4 + 18446744073709551408#64, 8) (b, 64) := by
    refine box_far (now.less (w' := [(c.u 4 + 18446744073709551408#64, 8)]) (l' := []) (n' := [])
      (by region) (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => boxes.pool.away _ mem (c.u 4 + 18446744073709551400#64, 216) (.head _)
      x other ((by region : Part (c.u 4 + 18446744073709551408#64, 8)
        (c.u 4 + 18446744073709551400#64, 216)) x hit)
  have cost_ : idCost G tx = 4 * G.fee + 2 * tx.strippedSize := rfl
  unfold ContextError
  xgo_run
  refine (fun call => call _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xgo_side))
    (?_ : ∀ k : Nat → Word, k 4 = c.u 4 + 18446744073709551400#64 →
      k 5 = c.u 4 + 18446744073709551608#64 → k 14 = G.thread → k 46 = 0#64 → k 47 = 0#64 →
      k 0 = b → Forward k → Leads G.p G.lib ⟨btcdAMD64TxHashBase, k, _, _, fs⟩ _)
  intro k at4 at5 at14 at46 at47 at0 clear
  have start_ : c.u 4 + 18446744073709551400#64 + 8#64 = k 4 + 8#64 := by rw [at4]
  refine leads_boxId (d := G.deep + 248) (cost := idCost G tx) (h := tx.txid) now boxes cells at_b
    one (fun ready caches => ?_) (by region) (by region) (by xgo_side) below (by region) (by region)
    clear at46 at47 at4 at14 (by omega) (by region) (by region) (by omega) ?_
  · rw [start_, ← at0] at ready ⊢
    exact leads_txHash rt libs.witness.msg libs.witness.types libs.witness.types' merkle sizes ready
      (by rw [at4]; region) (by rw [at4, at0]; region) (at0 ▸ box) (at0 ▸ caches) small
  rw [at4]
  intro new
  xgo_next v heap ⟨boxes, mem, shown, value⟩
  rw [List.append_assoc] at mem
  have own : Held G.base (c.u 4 + 18446744073709551400#64) heap (v 0, 32) := boxes.held _ mem
  have far' : Away (v 0, 32) (contextRanges (c.u 4) (c.u 0)) := boxes.away _ mem
  generalize at_h : v 0 = h at *
  clear boxes box room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.hold own
  replace skirts := now.skirts
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(h, 32)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · intro i lt
    interval_cases i
    simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero,
      BitVec.add_assoc]
    exact .hashPointer (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
