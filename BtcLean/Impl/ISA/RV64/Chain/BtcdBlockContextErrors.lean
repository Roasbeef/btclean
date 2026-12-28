import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockContextState
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCached

/-!
  # The errors of checkBlockContext in btcd on RV64

  Checked claims:
  * `contextError_final`: the error for a transaction that is not final is a RuleError.
  * `contextError_weight`: so is the error for a block that is too heavy.
  * `contextError_bare`: so is the error for witness data before segwit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {D : DeploymentView} {c : SanityCall}
  {more old : List (Word × Nat)} {e : Nat}
  {q : Nat → Word} {heap : Memory} {tx : Tx} {b : Word}

/-- The function returns a RuleError. The answers about soft forks are still right. -/
def ContextRefused (G : Program) (D : DeploymentView) (old : List (Word × Nat)) (c : SanityCall)
    (q : Nat → Word) (heap : Memory) : Prop :=
  q 10 = ruleErrorTable ∧ Answers D G c.A.mem old heap

/-- From this place on the function returns a RuleError. -/
def ContextError (G : Program) (D : DeploymentView) (old : List (Word × Nat)) (c : SanityCall)
    (at_ : Word) (q : Nat → Word) (heap : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, q, heap⟩
    (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
      (ContextRefused G D old c))

set_option maxRecDepth 65536 in
/-- The block is too heavy. -/
theorem contextError_weight (libs : BlockContextLibs G S) (room : BlockContextRoom G c)
    (st : BlockContextState G S D old c more (3 * G.fee + e) q heap) :
    ContextError G D old c 0x2fb5d2#64 q heap := by
  obtain ⟨now, stock, ⟨jumps, -, -, -, -, -, code, -, -, -⟩, top, thread, back, chain, self, node,
    msg⟩ := st
  have rt := libs.witness.rt
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := libs.witness.gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 :=
    libs.witness.gl.ruleError.read 0 8 24 (by decide)
  have limit : Within S.I (0x5e2f98#64, 8) := libs.weight.own
  have limit' : Shown G.p.readable 8 (0x5e2f98#64, 8) := libs.weightShown
  unfold ContextError
  go_hold limit
  replace stock := stock.input limit
  go_run
  go_stock rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  replace stock := gain _ unseen
  go_run
  go_stock rt.sprintf _ _ _ [(u 10, 8), (0x5e2f98#64, 8)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  replace stock := gain _ text.unseen
  go_run
  go_stock rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  replace stock := gain _ new.unseen
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨by tx_fact, Stock.answers (by context_stock)⟩

set_option maxRecDepth 65536 in
/-- A transaction has witness data before segwit. -/
theorem contextError_bare (libs : BlockContextLibs G S) (room : BlockContextRoom G c)
    (st : BlockContextState G S D old c more (3 * G.fee + e) q heap) :
    ContextError G D old c 0x2fb6c4#64 q heap := by
  obtain ⟨now, stock, ⟨jumps, -, -, -, -, -, code, -, -, -⟩, top, thread, back, chain, self, node,
    msg⟩ := st
  have rt := libs.witness.rt
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := libs.witness.gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 :=
    libs.witness.gl.ruleError.read 0 8 24 (by decide)
  unfold ContextError
  go_run
  go_stock rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  replace stock := gain _ new.unseen
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨by tx_fact, Stock.answers (by context_stock)⟩

set_option maxRecDepth 65536 in
/-- A transaction is not final. The frame has its address. -/
theorem contextError_final (libs : BlockContextLibs G S) (room : BlockContextRoom G c)
    (st : BlockContextState G S D old c more (idCost G tx + 2 * G.fee + e) q heap) {i : Nat}
    (at_b : c.bs[i]? = some b) (one : c.txs[i]? = some tx) (box : BoxAt G S b tx)
    (small : tx.strippedSize < 2 ^ 31) (slot : readLE heap (c.sp + 112#64) 8 = b) :
    ContextError G D old c 0x2fb4f8#64 q heap := by
  obtain ⟨now, stock, ⟨jumps, -, -, -, -, -, code, -, merkle, sizes⟩, top, thread, back, chain,
    self, node, msg⟩ := st
  have rt := libs.witness.rt
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := libs.witness.gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 :=
    libs.witness.gl.ruleError.read 0 8 24 (by decide)
  have mem : (b + 8#64, 24) ∈ boxCells c.bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? at_b, rfl⟩
  have far : Apart (c.sp + 8#64, 8) (b, 64) := by
    refine box_far (now.less (w' := [(c.sp + 8#64, 8)]) (l' := []) (n' := []) (by region)
      (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => stock.cell_away _ mem (c.sp, 208) (.head _) x other
      ((by region : Part (c.sp + 8#64, 8) (c.sp, 208)) x hit)
  unfold ContextError
  go_run
  refine (fun call => call _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact))
    (?_ : ∀ u : Nat → Word, u 1 = 0x2fb4fe#64 → u 2 = c.sp → u 27 = G.thread → u 10 = b →
      Leads G.p G.lib ⟨btcdRV64TxHashBase, u, _⟩ _)
  intro u ret top thread at10
  have cost : idCost G tx = 4 * G.fee + 2 * tx.strippedSize := rfl
  refine leads_stockId now stock at_b one (d := G.deep + 240) (cost := idCost G tx) (h := tx.txid)
    (fun ready caches => ?_) .refl (by region) (by rw [ret]; decide) top thread (by omega)
    (by region) (by region) (by omega) ?_
  · have := leads_txHash (r := u) (tx := tx) (hs := c.hs ++ more) rt libs.witness.msg
      libs.witness.types libs.witness.types' jumps merkle sizes (by rwa [top, at10])
      (by rw [top]; region) (by rwa [top, at10]) (by rwa [at10]) (by rwa [at10]) small
    simpa only [top, at10, idCost] using this
  rw [ret]
  intro new v heap top thread was now still spares ⟨stock, mem, shown, value⟩ frozen
  rv_transport frozen
  rw [List.append_assoc] at mem
  obtain ⟨own, away, stock⟩ := stock.hold mem
  generalize at_h : v 10 = h at *
  clear was
  replace now := now.hold own
  replace skirts := now.skirts
  go_run
  go_stock rt.sprintf _ _ _ [(h, 32)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · intro i lt
    interval_cases i
    simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  replace stock := gain _ text.unseen
  go_run
  go_stock rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  replace stock := gain _ new.unseen
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨by tx_fact, Stock.answers (by context_stock)⟩

end BtcLean.Impl.ISA.RV64.Chain
