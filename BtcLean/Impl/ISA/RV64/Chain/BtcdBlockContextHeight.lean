import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockContextState
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdSerializedHeight

/-!
  # The height of the coinbase in btcd's checkBlockContext on RV64

  Checked claims:
  * `leads_contextHeight`: the function rejects a block whose coinbase does not have the
    height, and otherwise goes on at the second question about a deployment.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {e height : Nat} {b : BtcLean.Block}
  {p : PowParams} {v : HeaderVersionParams}

set_option maxRecDepth 65536 in
/-- The version of the block is high enough. The function goes on at `0x2fb586` if the
coinbase starts with the height or if it need not. -/
theorem leads_contextHeight {post : Btcd.RiscV.State → Prop} (libs : BlockContextLibs G S)
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.r 11) b)
    (net : NetworkAt G S (c.r 10) p)
    (versions : VersionsAt S (readLE S.start (c.r 10 + 48#64) 8) v) (low : height < 2 ^ 31)
    (new : v.bip34Height ≤ height → 2 ≤ b.header.signedVersion) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) {more : List (Word × Nat)}
    {r : Nat → Word} {m : Memory}
    (st : BlockContextState G S D old c more (11 * G.fee + 34 + e) r m)
    (level : readLE m (c.sp + 64#64) 4 = BitVec.ofNat 64 height)
    (at5 : r 5 = BitVec.ofNat 64 height)
    (bad : ¬(v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) →
      ∀ s, Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
        (ContextRefused G D old c) s → post s)
    (good : (v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) →
      ∀ q heap, BlockContextState G S D old c more e q heap → q 10 = c.r 10 →
      Leads G.p G.lib ⟨0x2fb586#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2fb542#64, r, m⟩ post := by
  have cheap := st.cheaper (e' := e) (by omega)
  obtain ⟨now, stock, ⟨jumps, work, header, context, points, time, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shown₁ := box.msg.header.shown
  have own₁ := box.msg.header.own
  have version := box.msg.header.version
  have value := version_signed b.header
  have shown₂ := net.shown
  have field := net.field
  have shown₃ := net.params.shown
  have own₃ := net.params.own
  have two := versions.two
  have small := versions.small.1
  generalize ptr : readLE S.start (c.r 10 + 48#64) 8 = a at *
  obtain ⟨first, single, -⟩ := (coinbase_slots tx).mp base
  have input : tx.body.inputs.val = [first.input] := by rw [← slots_inputs, single]; rfl
  have items := box.txs
  rw [txs] at items
  obtain ⟨shown0, inside0, one, -⟩ := items
  go_run
  rw [value]
  by_cases low_ : b.header.signedVersion < 2
  · rw [ite_eq_left low_]
    go_run 414
    exact good (fun at_ => absurd (new at_) (not_le.mpr low_)) _ _ (by context_state) (by tx_fact)
  rw [ite_eq_right low_]
  go_run
  rw [height_signed low, height_signed small]
  by_cases early : height < v.bip34Height
  · rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr early)]
    exact good (fun at_ => absurd at_ (not_le.mpr early)) _ _ (by context_state) (by tx_fact)
  rw [ite_eq_right ((count_lt (by omega) (by omega)).not.mpr early)]
  go_run
  go_stock leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  go_run
  rw [ite_eq_right (count_ne_zero box.count.small (by simp [txs]))]
  go_run
  go_stock leads_serializedHeight (tx := tx) (h := height) libs.height jumps code _ _ _ input low
    with u heap verdict
  · simpa only [↓readPut] using height_signed low
  have same : (v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) ↔
      coinbaseHeightPrefix height <+: first.input.scriptSig.code.val := by
    simp [not_lt.mp early, Block.firstScriptSig, txs, input]
  rw [same] at good bad
  go_run
  by_cases fits : coinbaseHeightPrefix height <+: first.input.scriptSig.code.val
  · rw [verdict.1 fits, ite_eq_left rfl]
    go_run 414
    exact good fits _ _ (by context_state) (by tx_fact)
  rw [ite_eq_right (by rw [verdict.2 fits]; decide)]
  go_run
  exact (room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨verdict.2 fits, stock.answers⟩).mono (bad fits)

end BtcLean.Impl.ISA.RV64.Chain
