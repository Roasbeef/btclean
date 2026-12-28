import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.X86.Chain.BlockContextLibs
import BtcLean.Impl.ISA.X86.Chain.BlockContextState
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdContextVersion
import BtcLean.Impl.ISA.X86.Chain.BtcdSerializedHeight

/-!
  # The height of the coinbase in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextHeight`: the function rejects a block whose coinbase does not have the
    height, and otherwise goes on at the second question about a deployment.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (DeploymentView Given NetworkAt VersionsAt count_lt count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (coinbase_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {e height : Nat} {b : BtcLean.Block}
  {p : PowParams} {v : HeaderVersionParams} {f : Flags} {fs : Word}

/-- The code compares the version as a number of 32 bits. -/
private theorem version_same (h : BlockHeader) :
    BitVec.setWidth 32 (BitVec.ofNat 64 h.version.toNat) = h.version.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := h.version.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
  omega

set_option maxRecDepth 65536 in
/-- The version of the block is high enough. The function goes on at `0x7cb91a` if the
coinbase starts with the height or if it need not. -/
theorem leads_contextHeight {post : State → Prop} (libs : BlockContextLibs G S)
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b)
    (net : NetworkAt G.base S (c.u 0) p)
    (versions : VersionsAt S (readLE S.start (c.u 0 + 48#64) 8) v) (low : height < 2 ^ 31)
    (new : v.bip34Height ≤ height → 2 ≤ b.header.signedVersion) {tx : Tx} {rest : List Tx}
    (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) {more : List (Word × Nat)}
    {r : Nat → Word} {g : Flags} {m : Memory}
    (st : BlockContextState G S D old c more (11 * G.fee + 34 + e) r m)
    (level : readLE m (c.u 4 + 18446744073709551464#64) 4 = BitVec.ofNat 64 height)
    (at1 : r 1 = BitVec.ofNat 64 height)
    (bad : ¬(v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) →
      ∀ s, Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextRefused G D old c) s → post s)
    (good : (v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) →
      ∀ q g heap, BlockContextState G S D old c more e q heap → q 0 = c.u 0 →
      Leads G.p G.lib ⟨0x7cb91a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7cb8b8#64, r, g, m, fs⟩ post := by
  have cheap := st.cheaper (e' := e) (by omega)
  context_open room st
  have shown₁ : Shown (reads G.p) 8 _ := box.msg.header.shown
  have own₁ := box.msg.header.own
  have version := box.msg.header.version
  have value : b.header.version.toBitVec.toInt = b.header.signedVersion := rfl
  have shown₂ : Shown (reads G.p) _ _ := net.shown
  have field := net.field
  have shown₃ : Shown (reads G.p) _ _ := net.params.shown
  have own₃ := net.params.own
  have two := versions.two
  have small := versions.small.1
  generalize ptr : readLE S.start (c.u 0 + 48#64) 8 = a at *
  obtain ⟨first, single, -⟩ := (coinbase_slots tx).mp base
  have input : tx.body.inputs.val = [first.input] := by rw [← slots_inputs, single]; rfl
  have items := box.txs
  rw [txs] at items
  obtain ⟨shown0, inside0, one, -⟩ := rows_cons items
  replace shown0 : Shown (reads G.p) 8 _ := shown0
  xgo_run
  rw [version_same, value]
  by_cases low_ : b.header.signedVersion < 2
  · rw [ite_eq_left low_]
    xgo_run 602
    exact good (fun at_ => absurd (new at_) (not_le.mpr low_)) _ _ _ (by xcontext_state)
      (by xtx_fact)
  rw [ite_eq_right low_]
  xgo_run
  simp only [narrow_ofNat, toInt_small32 small, toInt_small32 low]
  by_cases early : (height : Int) < v.bip34Height
  · rw [ite_eq_left early]
    exact good (fun at_ => absurd at_ (not_le.mpr (Int.ofNat_lt.mp early))) _ _ _
      (by xcontext_state) (by xtx_fact)
  rw [ite_eq_right early]
  replace early := Int.ofNat_lt.not.mp early
  xgo_run
  xgo_stock leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  xgo_run
  rw [ite_eq_right (count_ne_zero box.count.small (by simp [txs]))]
  xgo_run
  xgo_stock leads_serializedHeight (tx := tx) (h := height) libs.height code _ _ _ input low
    with u heap verdict
  · rw [narrow_ofNat, wide_small (by omega)]
  have same : (v.bip34Height ≤ height → coinbaseHeightPrefix height <+: b.firstScriptSig) ↔
      coinbaseHeightPrefix height <+: first.input.scriptSig.code.val := by
    simp [not_lt.mp early, Block.firstScriptSig, txs, input]
  rw [same] at good bad
  xgo_run
  by_cases fits : coinbaseHeightPrefix height <+: first.input.scriptSig.code.val
  · rw [verdict.1 fits, ite_eq_left rfl]
    xgo_run 602
    exact good fits _ _ _ (by xcontext_state) (by xtx_fact)
  rw [ite_eq_right (by rw [verdict.2 fits]; decide)]
  xgo_run
  refine Leads.mono ?_ (bad fits)
  clear room bad good
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_return
  exact ⟨verdict.2 fits, Stock.answers (by xcontext_stock)⟩

end BtcLean.Impl.ISA.X86.Chain
