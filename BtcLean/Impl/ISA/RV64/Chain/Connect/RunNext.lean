import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The end of a round in the loop of `ConnectBlock`

Checked claims:

* `runNext`: the function goes to the next transaction, or it leaves the loop after the last one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn} {used len i fees cost : Nat}
  {txs : List Tx} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- The number of pointers of 16 bytes. -/
private theorem pointer_count (start : Word) {n : Nat} (few : n < 2 ^ 31) :
    BitVec.sshiftRight (start + BitVec.ofNat 64 (16 * n) - start) 4 = BitVec.ofNat 64 n := by
  rw [add_sub_cancel_word, BitVec.ofNat_mul]
  have small : BitVec.ofNat 64 n < 2147483648#64 := by
    rw [BitVec.lt_def, toNat_small (by omega)]
    exact few
  generalize BitVec.ofNat 64 n = x at small ⊢
  bv_decide

/-- The number of 32 bits for the next index. -/
private theorem next_index {n : Nat} (few : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 1#64)) =
      BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]
  exact sext_word few

/-- The upper half of a small number is zero. -/
private theorem upper_zero {n : Nat} (few : n < 2 ^ 31) :
    BitVec.ofNat 64 n <<< 32 >>> 32 = BitVec.ofNat 64 n := by
  have small : BitVec.ofNat 64 n < 2147483648#64 := by
    rw [BitVec.lt_def, toNat_small (by omega)]
    exact few
  generalize BitVec.ofNat 64 n = x at small ⊢
  bv_decide

set_option maxRecDepth 65536 in
/-- The end of a round. The vector with the undo data of a coinbase is empty. -/
theorem runNext (site : RunSite p lib r C txs e rest b m) (lt : i < txs.length)
    (same : Keeps lateKept w u) (none1 : readLE heap (r 2 - 2128#64) 8 = 0#64)
    (none2 : readLE heap (r 2 - 2120#64) 8 = 0#64)
    (now : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2554#64, w, heap⟩ fun t =>
      t.pc = (if i + 1 < txs.length then coreRV64ConnectBlockBase + 1810#64
        else coreRV64ConnectBlockBase + 2656#64) ∧ t.regs 14 = b ∧
      RunState V lib cell r C K F m 0#64 (i + 1) cost fees coins used F' o len t.regs t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  obtain ⟨index, total, sum⟩ := id now.numbers
  have code' := connectSpends_loaded (now.saved.code .connectBlock)
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ :=
    id (VectorAt.frozen site.block now.memory.over.same)
  have few := site.few
  rv_run code'
  rv_run code'
  rv_run code'
  rw [next_index (by omega), upper_zero (by omega), pointer_count start few,
    toNat_small (by omega), toNat_small (by omega)]
  obtain rfl : start = b := by
    rw [← first, site.block.header.first now.memory.over.same 8 (by decide), site.start]
  refine leads_pause (known := fun next => Changes [(r 2 - 3104#64, 8), (r 2 - 3072#64, 8),
    (r 2 - 2992#64, 8)] heap next ∧ RunNumbers r (i + 1) cost fees next)
      ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro next ⟨stores, numbers⟩
  have still := changes_frozen (p := p) stores (by rv_each ⟨by region, by region, by region⟩)
  clear code'
  refine .done ⟨rfl, by rv_fact, now.count stores still ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, ?_⟩ numbers⟩
  clear u2 u8 u9 u21 u24 u26
  dsimp only
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
