import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Lent
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Start
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The script that the entry had before

Checked claims:

* `CacheEntryAt.script`: the size word of an entry tells whether its script has a block.
* `storeFree`: the machine code that returns this block to the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {e : Entry} {a cell d : Word}
  {n : Nat} {r u : Nat → Word} {m heap : Memory}

/-- The word with the size of the script, as the processor compares it. -/
abbrev scriptSize (m : Memory) (x : Word) : Word :=
  BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (x + 108#64) 4))

/-- The size word of an entry tells whether its script has a block. -/
theorem CacheEntryAt.script (h : CacheEntryAt p H e m) (settled : e.lent = false)
    (stack : a.toNat + 4480 ≤ 2 ^ 64) (off : ∀ b ∈ e.blocks, Apart (a, 4480) b) :
    (¬28 < (scriptSize m e.node).toNat ∧ e.blocks = []) ∨
      28 < (scriptSize m e.node).toNat ∧ ∃ n, 0 < n ∧
        e.blocks = [(readLE m (e.node + 80#64) 8, n)] ∧
        H.block m (readLE m (e.node + 80#64) 8) n := by
  have at_ := h.coin
  unfold EntryCoin at at_
  unfold Entry.blocks at off ⊢
  unfold scriptSize
  cases some : e.coin with
  | none =>
    rw [some] at at_
    have size := (at_.resolve_left (by simp [settled])).size
    rw [BitVec.add_assoc] at size
    change readLE m (e.node + 108#64) 4 = 0#64 at size
    rw [size]
    exact .inl ⟨by decide, rfl⟩
  | some coin =>
    rw [some] at at_ off
    dsimp only at at_ off ⊢
    obtain ⟨size, place, wrap, -⟩ := at_.script
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at size place
    have blocks : coinBlock e.place coin =
        scriptBlock e.place coin.output.scriptPubKey.code.val.length := rfl
    rw [blocks] at off ⊢
    generalize coin.output.scriptPubKey.code.val.length = n at *
    rcases place with ⟨short, -⟩ | ⟨long, ptr, -, live⟩
    · rw [ite_eq_left short] at size
      refine .inl ⟨?_, List.eq_nil_iff_forall_not_mem.mpr fun b mem => ?_⟩
      · rw [size, sext_word (by omega), toNat_small (by omega)]
        omega
      · exact absurd (mem_block.mp mem).1 (by omega)
    · rw [ite_eq_right (by omega)] at size
      have gap := off _ (mem_block.mpr ⟨long, rfl⟩)
      refine .inr ⟨(long_size long (script_room gap stack wrap) size).1, n, by omega, ?_, ?_⟩
      · rw [ptr, scriptBlock, ite_eq_right (by omega)]
      · rw [ptr]
        exact live

set_option maxRecDepth 65536 in
/-- The code frees the block at D. -/
theorem storeFree (setting : CoinSetting p lib H cell heap) (top : u 2 = r 2 - 128#64)
    (stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480))
    (field : Shown p.readable 8 (u 8, 120)) (ptr : readLE heap (u 8 + 80#64) 8 = d)
    (block : H.block heap d n) :
    Leads p lib ⟨coreRV64AddCoinBase + 646#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 256#64)
      fun q out => q 19 = 0#64 ∧ Keeps [2, 3, 4, 8, 9, 18, 20, 22, 23, 27] q u ∧
        Frozen p heap out ∧ H.Release [(r 2 - 4224#64, 4096)] heap out d n) := by
  have heaps := setting.heaps
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .addCoin
  rv_run code' 256
  rv_heap (leads_free (n := n) heaps) with q out same keeps release
  have still : Frozen p heap out := by assumption
  rw [BitVec.sub_sub] at release
  have code' := setting.code .addCoin
  rv_run code' 256
  exact reached ⟨by rv_fact, by rv_keeps, still, release⟩

end BtcLean.Impl.ISA.RV64.Chain
