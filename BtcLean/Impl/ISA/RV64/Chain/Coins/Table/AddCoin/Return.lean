import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Marked

/-!
# The return of `AddCoin`

Checked claims:

* `storeReturn`: the function checks the guard and returns.
* `StoreMarked.back`: the result for a coin that the cache has now.
* `StoreSite.unchanged`: the result for a coin with an unspendable script, which the function leaves
  with the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem storeReturn (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (frame : StoreFrame p lib H cell v r u heap)
    (back : StoreBack p H coreRV64CacheSlots B v (putCoin coins o c) s w under G c d (r 12)
        (r 2 - 4480#64, 4480) m
      heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 390#64, u, heap⟩
      (StoreDone p H B v coins s w under G o c d r m) := by
  have stack := site.stack
  have link := site.link
  obtain ⟨⟨setting, u2, kept, saved, sg⟩, u9, u18, u20, u22, u23⟩ := frame
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26⟩ := saved
  obtain ⟨-, -, -, guard, guardFixed, -, -⟩ := id setting.host
  have code' := setting.code .addCoin
  rv_run code'
  rv_run code'
  have keeps : H.Keeps (s.ranges v ++ G ++ coinBlock d c ++ [(r 2 - 4480#64, 4480), (r 12, 48)]) m
      heap := by
    obtain ⟨z, -, step, -⟩ := back
    exact step.through.keeps
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps back

/-- The cache has the coin. -/
theorem StoreMarked.back (spend : c.isSpendable = true)
    (marked : StoreMarked p lib H B cell v coins s w under G o c d r m u heap) :
    StoreBack p H coreRV64CacheSlots B v (putCoin coins o c) s w under G c d (r 12)
        (r 2 - 4480#64, 4480) m heap := by
  obtain ⟨-, z, xs, y, ys, -, means, -, full⟩ := marked
  rw [putCoin, ite_eq_left spend]
  exact ⟨z, { full.below with cache := full.cache, means := means }, full.step,
    .inl ⟨0, by omega, full.empty⟩⟩

/-- The caller keeps an unspendable coin. -/
theorem StoreSite.unchanged (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (spend : c.isSpendable = false) (changes : Changes [(r 2 - 4480#64, 4480)] m heap) :
    StoreBack p H coreRV64CacheSlots B v (putCoin coins o c) s w under G c d (r 12)
        (r 2 - 4480#64, 4480) m heap := by
  rw [putCoin, ite_eq_right (by simp [spend])]
  obtain ⟨holds, step⟩ := site.holds.quiet changes site.stackTaken site.stack.write site.off
  have since := Since.changes (H := H) changes (List.forall_mem_singleton.mpr site.stackTaken)
  refine ⟨s, holds, ((step.more fun f mem => List.mem_append_left _ mem).parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (fun _ _ => cacheRoom_less)
      (Nat.zero_le 7), ?_⟩
  have object := site.object
  have copy : Copy m heap (r 12) (r 12) 48 := changes_copy changes
    (List.forall_mem_singleton.mpr (site.apart _ (by simp)))
  have size := (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans
    ((congrArg (readLE m · 4) (BitVec.add_assoc (r 12) 8#64 28#64)).symm.trans object.script.size)
  have small := site.small
  rcases object.script.place with ⟨short, -⟩ | ⟨long, ptr, -, live⟩
  · rw [ite_eq_left short] at size
    exact .inl ⟨_, short, size⟩
  · rw [ite_eq_right (by omega)] at size
    have mem : (d, c.output.scriptPubKey.code.val.length) ∈ coinBlock d c :=
      mem_block.mpr ⟨long, rfl⟩
    refine .inr ⟨_, small, by omega, size, _, mem, ?_, ?_, fun f inside =>
      site.block _ mem f (List.mem_append_left _ inside)⟩
    · exact (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans ptr
    · exact since.blocks _ _ (by omega) (object.valid _ mem) live (by simp)

end BtcLean.Impl.ISA.RV64.Chain
