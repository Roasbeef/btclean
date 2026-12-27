import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Marked

/-!
# The return of `AddCoin` on x86-64

Checked claims:

* `storeReturn`: the function checks the guard and returns.
* `StoreMarked.back`: the result for a coin that the cache has now.
* `StoreSite.unchanged`: the result for a coin with an unspendable script, which the function leaves
  with the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CoinBase Since StoreBack cacheRoom
  cacheRoom_less changes_copy coinBlock copy_slice mem_block putCoin)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem storeReturn (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (frame : StoreFrame p lib H fs r u m heap)
    (back : StoreBack (user p) H coreAMD64CacheSlots B v (putCoin coins o c) s w under G c d
      (r 2) (r 4 - 4504#64, 4504) m heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 464#64, u, g, heap, fs⟩
      (StoreDone H B v coins s w under G o c d fs r f m) := by
  have stack := site.stack
  have link := site.link
  have top := site.top
  have guard := frame.setting.host.guard
  have guardFixed := frame.setting.host.guardFixed
  have u4 := frame.u4
  have df := frame.df
  have return_ := frame.back
  have s15 := frame.s15
  have s14 := frame.s14
  have s13 := frame.s13
  have s12 := frame.s12
  have s5 := frame.s5
  have s3 := frame.s3
  have sg := frame.sg
  have code' := frame.setting.code .addCoin
  x_run code'
  x_run code'
  have keeps : H.Keeps (s.ranges v ++ G ++ coinBlock d c ++
      [(r 4 - 4504#64, 4504), (r 2, 48)]) m heap := by
    obtain ⟨z, -, step, -⟩ := back
    exact step.through.keeps
  refine handed_back ?_ ?_ ?_ ?_ keeps back
  · rfl
  · x_fact
  · x_keeps
  · x_fact

/-- The cache has the coin. -/
theorem StoreMarked.back (spend : c.isSpendable = true)
    (marked : StoreMarked p lib H B fs v coins s w under G o c d r m u heap) :
    StoreBack (user p) H coreAMD64CacheSlots B v (putCoin coins o c) s w under G c d (r 2)
      (r 4 - 4504#64, 4504) m heap := by
  obtain ⟨-, -, z, xs, y, ys, -, means, -, full⟩ := marked
  rw [putCoin, ite_eq_left spend]
  exact ⟨z, { full.below with cache := full.cache, means := means }, full.step,
    .inl ⟨0, by omega, full.empty⟩⟩

/-- The caller keeps an unspendable coin. -/
theorem StoreSite.unchanged (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (spend : c.isSpendable = false) (changes : Changes [(r 4 - 4504#64, 4504)] m heap) :
    StoreBack (user p) H coreAMD64CacheSlots B v (putCoin coins o c) s w under G c d (r 2)
      (r 4 - 4504#64, 4504) m heap := by
  rw [putCoin, ite_eq_right (by simp [spend])]
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have taken := RV64.Chain.taken_part site.stackTaken deep
  obtain ⟨holds, step⟩ := site.holds.quiet changes taken site.stack.write
    fun f mem => (site.off f mem).symm.mono deep
  have since := Since.changes (H := H) changes (List.forall_mem_singleton.mpr taken)
  refine ⟨s, holds, ((step.more fun f mem => List.mem_append_left _ mem).parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).less (fun _ _ => cacheRoom_less)
      (Nat.zero_le 7), ?_⟩
  have object := site.object
  have copy : Copy m heap (r 2) (r 2) 48 := changes_copy changes
    (List.forall_mem_singleton.mpr
      ((site.apart _ (List.mem_append_right _ (.head _))).mono deep))
  have size := (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans
    ((congrArg (readLE m · 4) (BitVec.add_assoc (r 2) 8#64 28#64)).symm.trans object.script.size)
  have small := site.small
  rcases object.script.place with ⟨short, -⟩ | ⟨long, ptr, -, live⟩
  · rw [ite_eq_left short] at size
    exact .inl ⟨_, short, size⟩
  · rw [ite_eq_right (by omega)] at size
    have mem : (d, c.output.scriptPubKey.code.val.length) ∈ coinBlock d c :=
      mem_block.mpr ⟨long, rfl⟩
    refine .inr ⟨_, small, by omega, size, _, mem, ?_, ?_, fun g inside =>
      (site.block _ mem g (List.mem_append_left _ inside))⟩
    · exact (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans ptr
    · exact since.blocks _ _ (by omega) (object.valid _ mem) live (by simp)

end BtcLean.Impl.ISA.X86.Chain
