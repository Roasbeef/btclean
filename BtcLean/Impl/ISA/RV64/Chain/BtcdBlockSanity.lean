import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockBody
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockFront
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions

/-!
  # btcd's checkBlockSanity on RV64

  The function checks everything about a block that needs no other block. Here
  the block already has its btcutil.Tx structures, so `Block.Transactions` only
  returns them.

  Checked claims:
  * `leads_blockSanity`: the function returns no error exactly if the header
    passes the checks of `SanityVerdict` and the body passes `BodyChecked`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {d p : Word} {len cap : Nat} {limit : Int} {times : Nat → Prop}
  {b : BtcLean.Block}

/-- This pays for the check of a block with these transactions. -/
def sanityCost (G : Program) (V : SetView) (txs : List Tx) : Nat := 16 * G.fee + bodyCost G V txs

/-- The result of the check. The clock shows one of the `times`. The function
returns nil if the header and the body are right. Then the caches have more ids. -/
def BlockVerdict (G : Program) (m : Memory) (hs : List (Word × Nat)) (bs : List Word)
    (b : BtcLean.Block) (limit : Int) (check : Bool) (times : Nat → Prop) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ error, SanityVerdict limit b.header check times error ∧
    Verdict (error = none ∧ BodyChecked b) (q 10) ∧
      (error = none ∧ BodyChecked b → ∃ new, NewCaches G m hs bs b.txs.val new heap)

set_option maxRecDepth 65536 in
/-- checkBlockSanity gets a block, the limit, a clock and the flags. -/
theorem leads_blockSanity (libs : SanityLibs G S V p times) (code : SanityCode G m)
    (ready : Ready G S r m ([(r 2 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 584 + 576)
      (sanityCost G V b.txs.val))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40)) (box : BlockBoxAt G S (r 10) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 10 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (max : BigAt G S (r 11) d len cap limit) (source : r 12 = 0x5ebc50#64) (clock : r 13 = p)
    (size : b.size < 2 ^ 32) (caches : List.Forall₂ (Caches G m hs) bs b.txs.val) :
    Leads G.p G.lib ⟨btcdRV64BlockSanityBase, r, m⟩ (Returned G ⟨btcdRV64BlockSanityBase, r, m⟩
      ([(r 2 + 8#64, 40)] ++ boxCells bs) (sanityCost G V b.txs.val)
      (BlockVerdict G m hs bs b limit (r 14 &&& 2#64 == 0#64) times)) := by
  have shown : Shown G.p.readable 8 (r 10, 8) := by
    have := box.shown
    region
  refine leads_sanityFront libs code ready args shown box.own box.msg max source clock size caches
    (fun s error verdict no back => back.imp fun q heap value => ⟨error, verdict,
      ⟨fun yes => absurd yes.2.length (no yes.1), fun _ => value⟩,
      fun yes => absurd yes.2.length (no yes.1)⟩) fun verdict fits room q heap st => ?_
  generalize eq : sanityCall r m bs b.txs.val hs (16 * G.fee + bodyCost G V b.txs.val) = c at *
  have cr : c.r = r := by rw [← eq]; rfl
  have ctxs : c.txs = b.txs.val := by rw [← eq]; rfl
  have cbs : c.bs = bs := by rw [← eq]; rfl
  have entry : c.A = ⟨r 2, [(r 2 + 8#64, 40)] ++ boxCells bs, sanityCost G V b.txs.val, m⟩ := by
    rw [← eq]; rfl
  have chs : c.hs = hs := by rw [← eq]; rfl
  obtain ⟨now, boxes, ⟨jumps, code, sizes, merkle, sigOps, header, work, time⟩, top, thread, back,
    self, msg_⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨at10, at11, cap', at12, few, small⟩
  · rwa [cr]
  have body := leads_sanityBody (c := c) (b := b) (cap := cap') libs room (by rwa [cr]) ctxs
    (by rwa [cr, cbs, ctxs]) size fits (by rwa [ctxs]) small (r := q) (m := heap)
    (by rw [ctxs]; sanity_state) at10 (by rwa [ctxs]) at12
  rw [entry, cr] at body
  refine body.mono fun s back => back.imp fun q heap ⟨value, new⟩ => ?_
  rw [entry, chs, cbs, ctxs] at new
  exact ⟨none, verdict, ⟨fun yes => value.1 yes.2, fun no => value.2 fun body => no ⟨rfl, body⟩⟩,
    fun yes => new yes.2⟩

end BtcLean.Impl.ISA.RV64.Chain
