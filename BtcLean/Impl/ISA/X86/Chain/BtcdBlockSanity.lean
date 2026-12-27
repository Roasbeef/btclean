import BtcLean.Impl.ISA.X86.Chain.BtcdBlockBody
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockFront

/-!
  # btcd's checkBlockSanity on x86-64

  The function checks a block without its context. The structure btcutil.Block
  already has the slice of its transactions. The caches of the transactions may
  have ids from earlier calls.

  Checked claims:
  * `leads_blockSanity`: the function returns nil if and only if the header
    passes the checks of `SanityVerdict` and the body passes `BodyChecked`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given SetView NewCaches Caches BigAt boxCells)
open BtcLean.Impl.ISA.RV64.Chain (SanityVerdict)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : SetView} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {d p fs : Word} {len cap : Nat} {limit : Int} {times : Nat → Prop}
  {b : BtcLean.Block} {f : Flags}

/-- This pays for the check of a block with these transactions. -/
def sanityCost (G : Program) (V : SetView) (txs : List Tx) : Nat := 16 * G.fee + bodyCost G V txs

/-- The result of the check. The clock shows one of the `times`. The function
returns nil if the header and the body are right. Then the caches have more ids. -/
def BlockVerdict (G : Program) (m : Memory) (hs : List (Word × Nat)) (bs : List Word)
    (b : BtcLean.Block) (limit : Int) (check : Bool) (times : Nat → Prop) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ error, SanityVerdict limit b.header check times error ∧
    Verdict (error = none ∧ BodyChecked b) (q 0) ∧
      (error = none ∧ BodyChecked b → ∃ new, NewCaches G.base m hs bs b.txs.val new heap)

set_option maxRecDepth 65536 in
/-- checkBlockSanity gets a block, the limit, a clock and the flags. -/
theorem leads_blockSanity (libs : SanityLibs G S V p times) (code : SanityCode G m)
    (ready : Ready G S r m ([(r 4 + 8#64, 40)] ++ boxCells bs) hs (G.deep + 592 + 584)
      (sanityCost G V b.txs.val))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40)) (box : BlockBoxAt G S (r 0) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 0 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (max : BigAt G.base S (r 3) d len cap limit) (source : r 1 = 0xb00940#64) (clock : r 7 = p)
    (size : b.size < 2 ^ 32) (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val) :
    Leads G.p G.lib ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 40)] ++ boxCells bs) (sanityCost G V b.txs.val)
        (BlockVerdict G m hs bs b limit (r 6 &&& 2#64 == 0#64) times)) := by
  have shown : Shown (reads G.p) 8 (r 0, 8) := by
    have := box.shown
    region
  refine leads_sanityFront libs code ready args shown box.own box.msg max source clock size caches
    (fun s error verdict no back => back.imp fun q heap value => ⟨error, verdict,
      ⟨fun yes => absurd yes.2.length (no yes.1), fun _ => value⟩,
      fun yes => absurd yes.2.length (no yes.1)⟩) fun verdict fits room q g heap st => ?_
  sanity_open room st
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨at0, at3, cap', at1, few, small⟩
  have st : SanityState G S (sanityCall r m bs b.txs.val hs (16 * G.fee + bodyCost G V b.txs.val))
      [] (bodyCost G V b.txs.val) q heap := by xsanity_state
  have body := fun g => leads_sanityBody (f := f) (g := g) (fs := fs) libs room box rfl at_bs size
    fits few small st at0 at3 at1
  exact (body _).mono fun s back => back.imp fun q heap ⟨value, new⟩ =>
    ⟨none, verdict, ⟨fun yes => value.1 yes.2, fun no => value.2 fun body => no ⟨rfl, body⟩⟩,
      fun yes => new yes.2⟩

end BtcLean.Impl.ISA.X86.Chain
