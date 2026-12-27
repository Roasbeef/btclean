import BtcLean.Impl.ISA.X86.Chain.CalculateSequenceLocks
import BtcLean.Impl.ISA.X86.Chain.LockTimes

/-!
  # The relative lock time check in Core on x86-64

  `SequenceLocks` computes the two locks of a transaction and compares them
  with the height of the block and the median time past of its parent. The
  compiler inlined `EvaluateSequenceLocks` and the median.

  Checked claims:
  * `leads_sequenceLocks`: the function returns the result of `sequenceLocks`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide LockSort LockTimes

variable {p : Permissions} {lib : Library} {fs b : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {tx : Tx} {hs : List Nat} {e : Word × BlockHeader} {rest : Branch} {enforce : Bool}

set_option maxRecDepth 65536 in
/-- `SequenceLocks` for the transaction at RDI, the flags in ESI, the heights of
its coins at RDX and the block at RCX returns one in AL if the block is above
the relative locks. -/
theorem leads_sequenceLocks (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (index : Linked p CoreHeaderAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (object : TxAt (user p) (r 7) tx m)
    (flags : (r 6).setWidth 32 &&& 1#32 = if enforce then 1#32 else 0#32)
    (table : HeightTable (user p) (r 2) b hs m) (tableStack : Apart (r 4 - 4584#64, 4584) (r 2, 16))
    (heightsStack : Apart (r 4 - 4584#64, 4592) (b, 4 * hs.length))
    (same : hs.length = tx.body.inputs.val.length) (chain : BranchAt (user p) (e :: rest) m)
    (tip : r 1 = e.1) (some : rest ≠ []) (low : ∀ h ∈ hs, h ≤ rest.length)
    (small : rest.length + 2 ^ 16 ≤ 2 ^ 31) :
    Leads p lib ⟨coreAMD64SequenceLocksBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64SequenceLocksBase, r, f, m, fs⟩
        [(r 4 - 4584#64, 4584), (b, 4 * hs.length)] fun q _ =>
        (q 0).setWidth 8 = if sequenceLocks enforce tx.body hs rest.length rest.headers then 1#8
          else 0#8) := by
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .sequenceLocks
  have own : Owned (reads p) (writes p) 4 (b, 4 * hs.length) := table.own
  have chain' := fun _ : Unit => chain.2
  obtain ⟨shown, fixed⟩ := chain.1.links.user
  have previous := chain.1.previous
  have level := chain.1.height
  have height := chain.1.small
  have live := host.live (a := rest.tip) (by
    cases rest with
    | nil => exact absurd rfl some
    | cons d rest => have := chain.2.1.links.user.1; rw [Branch.tip]; region)
  have heightsStack' : Apart (r 4 + 18446744073709551424#64 - 4392#64, 4400)
      (b, 4 * hs.length) := by region
  x_run code'
  x_call leads_calculateSequenceLocks (tx := tx) (enforce := enforce) (e := e) (rest := rest)
    host code index (table := by
      simp only [↓readPut]
      exact table.keep (r := (r 4 - 4584#64, 4584)) (by region) tableStack (by region))
    with q heap' changes' ⟨v0, v2, fits⟩
  clear object flags heightsStack' tableStack
  simp only [SequenceLoop.touched, ↓readPut, subLiteral, BitVec.add_assoc, addLiterals] at changes'
  have code' := code .sequenceLocks
  unfold sequenceLocks
  generalize calculateSequenceLocks enforce tx.body hs
    (ancestorMedianTimePast rest.length rest.headers) = l at v0 v2 fits ⊢
  x_run code' 80
  refine leads_branch (fun none => absurd none live) fun _ => ?_
  have code' := code .sequenceLocks
  x_run code' 80
  obtain ⟨d, below, eq⟩ : ∃ d below, rest = d :: below := by
    cases rest with
    | nil => exact absurd rfl some
    | cons d below => exact ⟨d, below, rfl⟩
  have links := chain.1.links
  refine gather (j := 10) (es := rest) (y := rest.length) (l := l) (a := e.1) (e := d)
    (rest := below) host stack own eq (by decide)
    (sorting host link stack top ?_ (slots_stamp _ rfl)) ?_ (by rw [← eq]; exact chain' ()) ?_ ?_
  · rw [eq, List.length_cons]
    omega
  · constructor
    case times => intro j le lt; omega
    case u14 =>
      simp only [↓readPut, subLiteral, BitVec.add_assoc]
      exact congrArg (r 4 + ·) (by decide)
    case low =>
      rw [← v0]
      x_fact
      rw [BitVec.ushiftRight_zero]
    all_goals x_fact
  all_goals x_fact
  rw [eq]
  rfl

end BtcLean.Impl.ISA.X86.Chain
