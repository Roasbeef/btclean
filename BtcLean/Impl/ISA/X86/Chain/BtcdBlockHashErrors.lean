import BtcLean.Impl.ISA.X86.Chain.BtcdBlockErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes

/-!
  # The errors of checkBlockSanity with hashes on x86-64

  Two of the messages contain hashes: the message for a wrong merkle root and
  the message for a transaction that is in the block twice.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Held)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {q : Nat → Word} {heap : Memory} {h fs : Word} {f g : Flags}

set_option maxRecDepth 65536 in
/-- The header has another merkle root, which is at `h`. -/
theorem blockError_root (rt : Runtime G) (gl : Globals G S) (types : BtcdTypes S)
    (room : SanityRoom G c) (st : SanityState G S c more (4 * G.fee) q heap)
    (own : Within S.I (h, 32)) (shown : Shown (reads G.p) 1 (h, 32))
    (at_ : readLE heap (c.u 4 + 18446744073709551464#64) 8 = h) :
    Leads G.p G.lib ⟨0x7c2fc5#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable) := by
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have type' : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size' : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.input own
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with v heap ⟨new, own1, _⟩
  xgo_run
  xgo_call rt.convTnoptr _ _ _ _ _ 32 1 with w heap ⟨new, own2, _⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 32), (w 0, 32)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero] <;>
      exact .hash (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- Two transactions have the same id, which is at `h`. -/
theorem blockError_double (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c)
    (st : SanityState G S c more (4 * G.fee) q heap)
    (own : Held G.base (c.u 4 + 18446744073709551032#64) heap (h, 32))
    (shown : Shown (reads G.p) 1 (h, 32))
    (far : Away (h, 32) ((c.u 4, 8) :: sanityRanges (c.u 4)))
    (at_ : readLE heap (c.u 4 + 18446744073709551472#64) 8 = h) :
    Leads G.p G.lib ⟨0x7c310e#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable) := by
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.hold own
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(h, 32)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · intro i lt
    interval_cases i
    simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
