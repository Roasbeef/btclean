import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockErrors

/-!
  # The errors of checkBlockSanity in btcd on RV64 that print hashes

  Checked claims:
  * `blockError_root`: the error for a wrong merkle root is a RuleError.
  * `blockError_double`: so is the error for two equal transaction ids.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {q : Nat → Word} {heap : Memory} {h : Word}

set_option maxRecDepth 65536 in
/-- The header has another merkle root, which is at `h`. -/
theorem blockError_root (rt : Runtime G) (gl : Globals G S) (types : BtcdTypes S)
    (room : SanityRoom G c) (st : SanityState G S c more (4 * G.fee) q heap)
    (own : Within S.I (h, 32)) (shown : Shown G.p.readable 1 (h, 32))
    (at_ : readLE heap (c.sp + 432#64) 8 = h) :
    Leads G.p G.lib ⟨0x2f4e00#64, q, heap⟩
      (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost fun q _ =>
        q 10 = ruleErrorTable) := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have type' : Within S.I (0x4e33c0#64, 48) := types.hash.own
  have size' : readLE S.start 0x4e33c0#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  clear boxes
  go_hold own
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with u heap ⟨new, own1, _⟩
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with v heap ⟨new, own2, _⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 32), (v 10, 32)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
        BitVec.add_zero] <;>
      exact .hash (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- Two transactions have the same id, which is at `h`. -/
theorem blockError_double (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c)
    (st : SanityState G S c more (4 * G.fee) q heap)
    (own : Held G c.sp heap (h, 32)) (shown : Shown G.p.readable 1 (h, 32))
    (far : Away (h, 32) [(c.sp, 576), (c.sp + 584#64, 40)])
    (at_ : readLE heap (c.sp + 440#64) 8 = h) :
    Leads G.p G.lib ⟨0x2f4ed8#64, q, heap⟩
      (Returned G ⟨btcdRV64BlockSanityBase, c.r, c.A.mem⟩ c.A.writes c.A.cost fun q _ =>
        q 10 = ruleErrorTable) := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -, -, -, -, -⟩, top, thread, back, self, msg⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x51b560#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  replace now := now.hold own
  go_run
  go_call rt.sprintf _ _ _ [(h, 32)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · intro i lt
    interval_cases i
    simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
      BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
