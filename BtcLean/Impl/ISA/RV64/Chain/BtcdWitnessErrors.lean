import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.RV64.Chain.WitnessState

/-!
  # The errors of ValidateWitnessCommitment in btcd on RV64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state at `at_` leads to a RuleError from ValidateWitnessCommitment. -/
abbrev WitnessError (G : Program) (c : SanityCall) (at_ : Word) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Leads G.p G.lib ⟨at_, q, heap⟩
    (Returned G ⟨btcdRV64CheckWitnessBase, c.r, c.A.mem⟩ c.A.writes c.A.cost fun q _ =>
      q 10 = ruleErrorTable)

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)} {q : Nat → Word}
  {heap : Memory} {h d : Word}

set_option maxRecDepth 65536 in
/-- A transaction has witness data, but there is no commitment. -/
theorem witnessError_data (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c)
    (st : WitnessState G S c more (4 * G.fee) q heap) : WitnessError G c 0x2ed436#64 q heap := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -⟩, top, thread, back, self⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  unfold WitnessError
  go_run
  go_call rt.sprintf _ _ _ [] 0 with v heap ⟨short, text, own⟩
  · exact List.forall_mem_singleton.mpr
      ⟨_, .head _, fun x hit => absurd hit (Nat.not_lt_zero _)⟩
  · refine ⟨fun s mem => ?_, trivial⟩
    obtain rfl := List.mem_singleton.mp mem
    exact fun x _ hit => Nat.not_lt_zero _ hit
  · exact (owned_empty (write := G.p.writable) 8).toShown
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The witness of the coinbase has several items or none. -/
theorem witnessError_count (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c)
    (st : WitnessState G S c more (4 * G.fee) q heap) : WitnessError G c 0x2ed32c#64 q heap := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -⟩, top, thread, back, self⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  unfold WitnessError
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The witness item of the coinbase does not have 32 bytes. -/
theorem witnessError_size (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c)
    (st : WitnessState G S c more (4 * G.fee) q heap) : WitnessError G c 0x2ed2ba#64 q heap := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -⟩, top, thread, back, self⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e0838#64, 1008) := gl.scripts.own
  have limits' : Shown G.p.readable 8 (0x5e0838#64, 1008) := gl.scriptsShown
  clear boxes
  unfold WitnessError
  go_hold limits
  go_run
  go_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 8), (0x5e08d0#64, 8)] 2 with v heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The commitment at `d` differs from the new hash at `h`. -/
theorem witnessError_mismatch (rt : Runtime G) (sort : SortLibrary G) (gl : Globals G S)
    (room : WitnessRoom G c) (st : WitnessState G S c more (4 * G.fee) q heap)
    (own : Within S.I (d, 32)) (shown : Shown G.p.readable 1 (d, 32)) (some : d ≠ 0#64)
    (held : Held G c.sp heap (h, 32)) (shown' : Shown G.p.readable 1 (h, 32)) (some' : h ≠ 0#64)
    (far : Away (h, 32) [(c.sp, 304), (c.sp + 312#64, 8)]) (at10 : q 10 = h) (at11 : q 11 = 32#64)
    (data : readLE heap (c.sp + 208#64) 8 = d) (len : readLE heap (c.sp + 168#64) 8 = 32#64) :
    WitnessError G c 0x2ed234#64 q heap := by
  obtain ⟨now, boxes, ⟨jumps, code, -, -⟩, top, thread, back, self⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  have type : Within S.I (0x52c600#64, 48) := gl.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  clear boxes
  unfold WitnessError
  replace now := now.hold held
  go_hold own
  go_run
  go_call sort.convSlice _ _ _ with v heap ⟨new, own1, ptr1, len1, _⟩
  go_run
  go_call sort.convSlice _ _ _ with w heap ⟨new, own2, ptr2, len2, _⟩
  go_run
  go_call rt.sprintf _ _ _ [(v 10, 24), (h, 32), (w 10, 24), (d, 32)] 2
    with v heap ⟨short, text, own⟩
  · go_prints
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · exact .bytes h 32 (by region) (by simp only [readMemory])
        (by simp only [readMemory]) (by decide) (by region) (by region)
    · exact .bytes d 32 (by region) (by simp only [readMemory])
        (by simp only [readMemory]) (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
