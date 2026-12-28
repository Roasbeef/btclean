import BtcLean.Impl.ISA.X86.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.X86.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.X86.Chain.WitnessState

/-!
  # The errors of btcd's ValidateWitnessCommitment on x86-64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Held)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code at `at_` returns a RuleError from ValidateWitnessCommitment. -/
def WitnessError (G : Program) (S : Given) (c : SanityCall) (at_ : Word) : Prop :=
  ∀ {more : List (Word × Nat)} {q : Nat → Word} {heap : Memory} {f g : Flags} {fs : Word},
    WitnessState G S c more (4 * G.fee) q heap → Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CheckWitnessBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable)

variable {G : Program} {S : Given} {c : SanityCall}

set_option maxRecDepth 65536 in
/-- A transaction has witness data, but there is no commitment. -/
theorem witnessError_data (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c) :
    WitnessError G S c 0x7ba344#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  witness_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [] 0 with v heap ⟨short, text, own⟩
  · exact List.forall_mem_singleton.mpr
      ⟨_, .head _, fun x hit => absurd hit (Nat.not_lt_zero _)⟩
  · refine ⟨fun s mem => ?_, trivial⟩
    obtain rfl := List.mem_singleton.mp mem
    exact fun x _ hit => Nat.not_lt_zero _ hit
  · exact (owned_empty (write := writes G.p) 8).toShown
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The witness of the coinbase has several items or none. -/
theorem witnessError_count (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c) :
    WitnessError G S c 0x7ba1d0#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  witness_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The witness item of the coinbase does not have 32 bytes. -/
theorem witnessError_size (rt : Runtime G) (gl : Globals G S) (room : WitnessRoom G c) :
    WitnessError G S c 0x7ba125#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have numbers : Within S.I (0xb04068#64, 2048) := gl.numbers
  have numbers' : Shown (reads G.p) 8 (0xb04068#64, 2048) := gl.numbersShown
  witness_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.input numbers
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8), (0xb04068#64, 2048)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The commitment at `d` differs from the new hash at `h`. -/
theorem witnessError_mismatch (rt : Runtime G) (sort : SortLibrary G) (gl : Globals G S)
    (room : WitnessRoom G c) {more : List (Word × Nat)} {q : Nat → Word} {heap : Memory}
    {f g : Flags} {fs h d : Word} (st : WitnessState G S c more (4 * G.fee) q heap)
    (own : Within S.I (d, 32)) (shown : Shown (reads G.p) 1 (d, 32)) (some : d ≠ 0#64)
    (held : Held G.base (c.u 4 + 18446744073709551304#64) heap (h, 32))
    (shown' : Shown (reads G.p) 1 (h, 32)) (some' : h ≠ 0#64)
    (far : Away (h, 32) (witnessRanges (c.u 4))) (at0 : q 0 = h) (at3 : q 3 = 32#64)
    (data : readLE heap (c.u 4 + 18446744073709551512#64) 8 = d)
    (len : readLE heap (c.u 4 + 18446744073709551472#64) 8 = 32#64) :
    Leads G.p G.lib ⟨0x7ba052#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CheckWitnessBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable) := by
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  witness_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A, witnessRanges] at *
  replace now := now.hold held
  replace now := now.input own
  xgo_run
  xgo_call sort.convSlice _ _ _ _ _ with v heap ⟨new, own1, ptr1, len1, _⟩
  xgo_run
  xgo_call sort.convSlice _ _ _ _ _ with w heap ⟨new, own2, ptr2, len2, _⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 24), (h, 32), (w 0, 24), (d, 32)] 2
    with v heap ⟨short, text, own⟩
  · xgo_prints
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · exact .bytes h 32 (by region) (by simp only [readMemory])
        (by simp only [readMemory]) (by decide) (by region) (by region)
    · exact .bytes d 32 (by region) (by simp only [readMemory])
        (by simp only [readMemory]) (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
