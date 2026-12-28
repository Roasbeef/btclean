import BtcLean.Impl.ISA.X86.Chain.BtcdTxErrors
import BtcLean.Impl.ISA.X86.Chain.SanityState

/-!
  # The errors of checkBlockSanity in btcd on x86-64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code at `at_` returns a RuleError from checkBlockSanity. -/
def BlockError (G : Program) (S : Given) (c : SanityCall) (at_ : Word) : Prop :=
  ∀ {more : List (Word × Nat)} {q : Nat → Word} {heap : Memory} {f g : Flags} {fs : Word},
    SanityState G S c more (4 * G.fee) q heap → Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64BlockSanityBase, c.u, f, c.start, fs⟩ c.writes c.cost fun q _ =>
        q 0 = ruleErrorTable)

variable {G : Program} {S : Given} {c : SanityCall}

set_option maxRecDepth 65536 in
/-- The block has no transactions. -/
theorem blockError_none (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca28c#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The first transaction is not a coinbase. -/
theorem blockError_first (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca0e8#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The block is too big. -/
theorem blockError_size (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca138#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.input limits
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The block has too many transactions. -/
theorem blockError_count (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca1e1#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.input limits
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- A later transaction is a coinbase. -/
theorem blockError_later (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca36d#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  sanity_open room st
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
/-- There are too many signature operations. -/
theorem blockError_sigOps (rt : Runtime G) (gl : Globals G S) (room : SanityRoom G c) :
    BlockError G S c 0x7ca72d#64 := by
  intro more q heap f g fs st
  have type : Within S.I (0xa4fc60#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  sanity_open room st
  clear boxes room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  replace now := now.input limits
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
