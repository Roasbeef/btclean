import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Decode.DecodeTables
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.VarIntState

/-!
  # The errors of ReadVarIntBuf in btcd on RV64

  The function refuses a number that has a shorter form.

  Checked claims:

  * `varIntError_two`, `varIntError_four`, `varIntError_eight`: each copy of the
    code returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The code at `at_` returns an error from ReadVarIntBuf. -/
def VarIntError (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (at_ : Word) : Prop :=
  ∀ (u : Nat → Word) (heap : Memory), VarIntState G S r m u heap →
    Leads G.p G.lib ⟨at_, u, heap⟩
      (Returned G ⟨btcdRV64ReadVarIntBase, r, m⟩ [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
        (3 * G.fee) fun q _ => q 11 ≠ 0#64)

set_option hygiene false in
/-- Prove one copy of this code. The two sides of the write barrier meet at the address. -/
local macro "refuse_at " at_:num : tactic => `(tactic| (
  intro u heap state
  obtain ⟨now, code, jumps, back, top, thread', table, self', dest', len', cap'⟩ := state
  go_rest 152
  have type : Within S.I (0x51aaa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x51aaa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have words : Within S.I (0x5f76a0#64, 2048) := tables.small.constant.own
  have words' : Shown G.p.readable 8 (0x5f76a0#64, 2048) := tables.small.shown
  have limits : Within S.I (0x5e2f98#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5e2f98#64, 344) := tables.limits.shown
  have limit : Within S.I (0x5e0f38#64, 8) := tables.limit.constant.own
  have limit' : Shown G.p.readable 8 (0x5e0f38#64, 8) := tables.limit.shown
  have format := gl.format
  have format' := gl.format_len
  have shown := gl.format_shown
  have own := gl.format_own
  have barrier := rt.flag
  go_hold words
  go_hold limits
  go_hold limit
  go_run
  go_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(v 10, 8), (0x5f76a0#64, 2048), (0x5e2f98#64, 344), (0x5e0f38#64, 8)] 3
    with q heap ⟨short, text, own⟩
  · go_args
  · go_args
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  go_run
  go_meet $at_ [10 ↦ v 10] with w heap
  go_run
  go_return
  decide))

set_option maxRecDepth 65536 in
/-- The number behind the marker 253 is too small. -/
theorem varIntError_two (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee)) :
    VarIntError G S r m (btcdRV64ReadVarIntBase + 170#64) := by refuse_at 0x2a161c

set_option maxRecDepth 65536 in
/-- The number behind the marker 254 is too small. -/
theorem varIntError_four (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee)) :
    VarIntError G S r m (btcdRV64ReadVarIntBase + 460#64) := by refuse_at 0x2a173e

set_option maxRecDepth 65536 in
/-- The number behind the marker 255 is too small. -/
theorem varIntError_eight (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
      (G.deep + 48 + 64 + 152) (3 * G.fee)) :
    VarIntError G S r m (btcdRV64ReadVarIntBase + 808#64) := by refuse_at 0x2a189a

end BtcLean.Impl.ISA.RV64.Decode
