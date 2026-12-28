import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeTables
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadGlobals
import BtcLean.Impl.ISA.X86.BtcdDecode.VarIntState
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The errors of ReadVarIntBuf in btcd on x86-64

  A number that has more bytes than it needs is an error.

  Checked claims:

  * `varIntError_two`, `varIntError_four` and `varIntError_eight`: the three
    copies of the code that builds this error.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- Settle a condition on the arguments of `Sprintf`. All of them are numbers of
one or eight bytes. -/
local macro "prints" : tactic => `(tactic| first
  | (simp only [Nat.reduceMul]; region; done)
  | (intro i lt
     interval_cases i <;>
       simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
         BitVec.add_zero] <;>
       first
       | exact .number _ 8 (by decide) (by region) (by region)
       | exact .number _ 1 (by decide) (by region) (by region)))

/-- The code at `at_` returns an error from ReadVarIntBuf. -/
def VarIntError (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (f : Flags) (fs : Word)
    (at_ : Word) : Prop :=
  ∀ (u : Nat → Word) (g : Flags) (heap : Memory), VarIntState G S r m u heap →
    Leads G.p G.lib ⟨at_, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadVarIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] (3 * G.fee) fun q _ => q 3 ≠ 0#64)

set_option hygiene false in
/-- Prove one copy of this code. The two sides of the write barrier meet at the address. -/
local macro "refuse_at " at_:num : tactic => `(tactic| (
  intro u g heap state
  obtain ⟨now, code, mid, table, self', dest', len', cap'⟩ := state
  have type : Within S.I (0xa31180#64, 48) := tables.messageError.own
  have size : readLE S.start 0xa31180#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have words : Within S.I (0xb14de0#64, 2048) := tables.small.constant.own
  have words' : Shown (reads G.p) 8 (0xb14de0#64, 2048) := tables.small.shown
  have limits : Within S.I (0xaf8268#64, 192) := tables.limits.constant.own
  have limits' : Shown (reads G.p) 8 (0xaf8268#64, 192) := tables.limits.shown
  have limit : Within S.I (0xaf6538#64, 8) := tables.limit.constant.own
  have limit' : Shown (reads G.p) 8 (0xaf6538#64, 8) := tables.limit.shown
  have format : readLE S.start 0xf98c80#64 8 = 0xae7da0#64 := gl.format
  have format' : readLE S.start 0xf98c88#64 8 = 77#64 := gl.format_len
  have shown : Shown (reads G.p) 8 (0xf98c80#64, 16) := gl.format_shown
  have own : Within S.I (0xf98c80#64, 16) := gl.format_own
  have flag := rt.flag
  xgo_resume 152
  go_hold words
  go_hold limits
  go_hold limit
  xgo_run
  xgo_call rt.convT64 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _
    [(v 0, 8), (0xb14de0#64, 2048), (0xaf8268#64, 192), (0xaf6538#64, 8)] 3
    with q heap ⟨short, text, own⟩
  · prints
  · prints
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  xgo_run
  xgo_meet $at_ [0 ↦ v 0, 2 ↦ q 0] with w heap
  xgo_run
  xgo_return
  decide))

set_option maxRecDepth 65536 in
/-- The number behind the marker 253 is too small. -/
theorem varIntError_two (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee)) :
    VarIntError G S r m f fs (btcdAMD64ReadVarIntBase + 268#64) := by refuse_at 0x758013

set_option maxRecDepth 65536 in
/-- The number behind the marker 254 is too small. -/
theorem varIntError_four (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee)) :
    VarIntError G S r m f fs (btcdAMD64ReadVarIntBase + 620#64) := by refuse_at 0x758173

set_option maxRecDepth 65536 in
/-- The number behind the marker 255 is too small. -/
theorem varIntError_eight (rt : Runtime G) (gl : ReadGlobals G S) (tables : DecodeTables G S)
    (ready : Ready G S r m [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)] []
      (G.deep + 56 + 72 + 160) (3 * G.fee)) :
    VarIntError G S r m f fs (btcdAMD64ReadVarIntBase + 978#64) := by refuse_at 0x7582dd

end BtcLean.Impl.ISA.X86.BtcdDecode
