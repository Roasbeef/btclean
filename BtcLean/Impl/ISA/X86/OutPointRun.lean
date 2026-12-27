import BtcLean.Impl.ISA.X86.WireOutpoint
import BtcLean.Impl.ISA.X86.WireWrapCode
import BtcLean.Impl.ISA.X86.WireWrapRun

/-!
  # WriteOutPoint on x86-64

  WriteOutPoint gets a buffer, defers its return and runs writeOutPointBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the outpoint to the writer
    and returns a nil error. The caller sees no trace of the buffer.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port Sink)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab sink row : Word}
  {kind : Sink} {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of WriteOutPoint from its entry appends the encoding of the
outpoint to the writer and returns nil. -/
theorem outPoint_run
    (enter : GoEnter p H depth 40 btcdAMD64WriteOutPointBase btcdAMD64WriteOutPoint I start s)
    (loans : Loans p lib H d I start)
    (code : Linked p I start (btcdAMD64WriteOutPointBase, btcdAMD64WriteOutPoint))
    (last : Linked p I start (btcdAMD64WriteOutPointDeferBase, btcdAMD64WriteOutPointDefer))
    (serves : (Port.bare tab sink kind).Serves p lib H d I start) (deep : 376 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 40⟩ I (.bare tab sink kind) msg s.mem)
    (args : Wrap.Args row tab sink s) (record : Span (fun x => p.readable x ∧ I x) row 36)
    (short : kind.Fits (msg ++ Codec.encode (TxRead.input start row).prevout).length)
    (room : H.charge 8 + 2 * kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab sink kind) 32 (H.charge 8 + 2 * kind.fee)
      (msg ++ Codec.encode (TxRead.input start row).prevout) s) s :=
  Wrap.wrap_run Wrap.outpoint_blocks Defer.send_outpoint Defer.leave_outpoint (by decide) enter
    loans code last
    (loans.codes.2 (btcdAMD64WriteOutPointBufBase, btcdAMD64WriteOutPointBuf)
      (by simp [bodies, texts]))
    deep desk args room fun _ _ enter desk args cash => outpoint_run enter loans.codes serves
      (by omega) desk (.head _) args record short cash

end BtcLean.Impl.ISA.X86.Wire
