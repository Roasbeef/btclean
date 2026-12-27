import BtcLean.Impl.ISA.RV64.WireOutpoint
import BtcLean.Impl.ISA.RV64.WireWrapCode
import BtcLean.Impl.ISA.RV64.WireWrapRun

/-!
  # WriteOutPoint on RV64

  WriteOutPoint gets a buffer, defers its return and runs writeOutPointBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the outpoint to the writer
    and returns a nil error. The caller sees no trace of the buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {row : Word} {d : Nat}
  {msg : List UInt8} {s : State}

/-- Every run of WriteOutPoint from its entry appends the encoding of the
outpoint to the writer and returns nil. -/
theorem outPoint_run (line : Line p H S 40 msg s.mem) (asks : Asks S btcdRV64WriteOutPointBase s)
    (needs : Writers p lib H d S.I S.start) (serves : S.Serves p lib H d)
    (code : Linked p S.I S.start (btcdRV64WriteOutPointBase, btcdRV64WriteOutPoint))
    (last : Linked p S.I S.start (btcdRV64WriteOutPointDeferBase, btcdRV64WriteOutPointDefer))
    (deep : d + 208 ≤ S.depth) (ptr : s.regs 14 = row)
    (record : Span (fun x => p.readable x ∧ S.I x) row 36) (lined : row.toNat % 8 = 0)
    (short : S.kind.Fits (msg.length + 36))
    (room : H.charge 8 + 2 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Sent p H S 32 (H.charge 8 + 2 * S.kind.fee)
      (msg ++ Codec.encode (TxRead.input S.start row).prevout) s) s :=
  Wrap.wrap_run Wrap.outpoint_blocks Defer.send_outpoint Defer.leave_outpoint (by decide) line asks
    needs code last deep ptr room fun b _ pen asks x14 x15 _ x17 cash =>
      outpoint_run (S := (S.push 160).take b) pen asks serves
        (by change d + 40 ≤ S.depth - 160; omega) needs.code x14 x15 x17 record lined short cash

end BtcLean.Impl.ISA.RV64.Wire
