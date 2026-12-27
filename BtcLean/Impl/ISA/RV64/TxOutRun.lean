import BtcLean.Impl.ISA.RV64.WireOutput
import BtcLean.Impl.ISA.RV64.WireWrapCode
import BtcLean.Impl.ISA.RV64.WireWrapRun

/-!
  # WriteTxOut on RV64

  WriteTxOut gets a buffer, defers its return and runs WriteTxOutBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the output to the writer
    and returns a nil error. The caller sees no trace of the buffer, whether it
    came from the pool or from the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {row : Word} {d : Nat}
  {msg : List UInt8} {s : State}

/-- Every run of WriteTxOut from its entry appends the encoding of the output to
the writer and returns nil. -/
theorem txOut_run (line : Line p H S 40 msg s.mem) (asks : Asks S btcdRV64WriteTxOutBase s)
    (needs : Writers p lib H d S.I S.start) (serves : S.Serves p lib H d)
    (deep : d + 344 ≤ S.depth) (ptr : s.regs 14 = row)
    (record : Span (fun x => p.readable x ∧ S.I x) row 32) (lined : row.toNat % 8 = 0)
    (script : Span (fun x => p.readable x ∧ S.I x) (readLE S.start (row + 8) 8)
      (TxRead.count S.start (row + 8)))
    (full : TxRead.count S.start (row + 8) ≤ (readLE S.start (row + 24) 8).toNat ∧
      (readLE S.start (row + 24) 8).toNat < 2 ^ 63)
    (short : S.kind.Fits (msg ++ Codec.encode (TxRead.output S.start row)).length)
    (room : H.charge 8 + 4 * S.kind.fee ≤ H.room s.mem) :
    Served p lib (Sent p H S 32 (H.charge 8 + 4 * S.kind.fee)
      (msg ++ Codec.encode (TxRead.output S.start row)) s) s :=
  Wrap.wrap_run Wrap.output_blocks Defer.send_output Defer.leave_output (by decide) line asks needs
    (needs.writers _ (by simp [writerTexts])) (needs.writers _ (by simp [writerTexts])) (by omega)
    ptr room fun b _ pen asks x14 x15 x16 x17 cash =>
      output_run (S := (S.push 160).take b) pen asks serves
        (by change d + 184 ≤ S.depth - 160; omega) needs.code x14 x15 x16 x17 record lined script
        full short cash

end BtcLean.Impl.ISA.RV64.Wire
