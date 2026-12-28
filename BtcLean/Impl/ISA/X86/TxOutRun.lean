import BtcLean.Impl.ISA.X86.WireOutput
import BtcLean.Impl.ISA.X86.WireWrapCode
import BtcLean.Impl.ISA.X86.WireWrapRun
import BtcLean.Impl.ISA.X86.WireWriters

/-!
  # WriteTxOut on x86-64

  WriteTxOut gets a buffer, defers its return and runs WriteTxOutBuf.

  Checked claims:
  * Every run from the entry appends the encoding of the output to the writer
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

variable {p : Permissions} {lib : Library} {H : GoHeap} {tab sink row : Word}
  {kind : Sink} {depth d : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of WriteTxOut from its entry appends the encoding of the output to
the writer and returns nil. -/
theorem txOut_run
    (enter : GoEnter p H depth 40 btcdAMD64WriteTxOutBase btcdAMD64WriteTxOut I start s)
    (loans : Loans p lib H d I start) (images : ∀ t ∈ writerTexts, Linked p I start t)
    (serves : (Port.bare tab sink kind).Serves p lib H d I start) (deep : 376 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 40⟩ I (.bare tab sink kind) msg s.mem)
    (args : Wrap.Args row tab sink s) (record : Span (fun x => p.readable x ∧ I x) row 32)
    (script : Span (fun x => p.readable x ∧ I x) (readLE start (row + 8) 8)
      (TxRead.count start (row + 8)))
    (full : TxRead.count start (row + 8) ≤ (readLE start (row + 24) 8).toNat ∧
      (readLE start (row + 24) 8).toNat < 2 ^ 63)
    (short : kind.Fits (msg ++ Codec.encode (TxRead.output start row)).length)
    (small : TxRead.count start (row + 8) < 2 ^ 63)
    (room : H.charge 8 + 4 * kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H (.bare tab sink kind) 32 (H.charge 8 + 4 * kind.fee)
      (msg ++ Codec.encode (TxRead.output start row)) s) s :=
  Wrap.wrap_run Wrap.output_blocks Defer.send_output Defer.leave_output (by decide) enter loans
    (images _ (by simp [writerTexts])) (images _ (by simp [writerTexts]))
    (loans.codes.2 (btcdAMD64WriteTxOutBufBase, btcdAMD64WriteTxOutBuf) (by simp [bodies, texts]))
    deep desk args room fun _ _ enter desk args cash => output_run enter loans.codes serves le_rfl
      desk (.head _) args record script full short small cash

end BtcLean.Impl.ISA.X86.Wire
