import BtcLean.Impl.ISA.RV64.LegacyLoops
import BtcLean.Impl.ISA.Spend.SigningRows

/-!
  # The records and the frame of RV64 calcSignatureHash

  Checked claims:
  * A write to the frame keeps the edited records.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing (Rows)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {c : Copy} {m heap out : Memory} {i : Nat} {ptr len : Word}
  {blanked cleared : Bool}

/-- A write to the frame keeps the records. -/
theorem _root_.BtcLean.Impl.ISA.Spend.Signing.Rows.frame
    (rows : Rows c m i ptr len blanked cleared heap) (at_ : Place p c)
    (writes : Changes [(c.sp, 296)] heap out) : Rows c m i ptr len blanked cleared out :=
  rows.still fun r mem _ hb => writes.byte (.single (at_.frame r mem).flip) hb

end BtcLean.Impl.ISA.RV64.Legacy
