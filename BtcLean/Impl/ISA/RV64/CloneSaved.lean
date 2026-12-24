import BtcLean.Impl.ISA.RV64.CloneSite
import BtcLean.Impl.ISA.RV64.ExecuteCloneClear
import BtcLean.Impl.ISA.RV64.ExecuteCloneInputs
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutput
import BtcLean.Impl.ISA.RV64.ExecuteCloneReserve
import BtcLean.Impl.ISA.RV64.ExecuteCloneStart

/-!
  # The saved words of RV64 shallowCopyTx

  The prologue saves the return link and the pointer to the transaction. The
  epilogue loads both again.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k : Nat} {a b x : Word} {s t : State} {ins outs : Word}

/-- The saved words of the frame. -/
structure Saved (c : Call) (heap : Memory) : Prop where
  /-- The return link. -/
  link : readLE heap c.sp 8 = c.back
  /-- The transaction. -/
  tx : readLE heap (c.sp + 240) 8 = c.tx

end BtcLean.Impl.ISA.RV64.Clone
