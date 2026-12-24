import BtcLean.Impl.ISA.RV64.HashService

/-!
  # The addresses of one RV64 double hash call

  The caller provides the stack pointer, the closure, the edited transaction
  and the return link.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Serialize

/-- The addresses of one call. -/
structure Call where
  /-- The caller's stack pointer. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The closure. -/
  closure : Word
  /-- The edited transaction. -/
  work : Word

end BtcLean.Impl.ISA.RV64.Digest
