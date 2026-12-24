import BtcLean.Impl.ISA.RV64.LegacyInput

/-!
  # The permissions of one RV64 calcSignatureHash call

  These facts do not depend on the memory. The depth of the stack area covers
  all four callees.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned)

/-- The permissions of one call, which do not depend on the memory. -/
structure Frame (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (size : Nat) :
    Prop where
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The stated depth covers the frames of the separator filter and of the
  transaction copy, and it stays inside the goroutine's stack. -/
  deep : 296 ≤ S.depth ∧ H.floor + S.depth ≤ c.sp.toNat
  /-- The stack area can be written. -/
  write : Span p.writable (c.sp - word S.depth) (S.depth + 296)
  /-- It can be read. -/
  read : Span p.readable (c.sp - word S.depth) (S.depth + 296)
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → c.Off S x
  /-- The stack bound is aligned. -/
  guard : (c.thread + 16).toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the tokenizer. -/
  small : size < 2 ^ 31
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

end BtcLean.Impl.ISA.RV64.Legacy
