import BtcLean.Impl.ISA.X86.EvalHashInitial
import BtcLean.Impl.ISA.X86.EvalHashContext

/-!
  # The x86-64 SHA-256 constructor stores

  The only write outside the SHA object saves the guard in the
  constructor's frame. This leaves the second half of the IV
  available for the second MOVDQA load.

  Checked claims:
  * Constructor writes preserve reads outside the guard and context.
  * The first stores preserve the read-only initial vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

open Scan (Framed)

variable {ctx slot guard : Word}

/-- Memory after saving the constructor's guard and resetting
its byte count. -/
def start (m : Memory) (ctx slot guard : Word) :=
  storeLE 8 (storeLE 8 m slot (readLE m guard 8)) (ctx + 96) 0

/-- The first MOVUPS installs the first four initial state words. -/
def lower (m : Memory) (ctx slot guard : Word) :=
  storeLE 8 (storeLE 8 (start m ctx slot guard) ctx (ivPair 0)) (ctx + 8) (ivPair 1)

/-- Both MOVUPS stores initialize the eight words. -/
def initialized (m : Memory) (ctx slot guard : Word) :=
  storeLE 8 (storeLE 8 (lower m ctx slot guard) (ctx + 16) (ivPair 2)) (ctx + 24) (ivPair 3)

private theorem lowerFrame :
    Framed (storeLE 8 m slot (readLE m guard 8)) (lower m ctx slot guard) ctx 104 := by
  unfold lower
  apply Framed.write (by decide)
  have atZero := Framed.write (m := storeLE 8 m slot (readLE m guard 8))
    (heap := start m ctx slot guard) (sp := ctx) (size := 104) (off := 0) (width := 8)
    (v := ivPair 0) (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  simpa using atZero

/-- The first four state words and byte count are installed
without modifying the source bytes used by the next load. -/
theorem lowerIV (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m)
    (a : DisjointRead ctx 104 coreAMD64Sha256IVBase 32)
    (b : DisjointRead slot 8 coreAMD64Sha256IVBase 32) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV (lower m ctx slot guard) :=
  lowerFrame.mapped a (iv.afterStore _ _ b)

/-- Only the 104-byte object can differ from the memory just
after saving the stack guard. -/
theorem initFrame :
    Framed (storeLE 8 m slot (readLE m guard 8)) (initialized m ctx slot guard) ctx 104 :=
  Framed.write (by decide) (Framed.write (by decide) lowerFrame)

end BtcLean.Impl.ISA.X86.Eval.Hash
