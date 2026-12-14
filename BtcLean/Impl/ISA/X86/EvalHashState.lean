import BtcLean.Impl.ISA.X86.EvalHashInit

/-!
  # The initialized x86-64 SHA-256 object

  Two vector stores set the chaining words and a scalar store
  sets the byte count. The intervening 64-byte partial block
  remains available for the first write.

  Checked claims:
  * The constructor installs all eight words and byte count zero.
  * The guard spill and SHA object account for all its stores.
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

variable {a ctx slot guard : Word} {n : Nat}

/-- The four XMM halves contain all eight SHA-256 initial
words. No input bytes have been consumed. -/
def InitialAt (m : Memory) (ctx : Word) : Prop :=
  readLE m (ctx + 0#64) 8 = ivPair 0 ∧ readLE m (ctx + 8#64) 8 = ivPair 1 ∧
    readLE m (ctx + 16#64) 8 = ivPair 2 ∧ readLE m (ctx + 24#64) 8 = ivPair 3 ∧
    readLE m (ctx + 96#64) 8 = 0

/-- Initializing the context installs the independent initial
hash and the empty input count. -/
theorem initialAt (m : Memory) (ctx slot guard : Word) :
    InitialAt (initialized m ctx slot guard) ctx := by
  have gap : DisjointRead ctx 8 (ctx + 96#64) 8 := by
    simpa using DisjointRead.atOffsets ctx (dst := 0) (src := 96) (width := 8)
      (count := 8) (by decide)
  unfold initialized lower start InitialAt
  simp (disch := decide) only [DisjointRead.read_field, gap.read_store]
  rw [BitVec.add_zero]
  exact ⟨Scan.read_eight .., Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..,
    Scan.read_eight ..⟩

/-- Reads outside the SHA workspace and the guard save retain
their values through the constructor. -/
theorem initializedRead (aGap : DisjointRead ctx 104 a n) (bGap : DisjointRead slot 8 a n) :
    readLE (initialized m ctx slot guard) a n = readLE m a n :=
  (initFrame _ _ aGap).trans (bGap.read_store _ _)

end BtcLean.Impl.ISA.X86.Eval.Hash
