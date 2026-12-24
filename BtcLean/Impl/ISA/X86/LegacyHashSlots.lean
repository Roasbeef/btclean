import BtcLean.Impl.ISA.Core.LegacyObject
import BtcLean.Impl.ISA.X86.EvalLegacyModeSetup
import BtcLean.Impl.ISA.X86.LegacyHashServe

/-!
  # The fixed locals of x86-64 SignatureHash

  The prologue stores the arguments and values derived from the hash type
  in the frame. The loops read them and never change them.

  Checked claims:
  * The fixed locals survive every write that the loops make.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open WitnessHash
open LegacyHash (modeWord payMask baseType)

set_option maxRecDepth 65536

variable {sp dst : Word} {m heap : Memory} {i n : Nat} {method : UInt8}
  {os : List (Word × Nat)}

/-- The ranges that the input and output loops may change. -/
def hot : List (Word × Nat) :=
  [below, (8#64, 16), (56#64, 8), (128#64, 48), (512#64, 40), (mainAt, 104)]

/-- The values of the fixed locals during both loops. -/
structure Locals (m : Memory) (sp dst : Word) (i n : Nat) (method : UInt8) : Prop where
  /-- The index of the signed input. -/
  index : readLE m (sp + 24#64) 4 = word i
  /-- The number of inputs that are written. -/
  count : readLE m (sp + 28#64) 4 = word n
  /-- The address of the local for the output number. -/
  ptr : readLE m (sp + 32#64) 8 = sp + 152#64
  /-- The base type less two. -/
  mode : readLE m (sp + 40#64) 4 = modeWord method
  /-- The whole hash type. -/
  full : readLE m (sp + 44#64) 4 = method.toBitVec.zeroExtend 64
  /-- The result pointer. -/
  dest : readLE m (sp + 48#64) 8 = dst
  /-- The ANYONECANPAY bit. -/
  pay : readLE m (sp + 64#64) 4 = payMask method
  /-- The base type. -/
  kind : readLE m (sp + 68#64) 4 = baseType method
  /-- The distance of the signed input record. -/
  row : readLE m (sp + 72#64) 8 = word (104 * i)

/-- The fixed locals survive every write of the loops. -/
theorem Locals.after (h : Locals m sp dst i n method) (keep : Changes (spots sp hot) m heap) :
    Locals heap sp dst i n method :=
  ⟨(keep.read (clearSpot sp _ _ (by decide))).trans h.index,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.count,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.ptr,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.mode,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.full,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.dest,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.pay,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.kind,
    (keep.read (clearSpot sp _ _ (by decide))).trans h.row⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
