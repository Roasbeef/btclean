import BtcLean.Impl.ISA.X86.EngineWitnessParseReply

/-!
  # The caller frame across a modeled ECDSA parser return

  Checked claims:
  * The checked argument and link slots lie above the private scratch.
  * The modeled return writes the actual incoming data pointer at
    RSP + 8 and preserves the link and every other caller word.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {scratch : Memory}

/-- The scratch interval ends at the pushed return link. -/
def parseScratch : Nat := shaScratch (valueFrame + 48)

/-- The caller's link, the argument spill, and the private stack are
accessible through the installed memory permissions. -/
theorem parseAccess (top : t.regs 4 = valueFrame + 48) :
    UserSpan permissions.readable (t.regs 4) 8 ∧
    UserSpan permissions.writable (t.regs 4 + 8) 8 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (t.regs 4)) := by
  rw [top]
  exact ⟨readable (by decide), writable (by decide) (by decide),
    writable (by decide) (by decide)⟩

/-- The modeled reply preserves every read outside the private stack
and the single pointer spill. This includes the return address itself. -/
theorem parseKeep (top : t.regs 4 = valueFrame + 48) {a : Word} {n : Nat}
    (below : DisjointRead 0x7000 parseScratch a n)
    (above : DisjointRead (valueFrame + 56) 8 a n) :
    readLE (parseEffect scratch t) a n = readLE t.mem a n := by
  rw [parseEffect, top, clobber_frame _ _ _ _ _ below]
  exact above.read_store _ _

/-- The actual pointer is readable in the parser's first argument slot. -/
theorem parsePointer (top : t.regs 4 = valueFrame + 48) :
    readLE (parseEffect scratch t) (t.regs 4 + 8) 8 = t.regs 0 := by
  rw [parseEffect, top, clobber_frame _ _ _ _ _
    (separate (by decide) (by decide) (by decide)), Scan.read_eight]

/-- A single bound covers all writes, including arbitrary scratch. -/
theorem parseFrame (top : t.regs 4 = valueFrame + 48) :
    Framed t.mem (parseEffect scratch t) 0x7000 (parseScratch + 16) := by
  intro a n gap
  exact parseKeep top (fun i hi => (Nat.le_add_right _ 16).trans (gap i hi))
    (gap.storeField (parseScratch + 8) 8 (by omega))

/-- All caller-live regions outside this frame retain their values. -/
theorem parseKept (top : t.regs 4 = valueFrame + 48) :
    Core.Heap.Preserved live old 296 t.mem (parseEffect scratch t) :=
  fun _ _ span gap => parseFrame top _ _ (outside (by decide) (by decide) span gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
