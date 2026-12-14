import BtcLean.Impl.ISA.X86.ExecutePushLimit
import BtcLean.Impl.ISA.X86.ExecuteFalseBox

/-!
  # The x86-64 caller frame at the first excess depth

  The new error and call link lie below the saved caller slots.
  RejectLive already protects the engine and all three suspended
  callers during conversion. The trace retains every item before
  conversion, then the engine fields needed to report the failure.

  Checked claims:
  * The saved calls and exact engine indices, depths and byte
    cursor survive the local stores and the conversion response.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {old sp fs vm pair script len sigCap main alt bp ra g data index : Word}
  {s t u start : State} {f : Flags} {bytes : List UInt8} {respond : State → Option State}
  {tokens : List Script.Token} {cap : Nat} {capacity : Word}

/-- The cursor is exhausted while the two ordinals still name
token 1,000. The last push brought the main depth to 1,001. -/
def DepthFields (m : Memory) (vm main index : Word) (size : Nat) : Prop :=
  readLE m (vm + 152) 8 = index ∧ readLE m (vm + 160) 8 = 1000 ∧
  signed32 (readLE m (vm + 204) 4) = (size : Int) ∧
  (readLE m (vm + 208) 4).truncate 32 = 1000 ∧
  readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = 1001 ∧
  readLE m (vm + 304) 8 = 1003 ∧ readLE m (vm + 328) 8 = 0 ∧
  readLE m (vm + 376) 8 = 0

/-- Local stores below the suspended links preserve the live
reads of the original caller outside the constructor frame. -/
theorem PushResult.depthKeep
    (h : PushResult p live m old fs vm main bp ra g data index bytes cap tokens t)
    (free : StackClear live old) (frame : Framed t.mem heap (child old) 368) :
    Preserved live old 296 m heap := by
  intro a n held away
  have gap := separate (free a n held away)
  exact (frame a n (fun j hj => le_trans (by decide) (gap j hj))).trans (h.kept a n held away)

/-- The local error stores and one conversion response retain the
three pairs of saved links and frame pointers, the main stack
header and the exact final values of the engine counters. -/
theorem PushResult.depthFrame
    (h : PushResult p live m old fs vm main bp ra g data index bytes cap tokens t)
    (depth : tokens.length = 1001) (clear : Clear old vm 440)
    (frame : Framed t.mem heap (child old) 368)
    (regions : RejectLive live protect old vm) (keep : Keeps protect heap out) :
    SavedCalls out (child old) vm bp ra ∧ DepthFields out vm main index bytes.length := by
  have upper : DisjointRead (child old) 368 (child old + 368) 72 := by
    conv => arg 1; rw [← BitVec.add_zero (child old)]
    exact DisjointRead.atOffsets _ (dst := 0) (by decide)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE out (vm + off) n = readLE t.mem (vm + off) n := by
    have gap := (separate clear).field off.toNat n fits
    simp only [BitVec.ofNat_toNat] at gap
    exact (keep.read (by simpa using regions.engine.field off.toNat n fits)).trans
      (frame _ _ (fun j hj => le_trans (by decide) (gap j hj)))
  constructor
  · exact h.saved.keep fun off fits => (keep.read (regions.stack.field off 8 fits)).trans
      (frame _ _ (upper.field off 8 fits))
  simp (disch := decide) only [DepthFields, same]
  refine ⟨h.context.1, ?_, ?_, ?_, ?_, ?_, ?_, h.context.2.2.2.1, h.charged⟩
  · rw [h.position, depth]
    rfl
  · simpa [BitVec.add_assoc] using h.input.view.cursor
  · rw [h.current, depth]
    rfl
  · simpa using h.header.1
  · have size : readLE t.mem (vm + 296) 8 = word tokens.length := by
      simpa [BitVec.add_assoc] using h.header.2.1
    rw [size, depth]
    rfl
  · simpa [BitVec.add_assoc] using h.header.2.2

end BtcLean.Impl.ISA.X86.Execute
