import BtcLean.Impl.ISA.RV64.ExecuteDepthError
import BtcLean.Impl.ISA.RV64.ExecuteDropRuntime

/-!
  # The RV64 btcd depth-error frame

  Step stores the three-word error below all suspended caller
  slots. The conversion must keep the three return links, the
  engine and the original live inputs outside the caller frame.

  Checked claims:
  * The linked stores preserve the links, depth and cursor fields.
  * A conversion respecting the live set keeps the same fields.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}

open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

/-- The conversion must preserve the three live return links and
the engine, along with original live inputs outside the frame. -/
structure DepthLive (live protect : Word → Prop) (old vm : Word) : Prop where
  /-- Every original caller read outside the scratch space is protected. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n
  /-- Step returns directly to the execution loop. -/
  step : Span protect (base old) 8
  /-- The execution loop returns to the wrapper. -/
  loop : Span protect (base old + 256) 8
  /-- The wrapper returns to its own caller. -/
  wrapper : Span protect (base old + 280) 8
  /-- The engine records the final counters and depth. -/
  engine : Span protect vm 440

/-- The three pending linked returns still have their original PCs. -/
def DepthLinks (m : Memory) (old ra : Word) : Prop :=
  readLE m (base old) 8 = btcdRV64ExecuteLoopBase + 40 ∧
  readLE m (base old + 256) 8 = btcdRV64ExecuteBase + 60 ∧
  readLE m (base old + 280) 8 = ra

/-- The tokenizer consumed the entire script. Both indices still
name the last push, with 1,001 items and no charged operations. -/
def DepthFields (m : Memory) (vm main : Word) (size : Nat) : Prop :=
  readLE m (vm + 376) 8 = 0 ∧ readLE m (vm + 160) 8 = 1000 ∧
  signed32 (readLE m (vm + 204) 4) = (size : Int) ∧
  (readLE m (vm + 208) 4).truncate 32 = 1000 ∧
  readLE m (vm + 288) 8 = main ∧ readLE m (vm + 296) 8 = 1001 ∧
  readLE m (vm + 304) 8 = 1003 ∧ readLE m (vm + 328) 8 = 0

/-- The local stores for the depth error retain the three links,
the live inputs and the engine's exact post-push counters. -/
theorem PushAfter.depthFrame
    (h : PushAfter live m old vm main ra g data index bytes bytes.length n 1001 1000 0 t)
    (clear : Clear old vm 440) (free : StackClear live old) :
    let out := depthStores t.mem (base old)
    DepthLinks out old ra ∧ DepthFields out vm main bytes.length ∧
    Preserved live old 296 m out := by
  have frame := depthStores_framed t.mem (base old)
  have lower {a : Word} {k : Nat} (gap : DisjointRead (base old) 296 a k) :
      DisjointRead (base old) 256 a k := fun j hj => le_trans (by decide) (gap j hj)
  have same (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440) :
      readLE (depthStores t.mem (base old)) (vm + off) k = readLE t.mem (vm + off) k :=
    frame _ _ (lower (separate (clear.field fits)).1)
  have loop : DisjointRead (base old) 256 (base old + 256) 8 := by
    conv => arg 1; rw [← BitVec.add_zero (base old)]
    exact DisjointRead.atOffsets (base old) (dst := 0) (by decide)
  have wrapper : DisjointRead (base old) 256 (base old + 280) 8 := by
    conv => arg 1; rw [← BitVec.add_zero (base old)]
    exact DisjointRead.atOffsets (base old) (dst := 0) (by decide)
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [(depthStores_fields _ _).1]
    simpa using h.calls.1
  · exact (frame _ _ loop).trans h.calls.2.1
  · exact (frame _ _ wrapper).trans h.calls.2.2.2.1
  · simp (disch := decide) only [DepthFields, same]
    refine ⟨h.charged, h.opcode, ?_, h.current, ?_, ?_, ?_, h.fields.2.2.2.2.2⟩
    · simpa [BitVec.add_assoc] using h.input.view.cursor
    · simpa using h.header.1
    · simpa [BitVec.add_assoc] using h.header.2.1
    · simpa [BitVec.add_assoc] using h.header.2.2
  intro a k span away
  exact (frame _ _ (lower (separate (free a k span away)).1)).trans (h.kept _ _ span away)

/-- Preserving the protected regions during conversion suffices
to recover all three saved links and the post-push engine fields. -/
theorem DepthLive.kept {out : Memory} (regions : DepthLive live protect old vm)
    (keep : Keeps protect heap out) (links : DepthLinks heap old ra)
    (fields : DepthFields heap vm main n) :
    DepthLinks out old ra ∧ DepthFields out vm main n := by
  have read (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440) :
      readLE out (vm + off) k = readLE heap (vm + off) k :=
    keep.read (by simpa using regions.engine.field off.toNat k fits)
  refine ⟨⟨(keep.read regions.step).trans links.1, (keep.read regions.loop).trans links.2.1,
    (keep.read regions.wrapper).trans links.2.2⟩, ?_⟩
  simp (disch := decide) only [DepthFields, read]
  exact fields

end BtcLean.Impl.ISA.RV64.Execute
