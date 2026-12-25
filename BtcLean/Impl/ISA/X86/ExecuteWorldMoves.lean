import BtcLean.Impl.ISA.GoFrameLift
import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.X86.ExecuteWorld
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # Move the opcode loop across runtime calls on x86-64

  Checked claims:
  * The loop also protects the records of the runtime.
  * The premises hold again after loop steps and after runtime calls.
  * A new object can join the fixed inputs.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {old g vm pair main x : Word} {depth cost : Nat}

/-- A range that misses a byte. -/
theorem at_byte {a : Word} {n : Nat} (h : n ≤ (x - a).toNat) : DisjointRead a n x 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  simpa using h

/-- A byte that a range misses. -/
theorem of_byte {a : Word} {n : Nat} (h : DisjointRead a n x 1) : n ≤ (x - a).toNat := by
  simpa using h 0 Nat.one_pos

/-- Equal reads of one byte give equal bytes. -/
theorem byte_of_read (h : readLE heap x 1 = readLE m x 1) : heap x = m x := by
  have h : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using h
  simpa using congrArg (BitVec.setWidth 8) h

/-- A byte outside the area lies outside every frame of the loop and of the
constructor. -/
theorem area_quiet (held : StackArea.Held p H (loopArea old depth)) (deep : 400 ≤ depth)
    (off : (loopArea old depth).Off x) :
    NewEngine.Clear old x 1 ∧ DisjointRead (dupBase (child old)) 148 x 1 := by
  have gap : DisjointRead (base old - word 400) 800 x 1 :=
    at_byte (held.off_low off deep (by dsimp only; omega))
  have part (a : Word) (o n : Nat) (eq : base old - word 400 + BitVec.ofNat 64 o = a)
      (fits : o + n ≤ 800) : DisjointRead a n x 1 := eq ▸ gap.storeField o n fits
  refine ⟨⟨part _ 504 296 ?_ (by decide), part _ 272 256 ?_ (by decide), ?_⟩,
    part _ 72 148 ?_ (by decide)⟩
  · simp only [base, child, word]; bv_omega
  · simp only [base, child, word]; bv_omega
  · exact part _ 264 8 (by simp only [base, child, word]; bv_omega) (by decide)
  · simp only [base, dupBase, child, word]; bv_omega

/-- The loop writes no live byte outside the constructor's frame. -/
theorem Around.input (h : Around I old x) (away : DisjointRead old 296 x 1) : I x :=
  h.resolve_right fun slot => by
    have := of_byte away
    bv_omega

/-- Bytes that keep their values are preserved. -/
theorem preserved_around (same : ∀ x, I x → heap x = m x) :
    Preserved (Around I old) old 296 m heap := fun b n span away => by
  refine Taproot.read_kept (P := fun x => heap x = m x) (fun _ h => h) ⟨span.1, fun i hi => ?_⟩
  refine same _ ((span.2 i hi).input fun j hj => ?_)
  obtain rfl : j = 0 := by omega
  simpa using away i hi

/-- The inputs keep their values if the loop preserves its live bytes. -/
theorem kept_around (same : Preserved (Around I old) old 296 m heap) (mem : I x)
    (away : DisjointRead old 296 x 1) : heap x = m x :=
  byte_of_read (same x 1 ⟨by have := x.isLt; omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    exact .inl (by simpa using mem)⟩ away)

namespace World

/-- An input is quiet. -/
theorem quiet (w : World p H I m old g vm pair main depth)
    (off : (loopArea old depth).Off x) (engine : 440 ≤ (x - vm).toNat)
    (items : 24 * 1003 ≤ (x - main).toNat) : Quiet old vm main x :=
  have ⟨clear, frames⟩ := area_quiet w.frame.held w.deep off
  ⟨clear, frames, at_byte engine, at_byte items⟩

/-- The premises of the loop, where the records of the runtime are protected
as well. -/
theorem wide (w : World p H I m old g vm pair main depth) {data cap : Word} {bytes : List UInt8}
    (script : ParseInput p (Around I old) m old g data cap bytes) :
    LoopEnv p (fun x => Around I old x ∨ H.records x) m old g vm pair main :=
  w.env.rebase (fun _ _ _ _ => rfl) (fun x mine => w.quiet (w.frame.held.records x mine)
    (w.engine.records mine) (w.items.records mine)) script

/-- The premises after a runtime call. -/
theorem after (w : World p H I m old g vm pair main depth)
    (frame : GoFrame p H (loopArea old depth) g I m heap) (grown : H.Grown cost m heap)
    {data cap : Word} {bytes : List UInt8}
    (script : ParseInput p (Around I old) m old g data cap bytes) :
    World p H I heap old g vm pair main depth where
  env := by
    have := w.env.rebase (J := fun _ => False) (preserved_around frame.same)
      (fun _ => False.elim) script
    simpa only [or_false] using this
  frame := frame.rebase
  deep := w.deep
  engine := w.engine.after grown
  items := w.items.after grown

/-- Steps of the loop leave the records of the runtime alone, so its assertion
cache stays valid. -/
theorem cached (w : World p H I m old g vm pair main depth)
    (same : Preserved (fun x => Around I old x ∨ H.records x) old 296 m heap)
    (valid : writerAssert.Cached p H m) : writerAssert.Cached p H heap := by
  refine valid.same fun x mine => byte_of_read (same x 1 ⟨?_, fun i hi => ?_⟩
    (area_quiet w.frame.held w.deep (w.frame.held.records x mine)).1.1)
  · have := x.isLt; omega
  · obtain rfl : i = 0 := by omega
    simpa using Or.inr mine

/-- The premises after steps of the loop. -/
theorem stepped (w : World p H I m old g vm pair main depth)
    (same : Preserved (fun x => Around I old x ∨ H.records x) old 296 m heap)
    {data cap : Word} {bytes : List UInt8}
    (script : ParseInput p (Around I old) m old g data cap bytes) :
    GoFrame p H (loopArea old depth) g I m heap ∧ H.Grown 0 m heap ∧
      World p H I heap old g vm pair main depth := by
  have byte (x : Word) (mem : Around I old x ∨ H.records x)
      (off : (loopArea old depth).Off x) : heap x = m x := by
    refine byte_of_read (same x 1 ⟨?_, fun i hi => ?_⟩
      (area_quiet w.frame.held w.deep off).1.1)
    · have := x.isLt; omega
    · obtain rfl : i = 0 := by omega
      simpa using mem
  obtain ⟨frame, grown⟩ := w.frame.quiet
    (fun x mine => byte x (.inr mine) (w.frame.held.records x mine))
    fun x mem => byte x (.inl (.inl mem)) (w.frame.off x mem)
  exact ⟨frame, grown, w.after frame grown script⟩

/-- New objects join the inputs. -/
theorem protect (w : World p H I m old g vm pair main depth)
    (off : ∀ x, J x → (loopArea old depth).Off x) (safe : ∀ x, J x → H.Safe (base old) m x)
    (engine : ∀ x, J x → 440 ≤ (x - vm).toNat)
    (items : ∀ x, J x → 24 * 1003 ≤ (x - main).toNat) {data cap : Word} {bytes : List UInt8}
    (script : ParseInput p (Around I old) m old g data cap bytes) :
    World p H (fun x => I x ∨ J x) m old g vm pair main depth where
  env := by
    have := w.env.rebase (J := J) (fun _ _ _ _ => rfl)
      (fun x mem => w.quiet (off x mem) (engine x mem) (items x mem)) script
    have same : (fun x => Around I old x ∨ J x) = Around (fun x => I x ∨ J x) old := by
      funext x
      exact propext (by unfold Around; tauto)
    rwa [same] at this
  frame := w.frame.protect off safe
  deep := w.deep
  engine := { w.engine with apart := fun x mem => mem.elim (w.engine.apart x) (engine x) }
  items := { w.items with apart := fun x mem => mem.elim (w.items.apart x) (items x) }

end World

end BtcLean.Impl.ISA.X86.Execute
