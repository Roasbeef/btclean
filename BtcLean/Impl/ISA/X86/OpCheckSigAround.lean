import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.X86.ExecutePushItem
import BtcLean.Impl.ISA.X86.OpCheckSigQuestion

/-!
  # What the x86-64 CHECKSIG opcode may read around its frame

  Checked claims:
  * Live bytes outside the frame of NewEngine keep their first values.
  * The opcode can read the slices of its caller and the two pushed items.
  * The facts about the memory survive the steps of the opcode.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Tokenizer (word sliceBase sliceCapacity)
open BtcLean.Impl.ISA.X86.Execute (PushItem)
open BtcLean.Impl.ISA.X86.NewEngine (ParseInput)

variable {p : Permissions} {H : GoHeap} {live : Word → Prop}
  {old vm pair main b g data capacity thread : Word} {m heap out : Memory}
  {n depth cost pos cap d : Nat} {token : Script.Token} {bytes : List UInt8}

/-- A lasting range is live and outside the frame of NewEngine. -/
theorem lasting_span (span : Span (Lasting live old) b n) :
    Span live b n ∧ DisjointRead old 296 b n :=
  ⟨span.mono fun _ h => h.1, fun i hi => (span.2 i hi).2⟩

/-- A live range outside the frame is lasting. -/
theorem span_lasting (span : Span live b n) (away : DisjointRead old 296 b n) :
    Span (Lasting live old) b n := ⟨span.1, fun i hi => ⟨span.2 i hi, away i hi⟩⟩

/-- One byte is a range. -/
theorem single {P : Word → Prop} {x : Word} (h : P x) : Span P x 1 :=
  ⟨by have := x.isLt; omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

/-- The engine keeps every lasting byte. -/
theorem Lasting.byte {x : Word} (h : Lasting live old x) (kept : Preserved live old 296 m heap) :
    heap x = m x := by
  obtain ⟨one, two⟩ := lasting_span (single h)
  have eq := kept x 1 one two
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The opcode leaves lasting ranges alone. -/
theorem Shared.lasting (h : Shared H depth live old vm pair main m)
    (span : Span (Lasting live old) b n) : Span ((area old depth).Spared H m) b n :=
  h.live b n (lasting_span span).1 (lasting_span span).2

/-- The opcode leaves lasting bytes alone. -/
theorem Shared.one {x : Word} (h : Shared H depth live old vm pair main m)
    (last : Lasting live old x) : (area old depth).Spared H m x := by
  simpa using (h.lasting (single last)).2 0 (by decide)

/-- A readable range that the opcode leaves alone is an input. -/
theorem spared_source (span : Span ((area old depth).Spared H m) b n)
    (read : Span p.readable b n) : Source p H (area old depth) m b n :=
  ⟨read, span.mono fun _ h => h.safe, span.mono fun _ h => h.away⟩

/-- The facts survive steps of the opcode. -/
theorem Shared.after (h : Shared H depth live old vm pair main m) (e : H.Grown cost m heap) :
    Shared H depth live old vm pair main heap := by
  have all {b : Word} {n : Nat} (s : Span ((area old depth).Spared H m) b n) :
      Span ((area old depth).Spared H heap) b n := s.mono fun _ k => ⟨k.away, k.safe.grown e⟩
  exact ⟨⟨h.used.area.mono fun _ k => k.grown e, fun x low high =>
      e.live x (h.used.whole x low high)⟩, h.frames.mono e.live, all h.upper,
    fun b n span away => all (h.live b n span away), all h.engine, all h.pair, all h.items⟩

/-- The opcode has a frame below the engine. Its inputs are the lasting bytes,
with their values before NewEngine. -/
theorem Shared.frame (h : Shared H depth live old vm pair main heap)
    (place : Place p H live old g depth m) (same : ∀ x, Lasting live old x → heap x = m x) :
    GoFrame p H (area old depth) g (Lasting live old) m heap where
  held := place.held
  aligned := place.aligned
  used := h.used
  guard := place.guard
  bound := place.bound
  mark := place.mark
  off _ last := (h.one last).away
  same := same
  safe _ last := (h.one last).safe

/-- A fixed range is an input of the opcode. -/
theorem Shared.reads (h : Shared H depth live old vm pair main heap)
    (span : Span (Fixed p live old) b n) : Span (Reads p H (area old depth) heap) b n :=
  span.mono fun _ x => ⟨x.1, (h.one x.2).safe, (h.one x.2).away⟩

/-- A fixed slice is an input of the opcode. -/
theorem Shared.slice {len cap : Word} (h : Shared H depth live old vm pair main heap)
    (same : ∀ x, Lasting live old x → heap x = m x)
    (at_ : Slice (Fixed p live old) m b len cap bytes) :
    Slice (Reads p H (area old depth) heap) heap b len cap bytes :=
  { at_ with
    span := h.reads at_.span
    bytes := fun i hi => (same _ (at_.span.2 i hi).2).trans (at_.bytes i hi) }

/-- The bytes of a pushed item are a fixed slice. -/
theorem item_slice (item : PushItem p out main data bytes.length pos cap d token)
    (ctx : ParseInput p live m old thread data capacity bytes)
    (before : Preserved live old 296 m out)
    (room : token.data.length ≤ (sliceCapacity pos cap token.opcode).toNat ∧
      (sliceCapacity pos cap token.opcode).toNat < 2 ^ 63) :
    Slice (Fixed p live old) m (sliceBase data pos cap token.opcode) (word token.data.length)
      (sliceCapacity pos cap token.opcode) token.data := by
  by_cases zero : token.data.length = 0
  · refine ⟨rfl, room, ?_, fun j hj => by omega⟩
    rw [zero]
    exact ⟨by have := (sliceBase data pos cap token.opcode).isLt; omega,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨start, ptr, fits⟩ := item.source (by omega)
  have span : Span (Lasting live old) (sliceBase data pos cap token.opcode) token.data.length := by
    rw [ptr]
    exact span_lasting (ctx.backing.field start _ fits) (ctx.outside.1.field start _ fits)
  have read := item.readable (by omega)
  exact ⟨rfl, room, ⟨span.1, fun i hi => ⟨(read.2 i hi).2, span.2 i hi⟩⟩,
    fun i hi => ((span.2 i hi).byte before).symm.trans (item.contents i hi)⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
