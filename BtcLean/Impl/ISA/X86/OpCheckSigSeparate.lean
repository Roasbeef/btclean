import BtcLean.Impl.ISA.X86.ExecuteInvoke

/-!
  # The objects of the x86-64 engine lie apart

  Checked claims:
  * The engine, the pair of script slices and the main stack that the
    constructor returns do not overlap. The engine and the main stack miss the
    live bytes and the frames of the loop.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.X86.Execute (returnedFrame separate)
open BtcLean.Impl.ISA.X86.NewEngine (child Clear Success)

/-- The engine at `vm`, the pair of script slices and the main stack. -/
structure Separate (live : Word → Prop) (old vm pair main : Word) : Prop where
  /-- The engine holds no live byte. -/
  engine : ∀ b n, Span live b n → DisjointRead vm 440 b n
  /-- The main stack holds no live byte. -/
  items : ∀ b n, Span live b n → DisjointRead main (24 * 1003) b n
  /-- The engine and the pair. -/
  pair : DisjointRead vm 440 pair 48
  /-- The main stack and the engine. -/
  table : DisjointRead main (24 * 1003) vm 440
  /-- The engine and the frames of the loop. -/
  engineFrames : DisjointRead vm 440 (child old) 440
  /-- The main stack and the frames of the loop. -/
  itemsFrames : DisjointRead main (24 * 1003) (child old) 440

/-- The objects of a returned engine lie apart. -/
theorem Separate.of {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
    {old fs vm pair script len cap main alt : Word} {s : State}
    (success : Success p live old fs vm pair m r script len cap main alt s)
    (clear : Clear old vm 440) (outside : DisjointRead main (24 * 1003) (child old) 440) :
    Separate live old vm pair main := by
  have data := returnedFrame success
  have items := success.2.2.2.2.2.2.2.2.2.2.2.1
  exact {
    engine := fun b n span => data.engine.apart span
    items := fun b n span => items.apart (span.mono fun _ h => .inl (.inl h))
    pair := (data.array.apart data.engine.protectedSpan).flip
    table := items.apart (data.engine.protectedSpan.mono fun _ h => .inl h)
    engineFrames := (separate clear).flip
    itemsFrames := outside }

end BtcLean.Impl.ISA.X86.OpCheckSig
