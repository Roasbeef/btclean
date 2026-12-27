import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The type `StreamModel`

  This type belongs to `StreamLibrary.lean`:
  the string streams of the C++ library on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the C++ library knows about a string stream between two calls. The proof does not look
into the object. It only uses that the fact survives changes elsewhere. -/
structure StreamModel (p : Permissions) where
  /-- The object at an address is a stream with these blocks. -/
  holds : Word → List (Word × Nat) → Memory → Prop
  /-- The fact is about the object, its blocks and bytes that the program never writes. -/
  moved : ∀ {a bs m heap}, holds a bs m → Frozen p m heap → Copy m heap a a 376 →
    (∀ q ∈ bs, Copy m heap q.1 q.1 q.2) → holds a bs heap

end BtcLean.Impl.ISA.RV64.Chain
