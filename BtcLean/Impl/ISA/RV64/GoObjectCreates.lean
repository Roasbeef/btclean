import BtcLean.Impl.ISA.RV64.GoObjectReply

/-!
  # A library that serves the Go allocation of a 32-byte array

  The instructions of runtime.newobject stay outside the proof. This contract
  takes their place.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every allocation of a digest for which there is room. -/
structure Creates (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, ObjectCall p s → H.charge 32 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, ObjectCall p s → H.charge 32 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh cleared buffer. -/
  effect : ∀ s t, ObjectCall p s → lib.reply s t → t.pc = s.regs 1 ∧ ObjectReply p H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

end BtcLean.Impl.ISA.RV64
