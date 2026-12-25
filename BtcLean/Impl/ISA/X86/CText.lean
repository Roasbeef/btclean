import BtcLean.Impl.ISA.X86.HeapLibrary

/-!
  # Texts that end with a zero byte

  C functions find the end of a text by its first zero byte.

  Checked claims:
  * There is at most one text at an address.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The bytes `text` at `a` end with the first zero byte. -/
structure CText (p : Permissions) (m : Memory) (a : Word) (text : List UInt8) : Prop where
  /-- The text and the zero byte can be read. -/
  read : UserSpan p.readable a (text.length + 1)
  /-- The text. -/
  data : ShaReply.argument m a (word text.length) = text
  /-- The zero byte. -/
  stop : m (a + word text.length) = 0#8
  /-- There is no earlier one. -/
  plain : (0 : UInt8) ∉ text

variable {p : Permissions} {m : Memory} {a : Word} {text other : List UInt8}

/-- A text is no longer than another one at the same address. -/
private theorem CText.le (h : CText p m a text) (h' : CText p m a other) :
    other.length ≤ text.length := by
  by_contra! lt
  have wide : other.length < 2 ^ 64 := by
    have := congrArg List.length h'.data
    rw [ShaReply.argument, List.length_ofFn] at this
    exact this ▸ (word other.length).isLt
  have value : (word other.length).toNat = other.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
  refine h'.plain (h'.data ▸ ?_)
  rw [ShaReply.argument, List.mem_ofFn]
  exact ⟨⟨text.length, by omega⟩, by rw [h.stop]; rfl⟩

/-- There is at most one text at an address. -/
theorem CText.length_eq (h : CText p m a text) (h' : CText p m a other) :
    text.length = other.length := le_antisymm (h'.le h) (h.le h')

end BtcLean.Impl.ISA.X86
