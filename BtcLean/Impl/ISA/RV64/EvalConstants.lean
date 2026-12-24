import BtcLean.Impl.ISA.RV64.EvalSignatureSlots
import BtcLean.Impl.ISA.RV64.EvalMask

/-!
  # The interpreter slots that no opcode changes

  Before the first opcode, EvalScript stores its arguments and the mask of
  enabled opcodes in its frame. Later opcodes only read these slots. A
  signature check passes four of them on to its helper.

  Checked claims:
  * Constants.after keeps all five slots under a write that misses them.
  * The start of the script is determined by the script object.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {r : Nat → Word} {sp data obj : Word} {m heap : Memory} {n k : Nat}

/-- The mask of enabled opcodes and the four arguments of a signature check
have their values from the start of the run. -/
structure Constants (r : Nat → Word) (sp data : Word) (m : Memory) : Prop where
  /-- The dispatcher tests each opcode against this mask. -/
  mask : readLE m (sp + 64) 8 = enabledMask
  /-- The script start, flags, record and checker are the caller's. -/
  slots : SigSlots r sp data m

/-- The slots survive a change of memory that preserves each of them. -/
theorem Constants.after (h : Constants r sp data m)
    (mask : readLE heap (sp + 64) 8 = readLE m (sp + 64) 8) (keep : SigKept sp m heap) :
    Constants r sp data heap :=
  ⟨mask.trans h.mask, h.slots.after keep⟩

/-- A script object holds one program, so its start is unique. -/
theorem storage_unique {left right : Word} (a : Storage m obj left n) (b : Storage m obj right k)
    (small : n < 2 ^ 31) (small' : k < 2 ^ 31) : left = right := by
  have inj : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → word x = word y → x = y := by
    intro x y hx hy eq
    have := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  rcases a with ⟨x, lo, rfl⟩ | ⟨x, rfl⟩ <;> rcases b with ⟨y, lo', rfl⟩ | ⟨y, rfl⟩
  · rfl
  · have := inj (by omega) (by omega) (x.symm.trans y)
    omega
  · have := inj (by omega) (by omega) (x.symm.trans y)
    omega
  · rfl

end BtcLean.Impl.ISA.RV64.Eval
