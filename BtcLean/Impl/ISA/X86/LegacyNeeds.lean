import BtcLean.Impl.ISA.X86.CloneNeeds
import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.LegacyHashes
import BtcLean.Impl.ISA.X86.SeparatorState

/-!
  # What calcSignatureHash needs on x86-64

  This record collects the linked code, the callees and the runtime calls of
  the routine.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code and the calls that the routine needs with `depth` bytes of stack
below its frame. The hash call takes at most `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The routine itself. -/
  code : Linked p I start (btcdAMD64CalcSignatureHashBase, btcdAMD64CalcSignatureHash)
  /-- The separator filter has enough stack for its frame and its callees. -/
  filter : ∃ d, 8 + (192 + d) ≤ depth ∧ Separators.Needs p lib H d I start
  /-- The transaction copy has enough stack for its frame and its callees. -/
  clone : ∃ d, 8 + (240 + d) ≤ depth ∧ Clone.Needs p lib H d I start
  /-- The allocation of an object. -/
  make : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)
  /-- The descriptor of the result type. -/
  type : Constant p I start (GoType.hash.base, GoType.hash.image)
  /-- The runtime allocates objects. -/
  makes : ∃ d, 8 + d ≤ depth ∧ GoType.Makes p lib H d
  /-- The code of the double hash. -/
  driver : Linked p I start (btcdAMD64DoubleHashRawBase, btcdAMD64DoubleHashRaw)
  /-- The double hash of the closure. -/
  hashes : ∃ d, 8 + d ≤ depth ∧ Hashes p lib H d fee I start

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth fee : Nat} {I : Word → Prop}
  {start : Memory}

/-- The addresses are canonical. -/
theorem Needs.user (h : Needs p lib H depth fee I start) : Canonical p :=
  let ⟨_, _, needs⟩ := h.clone
  needs.user

/-- The write barrier flag. -/
theorem Needs.flag (h : Needs p lib H depth fee I start) : Opcodes p I start :=
  let ⟨_, _, needs⟩ := h.clone
  needs.flag

/-- A CALL has enough stack. -/
theorem Needs.deep (h : Needs p lib H depth fee I start) : 8 ≤ depth := by
  obtain ⟨d, le, _⟩ := h.clone
  omega

/-- The return addresses in the routine are canonical. -/
theorem canonical {k : Nat} (small : k ≤ 1024) :
    (btcdAMD64CalcSignatureHashBase + word k).toNat < 2 ^ 47 := by
  have base : btcdAMD64CalcSignatureHashBase.toNat = 0x798920 := by decide
  rw [BitVec.toNat_add, base, word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Legacy
