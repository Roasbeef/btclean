import BtcLean.Impl.ISA.RV64.CoreFrameState
import BtcLean.Impl.ISA.RV64.CorePush
import BtcLean.Impl.ISA.RV64.CoreSessionPart

/-!
  # A script object in the frame of a routine on RV64

  VerifyWitnessProgram builds the script for a key hash in a local object.
  All of its 25 bytes fit in the object itself.

  Checked claims:
  * A short push goes behind the bytes that are there.
  * The other local variables stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

/-- The slots that a push changes. -/
def pushSlots (o : Word) : List (Word × Nat) := [(18446744073709547264#64, 4352), (o, 32)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell back sp o vec ptr : Word} {A : FrameShape}
  {rest mine blocks : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes sig : List UInt8}

/-- The callee's ranges as slots of the frame. -/
private theorem pushRanges_eq : pushRanges (sp - 128#64) (sp + o) = spots sp (pushSlots o) := by
  simp only [pushRanges, pushSlots, spots, List.map_cons, List.map_nil]
  rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
  rfl

/-- Short bytes are pushed behind those in the object at `o`. -/
theorem FrameState.push (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell A sp rest)
    (call : Calling sp g m push back u) (even : back.toNat % 2 = 0)
    (align : (sp + o).toNat % 8 = 0) (script : HeapScript u.mem (sp + o) (sp + o) 0 bytes)
    (few : bytes.length ≤ 2) (operand : Operand p H (A.range sp) u.mem vec ptr sig)
    (short : bytes.length + 1 + sig.length ≤ 28) (dst : u.regs 10 = sp + o)
    (from_ : u.regs 11 = vec) (deep : 4352 ≤ A.depth ∧ A.depth < 2 ^ 64)
    (fit : A.Fits (pushSlots o)) (apart : SlotsApart (18446744073709547264#64, 4352) (o, 32))
    (gap : ∀ z ∈ pushSlots o, ∀ v ∈ cellSlots vals, SlotsApart z v)
    (fits : A.Fits (cellSlots vals))
    (next : ∀ v, CallSite sp g back v → v.regs 10 = sp + o →
      HeapScript v.mem (sp + o) (sp + o) 0 (bytes ++ Script.pushEncoding sig) →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  have at0 : sp = sp - 128#64 + 128#64 := (BitVec.sub_add_cancel _ _).symm
  have whole : Part (A.range sp) S := fixed.frame.inside
  have inner : StackFrame (A.range sp) 4224 128 (sp - 128#64) :=
    fixed.frame.whole.callee (taken := 128) at0 (by decide) deep.1 deep.2
  have ranges := pushRanges_eq (sp := sp) (o := o)
  have inside := A.slots (sp := sp) fit
  rw [← ranges] at inside
  simp only [pushRanges, List.forall_mem_cons] at inside
  have away : Apart (sp - 128#64 - BitVec.ofNat 64 4224, 4352) (sp + o, 32) := by
    refine spots_apart (sp := sp) (os := [(18446744073709547264#64, 4352)]) (zs := [(o, 32)])
      (by simpa using apart) _ ?_ _ (by simp [spots])
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    simp [spots]
  refine pushInline (fixed.ses.part h.work whole) inner (at0 ▸ call) even
    (h.work.part whole) align inside.2.1 away script few operand
    short dst from_ fun v site result script work trail => next v (at0.symm ▸ site) result script ?_
  rw [ranges] at trail
  exact h.callee (rs := []) (os := pushSlots o) fixed trail (h.work.within work whole) (by simp)
    fit gap fits

end BtcLean.Impl.ISA.RV64.CoreSpend
