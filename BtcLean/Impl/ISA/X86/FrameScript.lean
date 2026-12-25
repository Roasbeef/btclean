import BtcLean.Impl.ISA.X86.CheckSigPush
import BtcLean.Impl.ISA.X86.FrameState
import BtcLean.Impl.ISA.X86.SessionPart

/-!
  # A script object in the frame of a routine on x86-64

  VerifyWitnessProgram builds the script for a key hash in a local object.
  All of its 25 bytes fit in the object itself.

  Checked claims:
  * A short push goes behind the bytes that are there.
  * The other local variables stay as they are.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- The slots that a push changes. -/
def pushSlots (o : Word) : List (Word × Nat) := [(18446744073709547312#64, 4304), (o, 32)]

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs back sp o vec ptr : Word} {A : FrameShape}
  {rest mine blocks : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes sig : List UInt8}

/-- The callee's ranges as slots of the frame. -/
private theorem pushRanges_eq : pushRanges (sp - 80#64) (sp + o) = spots sp (pushSlots o) := by
  simp only [pushRanges, pushSlots, spots, List.map_cons, List.map_nil]
  rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
  rfl

/-- Short bytes are pushed behind those in the object at `o`. -/
theorem FrameState.push (h : FrameState H S base start A sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp rest)
    (call : Calling sp fs g m push back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (script : HeapScript u.mem (sp + o) (sp + o) 0 bytes)
    (few : bytes.length ≤ 2)
    (operand : CheckSig.Operand p H (A.range sp) u.mem vec ptr sig)
    (short : bytes.length + 1 + sig.length ≤ 28) (dst : u.regs 7 = sp + o)
    (from_ : u.regs 6 = vec) (deep : 4304 ≤ A.depth) (fit : A.Fits (pushSlots o))
    (apart : SlotsApart (18446744073709547312#64, 4304) (o, 32))
    (gap : ∀ z ∈ pushSlots o, ∀ v ∈ cellSlots vals, SlotsApart z v)
    (fits : A.Fits (cellSlots vals))
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 = sp + o →
      HeapScript v.mem (sp + o) (sp + o) 0 (bytes ++ Script.pushEncoding sig) →
      FrameState H S base start A sp rest mine k v.mem vals blocks → Served p lib post v) :
    Served p lib post u := by
  have small := fixed.usable.small
  have at0 : sp = sp - 80#64 + 80#64 := (BitVec.sub_add_cancel _ _).symm
  have whole : Part (A.range sp) S := fixed.frame.inside
  have inner : StackFrame (A.range sp) 4224 80 (sp - 80#64) :=
    fixed.frame.whole.callee (taken := 80) at0 (by decide) deep (by omega)
  have ranges := pushRanges_eq (sp := sp) (o := o)
  have inside := A.slots (sp := sp) fit
  rw [← ranges] at inside
  simp only [pushRanges, List.forall_mem_cons] at inside
  have away : Apart (sp - 80#64 - BitVec.ofNat 64 4224, 4304) (sp + o, 32) := by
    refine spots_apart (sp := sp) (os := [(18446744073709547312#64, 4304)]) (zs := [(o, 32)])
      (by simpa using apart) _ ?_ _ (by simp [spots])
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    simp [spots]
  refine pushInline (fixed.ses.part h.work whole fixed.usable.small) inner (at0 ▸ call) df user
    (h.work.part whole) inside.2.1 away script few operand
    short dst from_ fun v site result script work trail => next v (at0.symm ▸ site) result script ?_
  rw [ranges] at trail
  exact h.callee (rs := []) (os := pushSlots o) fixed trail (h.work.within work whole) (by simp)
    fit gap fits

end BtcLean.Impl.ISA.X86
