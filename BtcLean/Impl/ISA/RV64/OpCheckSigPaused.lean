import BtcLean.Impl.ISA.RV64.OpCheckSigEnv
import BtcLean.Impl.ISA.RV64.OpCheckSigSlots

/-!
  # The RV64 CHECKSIG opcode between two calls

  The opcode calls the constructor, the Verify method and the error test.
  Between any two of them the same facts hold.

  Checked claims:
  * A step that spares the saved words keeps the facts.
  * A write to the frame or below it is such a step if it misses these words.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The facts that hold between two calls since an earlier memory. -/
structure Paused (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (spent : Nat) (m heap : Memory) :
    Prop where
  /-- The facts of the call. -/
  env : Env p H S V E a c flags script sig key heap
  /-- The saved words. -/
  slots : Slots a.sp c key.length sig.length heap
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m heap

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {c : Call}
  {flags : Script.Flags} {script sig key : List UInt8} {m heap out : Memory}
  {spent more k d n off : Nat}

/-- A step that spares the saved words keeps the facts. -/
theorem Paused.after (paused : Paused p H S V E a c flags script sig key spent m heap)
    (frame : Frame p H S V E a c script sig key) (step : a.Step H more heap out)
    (quiet : Quiet a.sp heap out) :
    Paused p H S V E a c flags script sig key (spent + more) m out :=
  ⟨paused.env.after frame step, paused.slots.after quiet, paused.step.trans step⟩

/-- A write to a part of the frame between the saved words keeps the facts. -/
theorem Paused.write (paused : Paused p H S V E a c flags script sig key spent m heap)
    (frame : Frame p H S V E a c script sig key) (framed : Framed heap out (a.sp + word off) n)
    (fits : off + n ≤ 1104) (between : ∀ s ∈ offsets, s + 8 ≤ off ∨ off + n ≤ s) :
    Paused p H S V E a c flags script sig key spent m out := by
  have top := frame.top
  refine paused.after (more := 0) frame
    (SigParse.framed_step frame.place.held framed (by omega)) fun s mem i hi => ?_
  have apart := between s mem
  have low : s ≤ 1096 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  have eq := framed.byte (a := a.sp + word s) (n := 8) (i := i) (.atOffsets _ (by
    intro j
    have small := j.isLt
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)) hi
  rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at eq

/-- A write below the frame keeps the facts. -/
theorem Paused.below (paused : Paused p H S V E a c flags script sig key spent m heap)
    (frame : Frame p H S V E a c script sig key) (framed : Framed heap out (a.sp - word k) n)
    (deep : k ≤ a.depth) (fits : n ≤ k) :
    Paused p H S V E a c flags script sig key spent m out := by
  have held := frame.place.held
  have top := frame.top
  have floor := held.deep
  have bound := (held.base held.write).1
  refine paused.after (more := 0) frame (.stack held fun x away => ?_) fun s mem i hi => ?_
  · have eq := framed.byte (a := x) (n := 1) (i := 0) (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
      exact held.off_low away deep (by omega)) (by decide)
    rwa [show x + word 0 = x from BitVec.add_zero _] at eq
  have low : s ≤ 1096 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  have eq := framed.byte (a := a.sp + word s) (n := 8) (i := i) (fun j small => by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, BitVec.toNat_sub,
      StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
    omega) hi
  rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at eq

/-- A callee whose argument slots lie below the saved words keeps the facts if
it returns with the caller's link in place. -/
theorem Paused.call (paused : Paused p H S V E a c flags script sig key spent m heap)
    (frame : Frame p H S V E a c script sig key) (step : (a.callee k d n).Step H more heap out)
    (deep : k + d ≤ a.depth) (low : n ≤ k + 360)
    (link : ∀ i < 8, out (a.sp + word i) = heap (a.sp + word i)) :
    Paused p H S V E a c flags script sig key (spent + more) m out := by
  have top := frame.top
  have held := frame.place.held
  refine paused.after frame (step.caller held deep (by omega)) fun s mem i hi => ?_
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
  by_cases zero : s = 0
  · subst zero
    simpa using link i hi
  exact step.above held paused.env.used deep (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.OpCheckSig
