import BtcLean.Impl.ISA.X86.InterpreterMultiMiddle

/-!
  # The counters of the match of signatures and keys on x86-64

  Checked claims:
  * `Middle.called` and `Middle.below`: a call or a store that changes only
    the stack below the frame keeps the state of the phase and every slot.
  * `Counters.called`: it keeps the counters of the match.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {fs data : Word} {E : EvalCall}
  {more : List (Word × Nat)} {k j a left keys cap : Nat} {code : List UInt8}

/-- The stack below the frame. -/
def lowRange (E : EvalCall) : Word × Nat := (E.sp + 18446744073709485856#64, 65760)

/-- A call that changes only the stack below the frame keeps every slot. -/
theorem Middle.called (h : Middle H S first E true k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps [lowRange E] m heap)
    (work : HeapWork H S first heap (scriptBlocks data cap ++ more) j) :
    Middle H S first E true j data cap code more heap ∧
      ∀ o i, (o + 65760#64).toNat + i ≤ 67616 → SlotsApart (18446744073709485856#64, 65760) (o, i) →
        readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
  refine ⟨h.step fixed keep (List.forall_mem_singleton.mpr
    (.inl ⟨lowRange E, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩))
    (List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709485856#64, 65760))
      (s := (1024#64, 32)) (by decide))) work, fun o i fit sep => ?_⟩
  exact keep.read (h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self,
    fixed.frame.slot o i fit⟩) (Clear.apart (r := (E.sp + o, i))
      (List.forall_mem_singleton.mpr sep.spots))

/-- Stores below the frame are such a call. -/
theorem Middle.below {os : List (Word × Nat)} (h : Middle H S first E true k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (low : ∀ o ∈ os, (o.1 - 18446744073709485856#64).toNat + o.2 ≤ 65760) :
    Middle H S first E true k data cap code more heap ∧
      ∀ o i, (o + 65760#64).toNat + i ≤ 67616 → SlotsApart (18446744073709485856#64, 65760) (o, i) →
        readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
  have wide : Changes (spots E.sp [(18446744073709485856#64, 65760)]) m heap :=
    StackBlock.spots_cover keep fun o mem => ⟨_, List.mem_singleton_self _, low o mem⟩
  exact h.called fixed (.changes wide (fixed.frame.owned (os := [(18446744073709485856#64, 65760)])
    h.work (by decide)))
    (fixed.frame.changes h.work wide (by decide))

/-- The slots that the walk reads and writes. -/
structure Counters (m : Memory) (E : EvalCall) (a left keys : Nat) : Prop where
  /-- The position of the next signature. -/
  index : readLE m (E.sp + 56#64) 4 = word a
  /-- The number of signatures left. -/
  left : readLE m (E.sp + 48#64) 4 = word left
  /-- The number of all keys. -/
  keys : readLE m (E.sp + 44#64) 4 = word keys

/-- They survive calls. -/
theorem Counters.called (h : Counters m E a left keys)
    (same : ∀ o i, (o + 65760#64).toNat + i ≤ 67616 →
      SlotsApart (18446744073709485856#64, 65760) (o, i) →
      readLE heap (E.sp + o) i = readLE m (E.sp + o) i) : Counters heap E a left keys :=
  ⟨(same _ _ (by decide) (by decide)).trans h.index,
    (same _ _ (by decide) (by decide)).trans h.left,
    (same _ _ (by decide) (by decide)).trans h.keys⟩

end BtcLean.Impl.ISA.X86.Interpreter.Multi
