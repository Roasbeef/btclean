import BtcLean.Impl.ISA.RV64.ExecutePositiveCall

/-!
  # Reaching the byte allocator from the first RV64 PushInt

  The new frame extends 120 bytes below the dispatcher. The two
  argument spills occupy the caller's outgoing slots. The stronger
  stack guard bound is needed at PushInt entry.

  Checked claims:
  * The frame writes preserve protected inputs outside the old frame.
  * The small positive call reaches the linked byte allocator with
    exactly the four saved words of the PushInt prologue.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8}

/-- PushInt reserves 120 bytes below the dispatcher. -/
def numberBase (old : Word) : Word := dispatchBase old + (-120)

/-- Popping the PushInt frame restores the dispatcher stack. -/
theorem number_top (old : Word) : numberBase old + 120 = dispatchBase old := by
  unfold numberBase
  rw [BitVec.add_assoc, show (-120 : Word) + 120 = 0#64 from rfl, BitVec.add_zero]

/-- The stack and separation requirements for the positive push. -/
structure NumberStack (p : Permissions) (live : Word → Prop) (old vm main : Word) : Prop where
  /-- The dispatcher has its own frame. -/
  caller : DispatchStack p live old vm main
  /-- The link and argument slots are readable. -/
  read : Span p.readable (numberBase old) 144
  /-- The frame and argument slots are writable. -/
  write : Span p.writable (numberBase old) 144
  /-- The saved words are aligned. -/
  aligned : (numberBase old).toNat % 8 = 0
  /-- The frame misses all protected regions outside the constructor. -/
  outside : ∀ a k, Span live a k → DisjointRead old 296 a k →
    DisjointRead (numberBase old) 144 a k
  /-- Engine storage misses the frame. -/
  engine : DisjointRead (numberBase old) 144 vm 440
  /-- The stack item misses the frame. -/
  item : DisjointRead (numberBase old) 144 main 24

/-- The input to the allocator after the dispatcher and PushInt prologues. -/
def numberHeap (heap : Memory) (old vm ra : Word) (op : UInt8) (n : Nat) : Memory :=
  numberFrame (numberEntry heap old vm ra op) (numberBase old)
    (btcdRV64DispatchOpcodeBase + 482) (vm + 288) (BitVec.ofNat 64 n)

/-- The additional frame stores preserve the original protected inputs. -/
theorem numberHeap_kept (h : Success p live old vm pair m r script 0 cap main alt s)
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (ra : Word) (op : UInt8) (n : Nat) :
    Preserved live old 296 m (numberHeap s.mem old vm ra op n) := by
  intro a k span sep
  exact (numberFrame_framed _ _ _ _ _ _ _ (frame.outside _ _ span sep)).trans
    (numberEntry_kept h free frame.caller ra op a k span sep)

/-- At the first positive constant the linked PushInt prologue and
trampoline enter makeslice with the pinned descriptor and capacity nine. -/
theorem AtNumber.request (req : AtNumber s.mem old vm ra (r 27) op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (code : Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
      (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (free : StackClear live old) (frame : NumberStack p live old vm main)
    (room : (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat)
    (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p t (fun u => NumberCall p (numberBase old) (r 27) u ∧
      u.mem = numberHeap s.mem old vm ra op n) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, link, top, thread, ptr, val, mem⟩ := req
  dsimp only at addr link top thread ptr val mem
  subst pc out
  have kept := numberEntry_kept h free frame.caller ra op
  have image := code.after kept
  have num : (rs 11).toNat = n := by
    rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨⟨pc, a, heap⟩, run, dest, back, sp', g', typ, len, size, eq⟩ :=
    requestNumber (r := rs) image.1 image.2.1 (frame.outside _ _ code.2.2.1 code.2.2.2)
      frame.write frame.aligned (top.trans (number_top old).symm)
      (by rw [thread]; exact ctx.access.guard)
      (by rw [thread, kept _ _ ctx.guard ctx.apart, number_top]; exact room)
      (num.symm ▸ lo) (num.symm ▸ hi)
  dsimp only at dest back sp' g' typ len size eq
  rw [link, ptr, val] at eq
  subst pc heap
  have after := numberHeap_kept h free frame ra op n
  obtain ⟨u, tail, call, same⟩ := numberJump (support.after after) (elem.after after)
    back sp' (g'.trans thread) typ len size
  exact ⟨u, run.trans tail, call, same⟩

end BtcLean.Impl.ISA.RV64.Execute
