import BtcLean.Impl.ISA.X86.Chain.TxRejectInput
import BtcLean.Impl.ISA.X86.Chain.TxRejectSize
import BtcLean.Impl.ISA.X86.Chain.TxRejectValue

/-!
  # The rejections of a transaction in Core on x86-64

  Checked claims:
  * `txRecorded`: every rejection records the code `TX_CONSENSUS` in the state.
  * `txReject`: it then returns the blocks of its strings.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {g : Flags} {c : TxFault}

/-- Every rejection builds the strings and records them in the state. -/
theorem txRecorded (c : TxFault) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) (h : Rejecting p H c r u m) :
    Leads p lib ⟨faultBase c, u, g, m, fs⟩
      (Reached (faultTail c) fs (TxFaultKnown p H c r m)) := by
  cases c
  · exact recorded_noInputs host heaps h
  · exact recorded_noOutputs host heaps h
  · exact recorded_oversize host heaps h
  · exact recorded_negative host heaps h
  · exact recorded_large host heaps h
  · exact recorded_total host heaps h
  · exact recorded_duplicate host heaps h
  · exact recorded_script host heaps h
  · exact recorded_null host heaps h

/-- The code after the return of the strings. A rejection after the start of the set goes
on with the deletion of the set. -/
def faultDone : TxFault → Word
  | .duplicate | .script | .null => coreAMD64CheckTransactionBase + 1522#64
  | _ => coreAMD64CheckTransactionBase + 1038#64

/-- The rejection is complete. -/
structure TxFaultDone (p : Permissions) (H : Heap (UserData p)) (c : TxFault) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 264#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The result false. -/
  u13 : u 13 = 0#64
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (txDesk c r) 3 m heap
  /-- The state is rejected. -/
  rejected : RejectedState (user p) H (r 6) 1#64 m heap
  /-- Its strings are short. -/
  short : ShortState (r 6) heap

set_option hygiene false in
/-- The return of the strings. The arguments are the offsets of the string object with the
reason and of its short text below the return address, and the offsets of the code between the
two returns and of the last code. -/
macro (name := xTxDrop) "x_tx_drop " o:num s:num h:num t:num : tactic => `(tactic|
  (obtain ⟨u4, df, u3, mark, u0, code, later, x, y, x1, y1, none, now⟩ := known
   have code' := code .checkTransaction
   have ⟨guard, guardFixed, keep, _, _⟩ := host
   have second (fin : Memory) (step : Since H x.blocks [below (r 4 - 264#64)] 0 heap fin) :
       readLE fin (r 4 - 104#64) 8 = r 4 - 88#64 ∧ Since H [] (txDesk c r) 3 m fin ∧
         RejectedState (user p) H (r 6) 1#64 m fin ∧ ShortState (r 6) fin := by
     have left := now.pop (us := [y]) (vs := []) desk step (by simpa [y1] using desk.twoGap)
     refine ⟨?_, (left.pop (us := []) (vs := []) desk (by rw [none]; exact .refl)
       (by simp)).finish⟩
     rcases left.1.shape (x := y) (by simp) with ⟨_, ptr⟩ | ⟨d, cap, some, _⟩
     · rw [y1] at ptr
       rw [ptr]
       x_fact
     · rw [none] at some
       cases some
   have shape := now.1.shape (x := x) (by simp)
   have taken : H.Owned heap (r 4 - 264#64 - 4272#64) 4272 := by
     obtain ⟨_, _, _, _, _, _, texts⟩ := now.1
     exact texts.step.owned desk.stackTaken
   have one : Owned (reads p) (writes p) 8 (r 4 - BitVec.ofNat 64 $o, 32) := at_ ▸ desk.one
   have two : Owned (reads p) (writes p) 8 (r 4 - 104#64, 32) := desk.two
   have stack : Owned (reads p) (writes p) 16 (r 4 - 4536#64, 4272) := by
     have := desk.stack
     rwa [BitVec.sub_sub] at this
   have low : r 4 - faultSlot c + 16#64 = r 4 - BitVec.ofNat 64 $s := by
     rw [at_]
     bv_omega
   rw [reg, low] at mark
   rw [x1, low, at_] at shape
   rcases shape with ⟨none, ptr⟩ | ⟨d, cap, some, ptr, ne, size, small, live⟩
   · obtain ⟨ptrY, step, rejected, short⟩ := second heap (by rw [none]; exact .refl)
     x_run code' $h $t
     x_run code' $h $t
     exact reached ⟨by x_fact, by x_fact, by x_fact, code, later, step, rejected, short⟩
   · x_run code' $h $t
     refine leads_branch (fun yes => absurd (yes.trans (by x_fact)) ne) fun _ => ?_
     x_run code' $h $t
     x_heap (leads_dropBlock (old := heap) (sp := r 4 - 264#64) (x := x) (cap := cap) heaps
       (w4 := by x_fact) (push := by region) (stackTaken := taken) (one := some) (live := live)
       (small := small) (stack := desk.stack)) with q out same keeps step
     rw [show r 4 + 18446744073709551352#64 = r 4 - 264#64 by x_fact] at step
     obtain ⟨ptrY, step, rejected, short⟩ := second out step
     have code' := code .checkTransaction
     x_run code' $t
     exact reached ⟨by x_fact, by x_fact, by x_fact, code, later, step, rejected, short⟩))

set_option maxRecDepth 65536 in
/-- The return of the strings before the function makes the set. -/
theorem droppedEarly (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (at_ : faultSlot c = 136#64) (reg : faultMark c = 5)
    (desk : Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m)
    (known : TxFaultKnown p H c r m u heap) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 975#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 1038#64) fs (TxFaultDone p H c r m)) := by
  x_tx_drop 136 120 1008 1038

set_option maxRecDepth 65536 in
/-- The return of the strings if two inputs are equal. -/
theorem droppedEqual (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (at_ : faultSlot c = 168#64) (reg : faultMark c = 14)
    (desk : Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m)
    (known : TxFaultKnown p H c r m u heap) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1465#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 1522#64) fs (TxFaultDone p H c r m)) := by
  x_tx_drop 168 152 1492 1522

set_option maxRecDepth 65536 in
/-- The return of the strings of the last two rejections. -/
theorem droppedLate (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (at_ : faultSlot c = 136#64) (reg : faultMark c = 5)
    (desk : Desk (user p) H (txDesk c r) (r 4 - 264#64) (r 6) (r 4 - faultSlot c) (r 4 - 104#64) m)
    (known : TxFaultKnown p H c r m u heap) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 2250#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 1522#64) fs (TxFaultDone p H c r m)) := by
  x_tx_drop 136 120 1492 1522

/-- Each rejection comes to the end of the function or to the deletion of the set. -/
theorem txReject (c : TxFault) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) (h : Rejecting p H c r u m) :
    Leads p lib ⟨faultBase c, u, g, m, fs⟩
      (Reached (faultDone c) fs (TxFaultDone p H c r m)) := by
  refine from_there (txRecorded c host heaps h) fun w g fin known => ?_
  cases c
  case duplicate => exact droppedEqual host heaps rfl rfl h.desk known
  case script => exact droppedLate host heaps rfl rfl h.desk known
  case null => exact droppedLate host heaps rfl rfl h.desk known
  all_goals exact droppedEarly host heaps rfl rfl h.desk known

end BtcLean.Impl.ISA.X86.Chain
