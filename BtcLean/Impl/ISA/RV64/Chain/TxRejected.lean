import BtcLean.Impl.ISA.RV64.Chain.TxRejectInput
import BtcLean.Impl.ISA.RV64.Chain.TxRejectSize
import BtcLean.Impl.ISA.RV64.Chain.TxRejectValue

/-!
  # The rejections of a transaction in Core on RV64

  Checked claims:
  * `txRecorded`: every rejection records the code `TX_CONSENSUS` in the state.
  * `txReject`: it then returns the blocks of its strings.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {cell : Word}

/-- Every rejection builds the strings and records them in the state. -/
theorem txRecorded (c : TxFault) (h : Rejecting p lib H cell c r u m) :
    Leads p lib ⟨c.base, u, m⟩ (Reached c.tail (TxFaultKnown p lib H cell c r m)) := by
  cases c
  · exact recorded_noInputs h
  · exact recorded_noOutputs h
  · exact recorded_oversize h
  · exact recorded_negative h
  · exact recorded_large h
  · exact recorded_total h
  · exact recorded_duplicate h
  · exact recorded_script h
  · exact recorded_null h

/-- The code after the return of the strings. A rejection after the start of the set goes
on with the deletion of the set. -/
def TxFault.done : TxFault → Word
  | .duplicate | .script | .null => coreRV64CheckTransactionBase + 944#64
  | _ => coreRV64CheckTransactionBase + 574#64

/-- The rejection is complete. -/
structure TxFaultDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : TxFault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers of the function. -/
  regs : TxRegs cell r u
  /-- The result false. -/
  u20 : u 20 = 0#64
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (txDesk c r) 3 m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 11) 1#64 m heap
  /-- Its strings are short. -/
  short : ShortState (r 11) heap

set_option hygiene false in
/-- The return of the strings. The arguments are the offset of the short text of the reason,
and the offsets of the code between the two returns and of the last code. -/
macro "tx_drop " s:num h:num t:num : tactic => `(tactic|
  (obtain ⟨⟨u2, u18, u19, kept⟩, u8, mark, u10, host, code, later, short, x, y, x1, y1,
     none, now⟩ := known
   have code' := code .checkTransaction
   have host' := host
   obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
   have one := desk.one
   have two := desk.two
   have half := now.pop (us := []) desk (Texts.nothing none _) (by
     simpa [x1] using desk.oneGap)
   have after (fin : Memory) (step : Since H x.blocks [below (r 2 - 272#64)] 0 heap fin) :=
     And.intro (half.pop (us := []) desk step (by simp)).finish
       (half.short (us := []) desk step short)
   have stack := desk.stack
   rw [show r 2 - 272#64 - 4272#64 = r 2 - 4544#64 by rw [BitVec.sub_sub]; rfl] at stack
   have ptrY : readLE heap (r 2 - 120#64) 8 = r 2 - 104#64 := by
     rcases now.shape (x := y) (by simp) with ⟨_, ptr⟩ | ⟨d, cap, some, _⟩
     · rw [y1] at ptr
       rw [ptr]
       rv_fact
     · rw [none] at some
       cases some
   have low : r 2 - c.slot + 16#64 = r 2 - BitVec.ofNat 64 $s := by
     rw [at_]
     bv_omega
   rcases now.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, some, ptr, ne, size, small, live⟩
   all_goals
     rw [x1] at ptr
     rw [reg, low] at mark
   · rw [low] at ptr
     rw [at_] at ptr one
     rv_run code' $h $t
     rv_run code' $h $t
     obtain ⟨⟨step, rejected⟩, short⟩ := after _ (Texts.nothing none _)
     refine .done ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact,
       host, code, later, step, rejected, short⟩
   · rw [x1, low] at ne size
     rw [at_] at ptr one
     rv_run code' $h $t
     rv_run code' $h $t
     refine leads_branch (fun yes => (ne (yes.trans (by rv_fact))).elim) fun _ => ?_
     rv_run code' $t
     rv_heap (Texts.delete (sp := r 2 - 272#64) (x := x) some live small heaps desk.stack)
       with q out same keeps step
     obtain ⟨⟨step, rejected⟩, short⟩ := after _ step
     first
       | refine .done ⟨rfl, ?_⟩
       | (rv_run code' $t
          refine .done ⟨rfl, ?_⟩)
     exact ⟨⟨by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact,
       by assumption, by assumption, by assumption, step, rejected, short⟩))

set_option maxRecDepth 65536 in
/-- The return of the strings before the function makes the set. -/
theorem droppedEarly {c : TxFault} (heaps : lib.Covers (heapLibrary H)) (at_ : c.slot = 152#64)
    (reg : c.mark = 9)
    (desk : Desk p H (txDesk c r) (r 2 - 272#64) (r 11) (r 2 - c.slot) (r 2 - 120#64) m)
    (known : TxFaultKnown p lib H cell c r m u heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 534#64, u, heap⟩
      (Reached (coreRV64CheckTransactionBase + 574#64) (TxFaultDone p lib H cell c r m)) := by
  tx_drop 136 556 574

set_option maxRecDepth 65536 in
/-- The return of the strings if two inputs are equal. -/
theorem droppedEqual {c : TxFault} (heaps : lib.Covers (heapLibrary H)) (at_ : c.slot = 184#64)
    (reg : c.mark = 21)
    (desk : Desk p H (txDesk c r) (r 2 - 272#64) (r 11) (r 2 - c.slot) (r 2 - 120#64) m)
    (known : TxFaultKnown p lib H cell c r m u heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 904#64, u, heap⟩
      (Reached (coreRV64CheckTransactionBase + 944#64) (TxFaultDone p lib H cell c r m)) := by
  tx_drop 168 926 944

set_option maxRecDepth 65536 in
/-- The return of the strings of the last two rejections. -/
theorem droppedLate {c : TxFault} (heaps : lib.Covers (heapLibrary H)) (at_ : c.slot = 152#64)
    (reg : c.mark = 9)
    (desk : Desk p H (txDesk c r) (r 2 - 272#64) (r 11) (r 2 - c.slot) (r 2 - 120#64) m)
    (known : TxFaultKnown p lib H cell c r m u heap) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 1358#64, u, heap⟩
      (Reached (coreRV64CheckTransactionBase + 944#64) (TxFaultDone p lib H cell c r m)) := by
  tx_drop 136 1380 944

/-- Each rejection comes to the end of the function or to the deletion of the set. -/
theorem txReject (c : TxFault) (h : Rejecting p lib H cell c r u m) :
    Leads p lib ⟨c.base, u, m⟩ (Reached c.done (TxFaultDone p lib H cell c r m)) := by
  refine (txRecorded c h).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, known⟩
  dsimp only at pc known
  subst pc
  cases c
  case duplicate => exact droppedEqual h.heaps rfl rfl h.desk known
  case script => exact droppedLate h.heaps rfl rfl h.desk known
  case null => exact droppedLate h.heaps rfl rfl h.desk known
  all_goals exact droppedEarly h.heaps rfl rfl h.desk known

end BtcLean.Impl.ISA.RV64.Chain
