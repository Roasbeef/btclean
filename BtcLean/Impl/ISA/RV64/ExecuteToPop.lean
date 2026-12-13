import BtcLean.Impl.ISA.RV64.ExecutePop

/-!
  # The final RV64 condition call reaches PopBool

  The 48-byte final condition frame lies inside the old Step
  frame. Its only store before the pop is the saved loop link.

  Checked claims:
  * The previous stack bound and permissions suffice for the
    final check and both nested calls.
  * The final condition call on a plain one-item stack reaches
    PopBool with the main stack header address and linked return address.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {pk : List UInt8}

/-- The three linked methods needed to observe the final stack item. -/
structure CheckImages (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The final script condition check. -/
  check : Loaded live old m btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition
    (TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
  /-- The stack Boolean conversion. -/
  pop : Loaded live old m btcdRV64PopBoolBase btcdRV64PopBool
    (TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
  /-- The indexed stack removal method. -/
  nip : Loaded live old m btcdRV64NipNBase btcdRV64NipN
    (TextAccess p btcdRV64NipNBase btcdRV64NipN.size)

/-- The index removal and PopBool frames fit below the condition
frame without wrapping. The two guard comparisons follow from the
earlier Step bound. -/
theorem popRoom {allow : Word → Prop} {guard : Word}
    (frame : Span allow sp 296) (room : guard.toNat < sp.toNat) :
    (sp + 48).toNat + 160 < 2 ^ 64 ∧ guard.toNat < (sp + 48 + 128).toNat ∧
      guard.toNat < (sp + 208 + 48).toNat := by
  have fit := frame.1
  rw [BitVec.add_assoc sp 48, BitVec.add_assoc sp 208]
  change (sp + 48).toNat + 160 < 2 ^ 64 ∧ guard.toNat < (sp + 176).toNat ∧
    guard.toNat < (sp + 256).toNat
  simp only [BitVec.toNat_add, BitVec.reduceToNat, BitVec.ofNat_eq_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Saving the loop link is the only write before PopBool. -/
def beforePop (m : Memory) (sp : Word) : Memory :=
  storeLE 8 m ((sp + 208) + 0#64) (btcdRV64ExecuteLoopBase + 60)

/-- The saved link belongs to the former Step frame. -/
theorem beforePop_framed (m : Memory) (sp : Word) : Framed m (beforePop m sp) sp 296 := by
  unfold beforePop
  rw [BitVec.add_assoc]
  exact Framed.write (by decide) (fun _ _ _ => rfl)

/-- At PopBool entry x10 addresses the engine's main stack header.
The machine stack pointer x2 is 208 bytes above the Step frame base.
The only memory change is the saved loop link. -/
def AtPop (m : Memory) (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64CheckErrorConditionBase + 282 ∧
  t.regs 2 = sp + 208 ∧ t.regs 27 = g ∧ t.regs 10 = vm + 288 ∧
  t.mem = beforePop m sp

/-- The linked check on a completed, plain script calls PopBool on
the main stack. It does not inspect the contents of the item here. -/
theorem toPop (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead sp 296 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 256) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (ptr : r 10 = vm) (last : r 11 = 1)
    (ret : r 1 = btcdRV64ExecuteLoopBase + 60)
    (plain : Plain m vm 2) (one : readLE m (vm + 296) 8 = 1) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩ (AtPop m sp vm (r 27)) := by
  have fit := (popRoom write room).2.2
  have access := Spend.rvSlot (off := 208) (n := 8) write aligned
    (by decide) (by decide) (by decide)
  obtain ⟨⟨pc, a, out⟩, entry, state, top, g, addr, finalArg, mem⟩ :=
    conditionEntry (sp := sp + 208) mapped ex (safe.storeField 208 48 (by decide))
      (write.field 208 48 (by decide)) access.1
      (by rw [BitVec.add_assoc]; exact stack) guard fit
  dsimp only at state top g addr finalArg mem
  rw [ret] at mem
  subst pc out
  have image := (beforePop_framed m sp).mapped safe mapped
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :=
    beforePop_framed m sp (vm + off) n (by simpa using apart.field off.toNat n fits)
  have fields : Plain (beforePop m sp) vm 2 := by
    simp (disch := decide) only [Plain, keep]
    exact plain
  have depth := (keep 296 8 (by decide)).trans one
  obtain ⟨⟨pc, b, out⟩, run, ready, rsp, tg, receiver, _, done, same⟩ :=
    conditionPlain image ex read align (addr.trans ptr) (finalArg.trans last) fields
  dsimp only at ready rsp tg receiver done same
  subst pc out
  obtain ⟨⟨pc, c, out⟩, test, dest, sp', g', arg, same⟩ :=
    cleanOne image ex read align receiver done depth
  dsimp only at dest sp' g' arg same
  subst pc out
  obtain ⟨u, call, target, link, stack', thread, stackPtr, mem⟩ :=
    checkPop image ex read align arg depth
  exact ⟨u, entry.trans (run.trans (test.trans call)), target, link,
    stack'.trans (sp'.trans (rsp.trans top)), thread.trans (g'.trans (tg.trans g)), stackPtr, mem⟩

end BtcLean.Impl.ISA.RV64.Execute
