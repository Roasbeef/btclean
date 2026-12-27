import BtcLean.Impl.ISA.RV64.ExecutePopStack

/-!
  # Calling PopBool on a nonempty RV64 stack.

  CLEANSTACK is disabled in the constructor. The remaining
  check distinguishes an empty main stack from a positive one.

  Checked claims:
  * With the bit off, any positive stack depth through 1,000
    reaches PopBool on the original main stack.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {buf value size : Word}

/-- A clear CLEANSTACK bit skips the singleton requirement. -/
theorem cleanDisabled
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (last : r 6 = 1) (nil : r 5 = 0)
    (off : readLE m (vm + 0) 4 &&& 32 = 0) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 166, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 264 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, last]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 4) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [show vm + 0 = vm from BitVec.add_zero vm] at off
  rw [off, nil]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl⟩

/-- The linked condition check calls PopBool when the main
stack has a positive depth through 1,000. -/
theorem checkPopTop (bound : d + 1 < 2 ^ 31)
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (one : readLE m (vm + 296) 8 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 264, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64CheckErrorConditionBase + 282 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, one]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [extend_small (by omega), word_signed (by omega),
    ite_eq_right (by change ¬decide ((↑(d + 1) : Int) ≤ 0) = true; simp)]
  rv_block mapped
  rw [ptr]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The final condition check reaches PopBool after the script
pair completes with no witness program and CLEANSTACK off. -/
theorem toPopTop (bound : d + 1 < 2 ^ 31)
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead sp 296 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 256) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (ptr : r 10 = vm) (last : r 11 = 1)
    (ret : r 1 = btcdRV64ExecuteLoopBase + 60)
    (plain : Plain m vm 2) (off : readLE m (vm + 0) 4 &&& 32 = 0)
    (one : readLE m (vm + 296) 8 = word (d + 1)) :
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
  obtain ⟨⟨pc, b, out⟩, run, ready, rsp, tg, receiver, nil, done, same⟩ :=
    conditionPlain image ex read align (addr.trans ptr) (finalArg.trans last) fields
  dsimp only at ready rsp tg receiver done same
  subst pc out
  obtain ⟨⟨pc, c, out⟩, test, dest, sp', g', arg, same⟩ :=
    cleanDisabled image ex read align receiver done nil (by rw [keep _ _ (by decide), off])
  dsimp only at dest sp' g' arg same
  subst pc out
  obtain ⟨u, call, target, link, stack', thread, stackPtr, mem⟩ :=
    checkPopTop bound image ex read align arg depth
  exact ⟨u, entry.trans (run.trans (test.trans call)), target, link,
    stack'.trans (sp'.trans (rsp.trans top)), thread.trans (g'.trans (tg.trans g)), stackPtr, mem⟩

end BtcLean.Impl.ISA.RV64.Execute
