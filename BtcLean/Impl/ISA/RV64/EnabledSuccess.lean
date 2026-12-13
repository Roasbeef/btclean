import BtcLean.Impl.ISA.RV64.PushResult
import BtcLean.Impl.ISA.RV64.EnabledOne

/-!
  # Successful RV64 reads with the Go barrier enabled

  Checked claims:
  * Every successful Token.read determines a linked path from
    Next entry to return, with the payload, suffix and protected
    caller reads preserved under the stated reservation contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- The selected opcode needs a single three-word reservation or two
two-word reservations. The payload bounds select the relevant sites. -/
def Reservations (respond : State → Option State) (guard : Word → Prop)
    (r : Nat → Word) (m : Memory) (data : Word) (op : UInt8) (pos size cap : Nat) : Prop :=
  (Btcd.RiscV.OpcodeTable.width op = 1 →
    ∃ saved machine p start limit,
      Text.Mapped btcdRV64GCWriteBarrier3TrampolineBase
        btcdRV64GCWriteBarrier3Trampoline m ∧
      Apart (frame (r 2)) btcdRV64GCWriteBarrier3TrampolineBase
        btcdRV64GCWriteBarrier3Trampoline.size ∧
      DisjointRead (r 10) 88 btcdRV64GCWriteBarrier3TrampolineBase
        btcdRV64GCWriteBarrier3Trampoline.size ∧
      Available true respond guard saved machine p start limit (bumped r m pos)
        (frame (r 2)) (r 27) (btcdRV64NextBase + 158)) ∧
  (1 ≤ op.toNat → op.toNat ≤ 75 → op.toNat ≤ size - (pos + 1) →
    PushBarrier respond guard r m false op (pos + 1) op.toNat cap) ∧
  ∀ k, Prefix op k → pos + 1 + k + payloadLen m data pos k ≤ size →
    PushBarrier respond guard r m true op (pos + 1 + k) (payloadLen m data pos k) cap

variable {respond : State → Option State} {guard : Word → Prop}
  {token : Token} {rest : List UInt8}

section

variable (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : LiveCursor m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (extra : Apart (frame (r 2) + 112) btcdRV64NextBase btcdRV64Next.size)
    (live : PushFrame guard (r 2) (r 10) data bytes.length)
    (service : Reservations respond guard r m data bytes[pos] pos bytes.length cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r m data bytes pos cap lt bound fits limit mapped stack aligned input link spill safe
  flag code text extra live service parsed

/-- Each successful read also leaves the processor's buffer in range
when the caller protects the pointer chain. -/
theorem returns_of_read_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      (t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
         btcdRV64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 27)) := by
  rcases success_cases input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · obtain ⟨saved, machine, p, start, stop, jump, apart, trampoline, ready⟩ :=
      service.1 one
    have run := returns_one_capacity r m data bytes pos lt bound mapped stack
      code link.1 aligned input.view input.live link.2.1 safe text input.clear flag link.2.2
      input.enabled live.input live.image live.back jump apart trampoline ready one
    apply WithCalls.map run
    rintro t ⟨pc, ra, rsp, g, ok, logged, keep, capacity, out⟩
    have inRange : CursorAfter (StableWord guard r) m t.mem (r 27) := by
      apply (ready.cursor (out := t.mem) |>.2 logged.1).prepend
      rintro a ⟨span, obj, slot, _⟩
      refine ⟨span, ?_⟩
      exact ((obj.storeField 28 4 (by decide)).read_store _ _).trans
        (read_advanced slot (obj.storeField 32 4 (by decide)) m _ _)
    refine ⟨⟨pc, ra, rsp, g, ok, ?_, ?_⟩, inRange⟩
    · exact fun a n span obj slot _ => keep a n span slot obj
    · apply emitted_one lt parsed (capacity.trans input.capacity) _ out
      rw [keep _ _ live.flag link.2.2 flag]
      exact input.enabled
  · exact returns_direct_enabled_cursor r m data bytes pos cap lt bound fits limit
      mapped stack aligned input link spill safe flag code text extra lo small full
      live (service.2.1 lo small full) parsed
  · exact returns_prefixed_enabled_cursor r m data bytes pos cap k lt bound fits limit
      mapped stack aligned input link spill safe flag code text extra
      pref full live (service.2.2 k pref full) parsed

/-- Any successful read returns true, publishes the exact token, advances
to the remaining script and preserves protected disjoint reads. -/
theorem returns_of_read_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_of_read_enabled_cursor r m data bytes pos cap lt bound fits
    limit mapped stack aligned input link spill safe flag code text extra live service parsed)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next
