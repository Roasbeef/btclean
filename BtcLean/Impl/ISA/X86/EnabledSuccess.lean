import BtcLean.Impl.ISA.X86.PushResult
import BtcLean.Impl.ISA.X86.EnabledOne

/-!
  # Successful x86-64 reads with the Go barrier enabled

  Checked claims:
  * Every successful Token.read determines a linked path from
    Next entry to return, with the payload, suffix and protected
    caller reads preserved under the stated reservation contracts.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- The selected opcode needs a single three-word reservation or two
two-word reservations. The payload bounds select the relevant sites. -/
def Reservations (respond : State → Option State) (guard : Word → Prop)
    (r : Nat → Word) (m : Memory) (fs data : Word) (op : UInt8) (pos size cap : Nat) : Prop :=
  (Btcd.RiscV.OpcodeTable.width op = 1 →
    ∃ saved machine p start limit,
      Available true respond guard saved machine p start limit (bumped r m pos)
        (frame (r 4)) (r 14) (btcdAMD64NextBase + 133) fs) ∧
  (1 ≤ op.toNat → op.toNat ≤ 75 → op.toNat ≤ size - (pos + 1) →
    PushBarrier respond guard r m fs false op (pos + 1) op.toNat cap) ∧
  ∀ k, Prefix op k → pos + 1 + k + payloadLen m data pos k ≤ size →
    PushBarrier respond guard r m fs true op (pos + 1 + k) (payloadLen m data pos k) cap

variable {respond : State → Option State} {guard : Word → Prop}
  {token : Token} {rest : List UInt8}

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : LiveCursor m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (extra : Apart (frame (r 4) + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordCode : Apart (frame (r 4) + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (zeroL : r 46 = 0) (zeroH : r 47 = 0)
    (live : PushFrame guard (r 4) (r 0) data bytes.length)
    (service : Reservations respond guard r m fs data bytes[pos] pos bytes.length cap)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))

include r f m fs data bytes pos cap lt bound fits limit mapped stack ret input link spill
  safe flag code text extra recordSlot recordCode zeroL zeroH live service parsed

/-- Each successful read also leaves the processor's buffer in range
when the caller protects the pointer chain. -/
theorem returns_of_read_enabled_cursor :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      (t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
       t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
       Kept guard r m t.mem ∧
       Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
         btcdAMD64Barrier bytes pos cap token rest) ∧
      CursorAfter (StableWord guard r) m t.mem (r 14)) := by
  rcases success_cases input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · obtain ⟨saved, machine, p, start, stop, ready⟩ :=
      service.1 one
    have run := returns_one_capacity r f m fs data bytes pos lt bound mapped stack
      code link.1 input.view input.live link.2.1 safe text input.clear flag link.2.2
      input.enabled zeroL zeroH ret live.input live.image live.back live.link ready one
    apply WithCalls.map run
    rintro t ⟨pc, rsp, bp, g, seg, l, h, ok, logged, keep, capacity, out⟩
    have inRange : CursorAfter (StableWord guard r) m t.mem (r 14) := by
      apply (ready.cursor (out := t.mem) |>.2 logged.1).prepend
      rintro a ⟨span, obj, slot, _⟩
      refine ⟨span, ?_⟩
      exact ((obj.storeField 28 4 (by decide)).read_store _ _).trans
        (read_advanced slot (obj.storeField 32 4 (by decide)) m _ _)
    refine ⟨⟨pc, rsp, bp, g, seg, l.trans zeroL.symm, h.trans zeroH.symm, ok, ?_, ?_⟩, inRange⟩
    · exact fun a n span obj slot _ _ => keep a n span slot obj
    · apply emitted_one lt parsed (capacity.trans input.capacity) _ out
      rw [keep _ _ live.flag link.2.2 flag]
      exact input.enabled
  · exact returns_direct_enabled_cursor r f m fs data bytes pos cap lt bound fits limit
      mapped stack ret input link spill safe flag code text extra lo small full
      zeroL zeroH live (service.2.1 lo small full) parsed
  · exact returns_prefixed_enabled_cursor r f m fs data bytes pos cap k lt bound fits limit
      mapped stack ret input link spill safe flag code text extra recordSlot recordCode
      pref full zeroL zeroH live (service.2.2 k pref full) parsed

/-- Any successful read returns true, publishes the exact token, advances
to the remaining script and preserves protected disjoint reads. -/
theorem returns_of_read_enabled :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Kept guard r m t.mem ∧
      Emitted m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest) := by
  apply WithCalls.map (returns_of_read_enabled_cursor r f m fs data bytes pos cap lt bound
    fits limit mapped stack ret input link spill safe flag code text extra recordSlot
    recordCode zeroL zeroH live service parsed)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next
