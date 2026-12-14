import BtcLean.Impl.ISA.RV64.ExecutePopPayload
import BtcLean.Impl.ISA.RV64.ExecuteObserve

/-!
  # Returning the payload Boolean to CheckErrorCondition

  The condition frame and its two nested callees fit inside the
  earlier Step frame. The stack item and script bytes lie outside
  the frame and the depth store.

  Checked claims:
  * The checked PopBool return reaches CheckErrorCondition with
    a nil error, the original goroutine and the Script Boolean.
  * Both Boolean values leave the same stores to the caller links
    and the main stack depth.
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
  {bytes : List UInt8} {i n : Nat}

variable {buf capacity : Word}

/-- The two nested calls have returned the represented Boolean
and a nil error to the linked final check. -/
def PoppedPayload (m : Memory) (sp vm g : Word) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = sp + 208 ∧
  t.regs 27 = g ∧ t.regs 10 = (if Script.castToBool bytes then 1 else 0) ∧
  t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.mem = falseMemory m sp vm

/-- PopBool returns the Boolean of the sole slice to the linked
condition check after popping the item at index zero. -/
theorem AtPop.payload (req : AtPop m sp vm g t)
    (pop : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 296 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 296 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 296) (read : Span p.readable sp 296)
    (aligned : sp.toNat % 8 = 0) (guard : DataAccess p.readable (g + 16) 8)
    (clear : DisjointRead sp 296 (g + 16) 8) (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (engine : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (update : Span p.writable vm 440)
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (slot : DisjointRead sp 296 main 24)
    (head : SliceAt m (vm + 288) main 1 1003)
    (slice : SliceAt m main buf (word bytes.length) capacity)
    (access : Span p.readable buf bytes.length)
    (stack : DisjointRead sp 296 buf bytes.length)
    (outside : DisjointRead vm 440 buf bytes.length)
    (limit : bytes.length < 2 ^ 63)
    (view : ∀ j (hj : j < bytes.length), m (buf + word j) = bytes[j].toBitVec) :
    Returns p t (PoppedPayload m sp vm g bytes) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, dest, top, thread, ptr, same⟩ := req
  dsimp only at addr dest top thread ptr same
  subst pc out
  have stored := beforePop_framed m sp
  have rsp := Spend.rvSlot (off := 48) (n := 8) read aligned (by decide) (by decide) (by decide)
  have hdr := Spend.rvSlot (off := 288) (n := 8) engine align (by decide) (by decide) (by decide)
  have field (off : Word) (fits : off.toNat + 8 ≤ 24) :=
    stored (main + off) 8 (by simpa using slot.field off.toNat 8 fits)
  have elem : SliceAt (beforePop m sp) main buf (word bytes.length) capacity := by
    simp (disch := decide) only [SliceAt, field]
    exact slice
  have firstPtr : readLE (beforePop m sp) (vm + 288) 8 = main :=
    (stored _ _ (apart.field 288 8 (by decide))).trans (by simpa using head.1)
  have depth : readLE (beforePop m sp) (vm + 288 + 8) 8 = 1 := by
    have preserved := stored _ _ (apart.field 296 8 (by decide))
    rw [BitVec.add_assoc]
    exact preserved.trans (by simpa [BitVec.add_assoc] using head.2.1)
  have depthAccess : DataAccess p.writable (vm + 288 + 8) 8 := by
    rw [BitVec.add_assoc]
    exact Spend.rvSlot update align (by decide) (by decide) (by decide)
  have space := popRoom read room
  have current (j : Nat) (hj : j < bytes.length) :
      beforePop m sp (buf + word j) = bytes[j].toBitVec := (stored.byte stack hj).trans (view j hj)
  obtain ⟨before, u, path, ret, last, back, rsp', tg, mem, value, ok, err⟩ :=
    popPayload (r := rs) (sp := sp + 48) (stored.mapped safe pop) ex
      (safe.storeField 48 160 (by decide)) (stored.mapped nipSafe nip) nipEx
      (nipSafe.storeField 48 160 (by decide)) (write.field 48 160 (by decide))
      (read.field 48 160 (by decide)) rsp.1 (by rw [BitVec.add_assoc]; exact top) space.1
      (by rw [thread]; exact guard) (by rw [thread]; exact clear.storeField 48 160 (by decide))
      (by rw [thread, stored _ _ clear]; exact space.2.1) (engine.field 288 24 (by decide))
      hdr.1 depthAccess data first ((apart.field 288 24 (by decide)).storeField 48 160 (by decide))
      (slot.storeField 48 160 (by decide)) ptr firstPtr depth elem access limit
      (stack.storeField 48 160 (by decide))
      (by rw [BitVec.add_assoc]; exact outside.storeField 296 8 (by decide)) current
      (by rw [dest]; decide)
  rw [dest] at mem
  exact ⟨before, u, path, ret, last, back.trans dest, rsp'.trans top, tg.trans thread,
    value, ok, err, mem⟩

end BtcLean.Impl.ISA.RV64.Execute
