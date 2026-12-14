import BtcLean.Impl.ISA.RV64.ExecuteNext
import BtcLean.Impl.ISA.RV64.NextSuccessAccess

/-!
  # RV64 Step access to a live Script token

  A push can spill the tokenizer pointer eight bytes above Step's
  stack pointer. The return link sits below the frame. Both slots
  must miss the script, lookup tables and tokenizer.

  Checked claims:
  * The Step prologue preserves the script view, slice capacity,
    opcode tables, nil error and disabled barrier.
  * The resulting call has the permissions and live fields needed
    for every successful branch of Next.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm g data : Word} {r : Nat → Word} {m out : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

/-- Stack, script and engine layout at the start of a Step call.
The selected opcode can have any width. -/
structure ReadLayout (p : Permissions) (sp vm g data : Word) (bytes : List UInt8) : Prop where
  /-- The linked Step instructions can execute. -/
  method : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size
  /-- The linked Next instructions can execute. -/
  next : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- The Step stores miss its code. -/
  methodAway : DisjointRead sp 296 btcdRV64EngineStepBase btcdRV64EngineStep.size
  /-- The Step stores miss the tokenizer code. -/
  nextAway : DisjointRead sp 296 btcdRV64NextBase btcdRV64Next.size
  /-- The Step frame is readable. -/
  read : Span p.readable sp 296
  /-- The Step frame can receive spills. -/
  write : Span p.writable sp 296
  /-- Stack words are aligned. -/
  aligned : sp.toNat % 8 = 0
  /-- The receiver and embedded tokenizer are readable. -/
  engine : Span p.readable vm 440
  /-- Next may write the tokenizer. -/
  publish : Span p.writable (vm + 176) 88
  /-- The engine fields are aligned. -/
  align : vm.toNat % 8 = 0
  /-- The Step frame and receiver are separate. -/
  apart : DisjointRead sp 296 vm 440
  /-- Each call can read the stack guard. -/
  guard : DataAccess p.readable (g + 16) 8
  /-- The guard is outside the Step stores. -/
  guardAway : DisjointRead sp 296 (g + 16) 8
  /-- Next can save its link. -/
  save : DataAccess p.writable (Next.frame sp) 8
  /-- Next can reload its link. -/
  reload : DataAccess p.readable (Next.frame sp) 8
  /-- Saving the link preserves the tokenizer code. -/
  linkAway : Apart (Next.frame sp) btcdRV64NextBase btcdRV64Next.size
  /-- The tokenizer stores preserve the tokenizer code. -/
  text : DisjointRead (vm + 176) 88 btcdRV64NextBase btcdRV64Next.size
  /-- The barrier test can read the runtime flag. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The runtime flag lies outside the Step frame. -/
  flag : DisjointRead sp 296 btcdRV64Barrier 4
  /-- The tokenizer stores miss the runtime flag. -/
  safe : DisjointRead (vm + 176) 88 btcdRV64Barrier 4
  /-- The script and tables are outside the Step frame. -/
  tables : OutsideTables sp 296 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The tokenizer is disjoint from script bytes and tables. -/
  outside : OutsideTables (vm + 176) 88 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The saved link misses the whole engine, including both counters. -/
  link : Apart (Next.frame sp) vm 440
  /-- The saved link misses the script and lookup tables. -/
  linkTables : OutsideTables (Next.frame sp) 8 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The saved link misses the runtime flag. -/
  linkFlag : Apart (Next.frame sp) btcdRV64Barrier 4
  /-- Every in-range byte selects an accessible opcode record. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

/-- Any eight-byte argument spill inside the Step frame misses
the receiver and all live inputs. -/
theorem ReadLayout.slot (h : ReadLayout p sp vm g data bytes)
    (off : Nat) (fits : off + 8 ≤ 296) :
    StackSlot (sp + word off) (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length :=
  ⟨(h.apart.field 176 88 (by decide)).storeField off 8 fits,
    h.tables.field off 8 fits, h.flag.storeField off 8 fits⟩

/-- The three Step stores leave the token input unchanged. -/
theorem ReadLayout.input (h : ReadLayout p sp vm g data bytes)
    (input : Input m (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) :
    Input (stepStores m sp vm) (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap := by
  have link := input.spill (h.slot 0 (by decide)) (btcdRV64ExecuteLoopBase + 40)
  have recv := link.spill (h.slot 264 (by decide)) vm
  exact recv.spill (h.slot 248 (by decide)) (vm + 176)

/-- The push path spills the receiver into the second word of
the calling Step frame. -/
theorem readSpill (sp : Word) : Next.frame sp + 112 = sp + 8 := by
  rw [Next.frame, BitVec.add_assoc]
  rfl

/-- The real call into Next supplies all checks for an ordinary
token, direct push or length-prefixed push. -/
theorem ReadLayout.access (h : ReadLayout p sp vm g data bytes)
    (entry : ToNext m sp vm g ⟨btcdRV64NextBase, r, stepStores m sp vm⟩)
    (code : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat)
    (input : Input m (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (inside : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r (stepStores m sp vm) data bytes pos cap inside := by
  obtain ⟨_, link, top, tok, thread, _⟩ := entry
  dsimp only at link top tok thread
  have frame := stepStores_framed m sp vm
  refine ⟨bound, fits, limit, ?_, h.lookup pos inside, ?_, ?_, h.barrier,
    frame.mapped h.nextAway code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h.next, ?_, ?_, ?_, ?_, ?_⟩
    · rw [thread]
      exact h.guard
    · rw [top]
      exact h.save
    · rw [top]
      exact h.reload
    · rw [tok]
      exact h.engine.field 176 88 (by decide)
    rw [tok]
    exact (Spend.rvSlot (n := 8) h.engine h.align (by decide) (by decide) (by decide)).1
  · rw [tok]
    exact h.publish
  · rw [top, readSpill]
    exact Spend.rvSlot h.write h.aligned (by decide) (by decide) (by decide)
  · rw [top, thread, frame _ _ h.guardAway]
    exact room
  · rw [link]
    decide +kernel
  · rw [tok]
    exact h.input input
  · rw [top, tok]
    exact ⟨h.link.field 176 88 (by decide), h.linkTables, h.linkFlag⟩
  · rw [top, tok, readSpill]
    exact h.slot 8 (by decide)
  · rw [tok]
    exact h.outside
  · rw [tok]
    exact h.safe
  · rw [top]
    exact h.linkAway
  rw [tok]
  exact h.text

end BtcLean.Impl.ISA.RV64.Execute
