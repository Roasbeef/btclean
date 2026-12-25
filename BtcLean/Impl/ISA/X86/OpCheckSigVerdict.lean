import BtcLean.Impl.ISA.X86.ExecuteKeyOutcome
import BtcLean.Impl.ISA.X86.OpCheckSigCallers
import BtcLean.Impl.ISA.X86.OpCheckSigOpcode

/-!
  # The dispatcher finds the answer of the x86-64 CHECKSIG opcode

  Checked claims:
  * A true or false answer is the top item of the main stack.
  * After a failed rule the error value holds the code and the message of the
    broken DER rule.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (CheckSigReturned DerError TopItem verdictItem)
open BtcLean.Impl.ISA.X86.NewEngine (child)

variable {p : Permissions} {H : GoHeap} {live : Word → Prop} {old fs vm pair main slot : Word}
  {m heap : Memory} {d depth cost : Nat} {bit : Bool} {flags : Script.Flags} {sig : List UInt8}
  {answer : Except Script.ScriptError Bool} {s t : State}

/-- The pushed item can be read. It lies outside the engine and the frames of
the loop. -/
theorem Pushed.top (h : Pushed p H bit slot m heap) (user : Canonical p)
    (around : Shared H depth live old vm pair main m) :
    ∃ buf cap, RV64.NewEngine.SliceAt heap slot buf (word (verdictItem bit).length) cap ∧
      TopItem p (fun _ => True) old vm buf (verdictItem bit) heap := by
  cases bit with
  | false =>
    refine ⟨0, 0, h, ?_⟩
    exact {
      bytes := fun j hj => absurd hj (Nat.not_lt_zero j)
      small := Nat.zero_le _
      read := ⟨by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      stack := fun i hi => absurd hi (Nat.not_lt_zero i)
      engine := fun i hi => absurd hi (Nat.not_lt_zero i)
      held := ⟨by decide, fun _ _ => trivial⟩ }
  | true =>
    obtain ⟨ptr, header, new, stored⟩ := h
    refine ⟨ptr, 1, header, ?_⟩
    exact {
      bytes := stored
      small := by decide
      read := user.read new.read
      stack := (GoHeap.free_apart new.free around.frames).flip
      engine := (GoHeap.free_apart new.free (around.engine.mono fun _ x => x.safe.live)).flip
      held := ⟨new.read.1, fun _ _ => trivial⟩ }

/-- The dispatcher gets the control back with the answer of the opcode. -/
theorem returned_done (user : Canonical p) (around : Shared H depth live old vm pair main s.mem)
    (held : StackArea.Held p H (area old depth)) (objects : Separate live old vm pair main)
    (room : d < 1003) (sp : s.regs 4 = child old - 72)
    (link : readLE s.mem (s.regs 4) 8 = btcdAMD64DispatchOpcodeBase + 2543)
    (header : RV64.NewEngine.SliceAt s.mem (vm + 288) main (word (d + 2)) (word 1003))
    (segment : t.fsBase = fs)
    (back : Back s t) (done : Returned p H vm main d flags sig answer s t)
    (effect : GoEffect p writerAssert H (child old - 72) (late old vm main d) cost s.mem t.mem) :
    CheckSigReturned p live old fs vm main (s.regs 14) d flags sig answer s.mem t := by
  unfold Back at back
  rw [link, sp] at back
  refine ⟨back.pc, back.stack.trans ?_, back.thread, segment, back.low, back.high,
    around.callers held objects effect room, ?_⟩
  · rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have engine := around.engine_late held objects effect room
  cases answer with
  | error _ =>
    obtain ⟨failure, fault, outcome, -⟩ := done
    exact ⟨outcome.1, failure, fault, outcome.2.2.2⟩
  | ok bit =>
    obtain ⟨nil, -, count, pushed⟩ := done
    refine ⟨nil, ?_, pushed.top user around⟩
    simp only [RV64.NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at header ⊢
    exact ⟨(engine 288 8 (by decide)).trans header.1, count,
      (engine 304 8 (by decide)).trans header.2.2⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
