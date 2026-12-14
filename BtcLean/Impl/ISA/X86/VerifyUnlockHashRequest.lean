import BtcLean.Impl.ISA.X86.VerifyUnlockHash
import BtcLean.Impl.ISA.X86.EvalHashFrame

/-!
  # The linked x86-64 P2PKH allocation request

  The reader and both OP_DUP transfers preserve the allocator
  text. The hash handler clears a new vector and keeps the entire
  stack alive up to the pushed allocation link.

  Checked claims:
  * The caller and its active frames supply the linked allocator.
  * The signature, both key buffers and locking suffix survive
    to the 20-byte request.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages

variable {old : Word} {call : State}

/-- The allocator stays mapped and executable through the same
locking call, OP_DUP and the second reader dispatch. -/
theorem CopiedKey.allocator
    (copy : CopiedKey p live response bias move sp low fs canary data stop r m
      tail signature key old ptr address array fresh v t)
    (trace : CheckedTrace p t u) :
    Mapped (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew u.mem := by
  obtain ⟨s, lock, run, _, _, kept, _⟩ := copy
  have env := lock.inputs.copy
  have before := Eval.preserve run env.alloc.mapped env.entry
  have here : Mapped (bias + coreAMD64EvalScriptBase + 1094 + -0x677e6 + 0x33d460)
      coreAMD64OperatorNew t.mem := by
    intro i hi
    exact (kept.byte (env.alloc.span.mono fun _ h => .inl h)
      (Eval.Payload.textAway env.write env.entry)
      ((Eval.Payload.textAway lock.program.write env.entry).storeField 736 24 (by decide))
      (Eval.Payload.textAway env.output.2.2.1 env.entry) hi).trans (before i hi)
  have endAt := Eval.preserve trace here env.entry
  rw [Eval.Copy.copyLocation, BitVec.add_assoc] at endAt
  exact endAt

/-- The actual linked request retains the complete stack and the
unread locking script while pushing the +2675 return address. -/
theorem HashEntry.request
    (entry : HashEntry p live bias sp low fs canary data stop r m
      tail signature key old ptr address array fresh v t u)
    (copy : CopiedKey p live response bias move sp low fs canary data stop r m
      (169 :: tail) signature key old ptr address array fresh v t)
    (trace : CheckedTrace p t u) :
    ∃ call, Eval.Hash.Requested p bias sp fs array u call ∧
      MainStack p live call.mem sp array 4 [(ptr, signature), (address, key), (fresh, key)] ∧
      ScriptRange call.mem (data + 2) stop tail := by
  obtain ⟨s, lock, _, entered, stack, view⟩ := entry
  have env := lock.inputs
  have depth := env.copy.depth
  obtain ⟨call, req⟩ := entered.call env.copy lock.program.aligned
    (by rw [lock.call.2.2.2.2.2.1]; exact stack.header) (copy.allocator trace)
  have link : Span live (sp - 8) 8 := by
    rw [Eval.Payload.linkAt depth]
    exact env.copy.frame.field 112 8 (by decide)
  have area := env.reserved.frame.field 960 24 (by decide)
  refine ⟨call, req, stack.after (stack.header.after ?_) ?_, view.after ?_⟩
  · intro i hi
    have obj : s.regs 7 = sp + 1984#64 := lock.call.2.2.2.2.2.1
    rw [← obj]
    apply req.readAt
    · rw [Eval.Payload.linkAt depth, BitVec.add_assoc]
      exact ((env.copy.output.2.2.2.storeField 128 8 (by decide)).field i 8 hi)
    exact (env.reserved.away.flip.storeField 960 24 (by decide)).field i 8 hi
  · intro a k clear
    exact req.readAt (clear _ _ link) (clear _ _ area)
  intro i hi
  have fit : 2 + tail.length ≤ (118 :: 169 :: tail).length := by simp; omega
  apply req.byte _ (lock.program.script.1.field 2 _ fit) hi
  rw [Eval.Payload.linkAt depth]
  rw [BitVec.add_assoc]
  exact (env.script.2.1.storeField 128 8 (by decide)).field 2 _ fit

end BtcLean.Impl.ISA.X86.Verify
