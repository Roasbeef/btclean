import SailExecuteKeyHashSource
import SailLoadedKeep

/-!
  # Pairing the caller after the digest allocation

  Reuse the checked digest allocator on the descriptor reached by
  the pop. It zeroes the fresh array and preserves the loaded images.
  The paired caller reloads the saved slice and calls Hash160.

  Checked claims:
  * The original runtime response allocates exactly twenty readable
    and writable ordinary RAM bytes.
  * The checked and paired returns from the allocator reach the same
    Hash160 entry with the original pointer, length and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old prior priorSpan permissions)
open PushFixture (ram ordinary below)
open EngineWitness (Segment)
open Execute (hashBase)
open EngineWitness.KeyHash (hashFrame DigestCall digestReply digestRuntime zeroDigest)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The current fetch family lies in the area protected by the
digest allocator. -/
theorem hashProtected (a : Word) (code : Array (BitVec 8)) (h : HashImages a code) :
    Span (prior 4) a code.size := by
  cases h <;> exact priorSpan (by decide +kernel)

/-- The descriptor, service response and paired client instructions
all belong to the actual request which saved the second push. -/
structure Invoked (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (s w t : State) : Prop where
  /-- The checked and paired pop reached the same allocation. -/
  request : Requested m i sig h signature key s w
  /-- The observed runtime response returns fresh ordinary RAM. -/
  paired : ∃ r, digestReply w = some r ∧ Next.Resumes (prior 4) w r ∧
    r.regs 10 = EngineWitness.window 4 ∧
    NewEngine.Allocated ram (prior 4) (hashBase old + 136) (EngineWitness.window 4) 20 ∧
    CheckedTrace hashPolicy r t ∧ Relation.ReflTransGen (PairedIn ram HashImages) r t
  /-- The checked ABI and memory effects have the same endpoint. -/
  call : DigestCall sig signature key w t

/-- The request, byte descriptor and actual service response give a
paired return to the opcode and the linked call to Hash160. -/
theorem Requested.invoke (request : Requested m i sig h signature key s w)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ t, Invoked m i sig h signature key s w t := by
  have req := request.client
  obtain ⟨typ, _, _, _⟩ := request.typed ok
  obtain ⟨r, call, res, obj⟩ := digestRuntime s _ req.trace typ
  have reply : r = EngineWitness.resume w (EngineWitness.window 4) (zeroDigest w.mem) := by
    unfold digestReply at call
    split at call
    · exact (Option.some.inj call).symm
    · contradiction
  have ptr : r.regs 10 = EngineWitness.window 4 := by rw [reply]; rfl
  rw [ptr] at obj
  have fresh : NewEngine.Allocated ram (prior 4) (hashBase old + 136)
      (EngineWitness.window 4) 20 :=
    ⟨⟨obj.1.1, heapRead (by decide) (by decide), obj.1.2.2⟩, obj.2⟩
  obtain ⟨pc, stack, thread, keeps⟩ := id res
  have text := request.text.keep hashProtected keeps
  obtain ⟨ex, image, _⟩ := text _ _ .handler
  have safe : DisjointRead (hashBase old) 296 btcdRV64OpcodeHash160Base
      btcdRV64OpcodeHash160.size :=
    EngineWitness.separate (by decide) ex.2.1 (.inl (by decide))
  obtain ⟨len, cap, data, _⟩ := request.saved
  obtain ⟨t, trace, dest, link, top, g, p, l, c, mem⟩ :=
    Execute.hashInvoke (p := hashPolicy) (r := r.regs) image (member_access .handler ex) safe
      (below (by decide)) hashFrame.1 hashFrame.2 (stack.trans req.stack)
      ((keeps.read (priorSpan (by decide))).trans data)
      ((keeps.read (priorSpan (by decide))).trans len)
      ((keeps.read (priorSpan (by decide))).trans cap)
  rw [← req.link, ← pc] at trace
  have sub : hashPolicy.Within permissions :=
    ⟨(images_within ram HashImages).1, within.2⟩
  have sail := paired_segment ordinary hashGap text trace (by rw [dest]; decide)
  refine ⟨t, request, ⟨r, call, res, ptr, fresh, trace, sail⟩,
    ⟨r, call, res, ptr, obj, trace.mono sub⟩, dest, link, top,
    g.trans (thread.trans req.thread), p, l, c, ?_⟩
  rw [ptr, reply] at mem
  exact mem

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hashProtected
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Requested.invoke

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
