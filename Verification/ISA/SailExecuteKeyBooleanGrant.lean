import SailExecuteKeyBooleanAccess

/-!
  # Pairing the one-byte equality result

  The true branch alone calls newobject. Retain the type descriptor,
  actual fresh byte and exact return link. The linked code writes one
  after the runtime returns the zeroed allocation.

  Checked claims:
  * Each successful comparison has the paired allocation call and
    store to the returned byte.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior permissions separate)
open PushFixture (ram below)
open EngineWitness.KeyHash (EqualCode equalSP Compared trueReply trueRuntime TruePath)
open Execute (equalObject equalByte)
open NewEngine (ObjectCall Allocated)

set_option maxRecDepth 65536

variable {h : List UInt8} {key : Script.Token} {s v : State}

/-- The true operand is a single byte returned by the measured
allocation service and subsequently set by the linked caller. -/
def TrueAllocated (s t : State) : Prop :=
  ∃ u a, Relation.ReflTransGen (PairedIn ram BooleanImages) s u ∧
    ObjectCall ram equalSP 0x6000 (btcdRV64OpcodeEqualBase + 136)
      btcdRV64TrueTypeBase btcdRV64TrueType 1 u ∧
    TrueInfo u.mem btcdRV64TrueTypeBase btcdRV64ByteTypeBase ∧
    Span ram.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    trueReply u = some a ∧ Next.Resumes (prior 6) u a ∧
    Allocated ram (prior 6) equalSP (EngineWitness.window 6) 1 ∧
    a.regs 10 = EngineWitness.window 6 ∧ a.mem (EngineWitness.window 6) = 0 ∧
    Relation.ReflTransGen (PairedIn ram BooleanImages) a t

/-- Equality takes the checked one-byte allocation path, resumes
at the observed link and stores one at the fresh address. -/
theorem allocateTrue (seen : Compared h key v s) (code : EqualCode v.mem)
    (yes : s.regs 10 = 1) :
    ∃ t, TrueAllocated s t ∧ TruePath s t ∧ t.pc = btcdRV64OpcodeEqualBase + 144 ∧
      t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧ t.regs 10 = EngineWitness.window 6 ∧
      t.regs 5 = 1 ∧ t.mem = storeLE 1 s.mem (EngineWitness.window 6) 1 := by
  have image := code.after seen.kept
  have pinned := booleanLoaded image
  obtain ⟨_, pc, top, g, _⟩ := seen
  obtain ⟨u, path, atNew, link, sp, thread, arg, mem⟩ :=
    equalObject (p := booleanPolicy) image.equal.1 (member_access .equal image.equal.2.1)
      image.allocateJump.1 (member_access .allocate image.allocateJump.2.1) yes
  rw [← pc] at path
  have loaded : EqualCode u.mem := mem.symm ▸ image
  have info := TrueInfo.rv64 loaded.truth.1 loaded.byte.1
  have request : ObjectCall permissions equalSP 0x6000 (btcdRV64OpcodeEqualBase + 136)
      btcdRV64TrueTypeBase btcdRV64TrueType 1 u :=
    ⟨atNew, link, sp.trans top, thread.trans g, arg, loaded.allocate.1,
      loaded.allocate.2.1, loaded.truth.1, loaded.truth.2.1, by rw [arg, info.size]; rfl⟩
  have call : ObjectCall ram equalSP 0x6000 (btcdRV64OpcodeEqualBase + 136)
      btcdRV64TrueTypeBase btcdRV64TrueType 1 u :=
    ⟨atNew, link, sp.trans top, thread.trans g, arg, loaded.allocate.1,
      loaded.allocate.2.1, loaded.truth.1, below (by decide +kernel), by rw [arg, info.size]; rfl⟩
  obtain ⟨before, paired⟩ := booleanStep pinned path (by rw [atNew]; decide)
  obtain ⟨a, reply, res, fresh⟩ := trueRuntime s u before request
  have exactReply : a = EngineWitness.resume u (EngineWitness.window 6)
      (storeLE 1 u.mem (EngineWitness.window 6) 0) := by
    unfold trueReply at reply
    rw [ite_eq_left (show _ from ⟨atNew, link, arg⟩)] at reply
    exact (Option.some.inj reply).symm
  have ptr : a.regs 10 = EngineWitness.window 6 := by rw [exactReply]; rfl
  have zero : a.mem (EngineWitness.window 6) = 0 := by rw [exactReply]; rfl
  have retained := (pinned.after path).keep booleanProtected res.2.2.2
  obtain ⟨ex, text, _⟩ := retained _ _ .equal
  obtain ⟨t, run, atStore, stack, tg, data, length, written⟩ :=
    equalByte (p := booleanPolicy) (r := a.regs) text (member_access .equal ex)
      (by rw [ptr]; exact separate (by decide) (by decide +kernel) (by decide))
      ⟨by rw [ptr]; decide, fresh.2.1⟩
  rw [← link, ← res.1] at run
  obtain ⟨store, after⟩ := booleanStep retained run (by rw [atStore]; decide)
  have space : Allocated ram (prior 6) equalSP (EngineWitness.window 6) 1 := by
    have atPtr := fresh
    rw [ptr] at atPtr
    exact ⟨⟨atPtr.1.1, heapRead (by decide) (by decide), atPtr.1.2.2⟩, atPtr.2⟩
  refine ⟨t, ⟨u, a, paired, call, info, below (by decide +kernel), reply, res, space,
    ptr, zero, after⟩, ⟨u, a, before, request, info, reply, res, fresh, ptr, zero, store⟩,
    atStore,
    stack.trans (res.2.1.trans request.2.2.1), tg.trans (res.2.2.1.trans request.2.2.2.1),
    data.trans ptr, length, ?_⟩
  rw [written, ptr, exactReply]
  change storeLE 1 (storeLE 1 u.mem (EngineWitness.window 6) 0) (EngineWitness.window 6) 1 = _
  rw [mem]
  funext x
  unfold storeLE
  dsimp only
  split <;> rfl

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.allocateTrue

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
