import BtcLean.Impl.ISA.RV64.EngineWitnessEqualSaved

/-!
  # The RV64 true-byte allocation

  Checked claims:
  * Only the actual one-byte allocation request and link get
    a reply from this service.
  * The reply returns a zeroed byte outside the live heap,
    preserving even the preceding conversion window.
  * The linked caller writes one into the returned byte.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The service recognizes the reached PC, link and type and
returns a fresh zeroed byte at the start of the last window. -/
def trueReply (s : State) : Option State :=
  if s.pc = btcdRV64NewObjectBase ∧ s.regs 1 = btcdRV64OpcodeEqualBase + 136 ∧
      s.regs 10 = btcdRV64TrueTypeBase then
    some (resume s (window 6) (storeLE 1 s.mem (window 6) 0))
  else none

/-- The last window is disjoint from all prior objects and the caller. -/
theorem trueSpace : Allocated permissions (prior 6) equalSP (window 6) 1 := by
  have lower : Before (prior 6) 6 := fun _ bound => bound
  have fresh := lower.allocate (n := 1) (by decide) (by decide)
  exact ⟨fresh.1, fresh.2.1, fresh.2.2.1, separate (by decide) (by decide) (by decide)⟩

/-- Each reached allocator request gets the ordinary typed response. -/
theorem trueRuntime (start : State) :
    ObjectRuntime permissions (prior 6) trueReply start equalSP 0x6000
      (btcdRV64OpcodeEqualBase + 136) btcdRV64TrueTypeBase btcdRV64TrueType 1 := by
  intro s _ call
  refine ⟨resume s (window 6) (storeLE 1 s.mem (window 6) 0), ?_, ?_, trueSpace⟩
  · exact ite_eq_left (by exact ⟨call.1, call.2.1, call.2.2.2.2.1⟩)
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro a ha
  apply ite_eq_right
  intro hit
  have outside := trueSpace.1.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside ha

/-- The true case has a checked call, a typed response, and a
checked store to the actual returned address. -/
def TruePath (s t : State) : Prop :=
  ∃ u v, CheckedTrace permissions s u ∧
    ObjectCall permissions equalSP 0x6000 (btcdRV64OpcodeEqualBase + 136)
      btcdRV64TrueTypeBase btcdRV64TrueType 1 u ∧
    TrueInfo u.mem btcdRV64TrueTypeBase btcdRV64ByteTypeBase ∧
    trueReply u = some v ∧ Next.Resumes (prior 6) u v ∧
    Allocated permissions (prior 6) equalSP (v.regs 10) 1 ∧
    v.regs 10 = window 6 ∧ v.mem (window 6) = 0 ∧ CheckedTrace permissions v t

/-- The actual request is for a one-byte array of the mapped byte type.
Its linked continuation writes one, replacing the allocator's zero. -/
theorem Compared.one (seen : Compared h key v s) (code : EqualCode v.mem)
    (yes : s.regs 10 = 1) :
    ∃ t, TruePath s t ∧ t.pc = btcdRV64OpcodeEqualBase + 144 ∧
      t.regs 2 = equalSP ∧ t.regs 27 = 0x6000 ∧ t.regs 10 = window 6 ∧
      t.regs 5 = 1 ∧ t.mem = storeLE 1 s.mem (window 6) 1 := by
  have image := code.after seen.kept
  obtain ⟨_, pc, top, g, _⟩ := seen
  obtain ⟨u, path, atNew, link, sp, thread, arg, mem⟩ :=
    equalObject image.equal.1 image.equal.2.1 image.allocateJump.1 image.allocateJump.2.1 yes
  rw [← pc] at path
  have loaded : EqualCode u.mem := mem.symm ▸ image
  have info := TrueInfo.rv64 loaded.truth.1 loaded.byte.1
  have request : ObjectCall permissions equalSP 0x6000 (btcdRV64OpcodeEqualBase + 136)
      btcdRV64TrueTypeBase btcdRV64TrueType 1 u :=
    ⟨atNew, link, sp.trans top, thread.trans g, arg, loaded.allocate.1,
      loaded.allocate.2.1, loaded.truth.1, loaded.truth.2.1, by rw [arg, info.size]; rfl⟩
  obtain ⟨a, reply, res, fresh⟩ := trueRuntime s u path request
  have exactReply : a = resume u (window 6) (storeLE 1 u.mem (window 6) 0) := by
    unfold trueReply at reply
    rw [ite_eq_left (show _ from ⟨atNew, link, arg⟩)] at reply
    exact (Option.some.inj reply).symm
  have ptr : a.regs 10 = window 6 := by rw [exactReply]; rfl
  have zero : a.mem (window 6) = 0 := by rw [exactReply]; rfl
  have text := res.2.2.2.mapped (priorSpan (by decide +kernel)) loaded.equal.1
  obtain ⟨t, run, atStore, stack, tg, data, length, written⟩ :=
    equalByte (r := a.regs) text loaded.equal.2.1
      (by rw [ptr]; exact separate (by decide) (by decide +kernel) (by decide))
      ⟨by rw [ptr]; decide, fresh.2.1⟩
  rw [← link, ← res.1] at run
  refine ⟨t, ⟨u, a, path, request, info, reply, res, fresh, ptr, zero, run⟩, atStore,
    stack.trans (res.2.1.trans request.2.2.1), tg.trans (res.2.2.1.trans request.2.2.2.1),
    data.trans ptr, length, ?_⟩
  rw [written, ptr, exactReply]
  change storeLE 1 (storeLE 1 u.mem (window 6) 0) (window 6) 1 = _
  rw [mem]
  funext x
  unfold storeLE
  dsimp only
  split <;> rfl


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
