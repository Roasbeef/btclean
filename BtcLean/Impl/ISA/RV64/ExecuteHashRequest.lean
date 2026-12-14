import BtcLean.Impl.ISA.RV64.ExecuteHashPop
import BtcLean.Impl.ISA.RV64.ExecuteHashAllocate

/-!
  # Reached allocation in RV64 opcodeHash160

  Join the handler prefix to the linked nipN RET and the
  runtime trampoline. Retain the intermediate checked states
  for pairing against another machine semantics.

  Checked claims:
  * The key slice is saved before control transfers to the allocator.
  * The checked path ends at the first instruction of runtime.newobject.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- The handler and its callee write only their spills and the main depth. -/
def requestMemory (m : Memory) (sp vm ra value len cap : Word) (d : Nat) : Memory :=
  hashArgs (nippedAt (hashSpills m sp ra vm) sp (vm + 288) (btcdRV64OpcodeHash160Base + 60) d)
    sp value len cap

/-- The first allocation request records the actual call, checked pop
and reached trampoline target, before any runtime reply. -/
structure HashRequest (p : Permissions) (sp vm g value len cap : Word)
    (d : Nat) (s w : State) : Prop where
  /-- The linked nipN call returns to the error test before the jump to the runtime. -/
  path : ∃ v b t, CheckedTrace p s v ∧ v.pc = btcdRV64NipNBase ∧
    v.regs 1 = btcdRV64OpcodeHash160Base + 60 ∧ v.regs 10 = vm + 288 ∧ v.regs 11 = 0 ∧
    CheckedTrace p v b ∧ (∃ n, fetch b = some (.jalr 0 1 0, n)) ∧ CheckedStep p b t ∧
    t.pc = btcdRV64OpcodeHash160Base + 60 ∧ t.regs 10 = value ∧ t.regs 11 = len ∧
    t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0 ∧ CheckedTrace p t w
  /-- The trampoline reaches runtime.newobject. -/
  pc : w.pc = btcdRV64NewObjectBase
  /-- The link points at the store of the runtime result. -/
  link : w.regs 1 = btcdRV64OpcodeHash160Base + 82
  /-- The restored handler stack is the runtime caller's stack. -/
  stack : w.regs 2 = sp + 136
  /-- The goroutine is unchanged. -/
  thread : w.regs 27 = g
  /-- The descriptor argument is the address computed in the handler. -/
  descriptor : w.regs 10 = 0x4a8940
  /-- The spills contain the same payload header as the pop result. -/
  mem : w.mem = requestMemory s.mem sp vm (s.regs 1) value len cap d

/-- All client steps up to the allocation request have checked permissions. -/
theorem HashRequest.trace (req : HashRequest p sp vm g value len cap d s w) :
    CheckedTrace p s w := by
  obtain ⟨_, _, _, head, _, _, _, _, pop, _, last, _, _, _, _, _, _, tail⟩ := req.path
  exact head.trans ((pop.tail last).trans tail)

/-- A successful pop in opcodeHash160 continues through the
linked trampoline with the popped slice saved in the caller. -/
theorem hashRequest (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 s.mem)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead sp 296 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline s.mem)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (pop : ∃ v, CheckedTrace p s v ∧ v.pc = btcdRV64NipNBase ∧
      v.regs 1 = btcdRV64OpcodeHash160Base + 60 ∧ v.regs 10 = vm + 288 ∧ v.regs 11 = 0 ∧
      Returns p v (fun t =>
        t.pc = btcdRV64OpcodeHash160Base + 60 ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = g ∧
        t.mem = nippedAt (hashSpills s.mem sp (s.regs 1) vm) sp (vm + 288)
          (btcdRV64OpcodeHash160Base + 60) d ∧
        t.regs 10 = value ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧ t.regs 13 = 0 ∧ t.regs 14 = 0)) :
    ∃ w, HashRequest p sp vm g value len cap d s w := by
  obtain ⟨v, entry, addr, link, arg, index, b, ⟨pc, r, m⟩, run, ret, last, dest, top, thread,
    mem, val, size, capacity, nil, ok⟩ := pop
  dsimp only at dest top thread mem val size capacity nil ok
  subst pc
  have path := entry.trans (run.tail last)
  obtain ⟨w, tail, start, ra, stack, tg, desc, out⟩ :=
    hashAllocate (r := r) (CheckedTrace.mapped path mapped ex.2) ex safe
      (CheckedTrace.mapped path jump jumpEx.2) jumpEx jumpSafe write aligned top nil
  refine ⟨w, ⟨?_, start, ra, stack, tg.trans thread, desc, ?_⟩⟩
  · exact ⟨v, b, _, entry, addr, link, arg, index, run, ret, last, rfl, val, size,
      capacity, nil, ok, tail⟩
  rw [mem, val, size, capacity] at out
  exact out

end BtcLean.Impl.ISA.RV64.Execute
