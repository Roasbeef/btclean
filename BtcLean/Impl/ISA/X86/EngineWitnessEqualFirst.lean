import BtcLean.Impl.ISA.X86.EngineWitnessEqualTake

/-!
  # The checked calls for the first x86-64 comparison operand

  Checked claims:
  * The live handler checks both Go guards, saves the opcode and
    engine, then pops the 20-byte commitment in slot three.
  * The return to opcodeEqual +47 has the original three slots
    in the array and exactly three occupied items.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


/-- The five wrapper stores followed by the four inner-call stores. -/
def beforeFirst (s : State) : Memory :=
  equalSaved (verifySaved s.mem equalFrame s.regs) equalFrame (window 0)

/-- The two handlers write only the comparison stack before entering nipN. -/
theorem beforeFirst_framed (s : State) : Framed s.mem (beforeFirst s) equalFrame 512 := by
  unfold beforeFirst equalSaved verifySaved
  iterate 9
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The outer wrapper and the equal handler request the original
commitment, preserving the full array and returning its capacity. -/
def FirstTaken (s t : State) : Prop :=
  ∃ entry call, CheckedTrace permissions s entry ∧ entry.pc = btcdAMD64OpcodeEqualBase ∧
    CheckedTrace permissions entry call ∧ call.pc = btcdAMD64NipNBase ∧
    call.mem = beforeFirst s ∧ call.fsBase = s.fsBase ∧ call.regs 46 = 0 ∧ call.regs 47 = 0 ∧
    EqualTake 3 (btcdAMD64OpcodeEqualBase + 47) 0x9003 22 call t

/-- The actual guard and both mapped entries lead to the nested
pop on the commitment, retaining the 20-byte digest below it. -/
theorem EqualCall.first {s : State}
    (call : EqualCall m sig h signature key v s)
    (nip : Loaded live old m btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size)) :
    ∃ out, FirstTaken s out := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, head, items, code, guard⟩ := call
  rw [c.thread.1] at guard
  have write : UserSpan permissions.writable equalFrame 512 := writable (by decide) (by decide)
  have entry := enterEqual (f := s.flags) (fs := s.fsBase) (sp := equalFrame)
    code.handler.1 code.handler.2.1 (missesText write code.handler.2.1) write
    (by rw [c.thread.1]; exact readable (by decide))
    (by rw [c.thread.1, guard]; decide) c.top
  rw [← c.pc] at entry
  obtain ⟨_, t, path, pc, stack, bp, g, fs, lo, hi, vm, mem⟩ := entry
  have inner := Eval.preserve path code.equal.1 code.equal.2.1
  have thread := g.trans c.thread.1
  have saved : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [mem]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [verifySaved, DisjointRead.read_store]
    exact guard
  have run := equalFirst (f := t.flags) (fs := t.fsBase) inner code.equal.2.1
    (missesText write code.equal.2.1) write (readable (by decide))
    (by rw [thread]; exact readable (by decide)) (by rw [thread, saved]; decide)
    stack bp (vm.trans c.receiver)
  rw [← pc] at run
  obtain ⟨_, u, next, addr, rsp, base, gg, tls, l, h, arg, idx, stored⟩ := run
  rw [mem] at stored
  have heap : u.mem = beforeFirst s := stored
  have keep : Framed s.mem u.mem equalFrame 512 := heap.symm ▸ beforeFirst_framed s
  have slice {x a b d : Word} (apart : DisjointRead equalFrame 512 x 24)
      (slot : SliceAt s.mem x a b d) : SliceAt u.mem x a b d :=
    ⟨(keep _ _ (apart.field 0 8 (by decide))).trans slot.1,
      (keep _ _ (apart.field 8 8 (by decide))).trans slot.2.1,
      (keep _ _ (apart.field 16 8 (by decide))).trans slot.2.2⟩
  have image := nip.after c.kept
  obtain ⟨out, ret⟩ := equalTake (d := 3) (ptr := 0x9003) (cap := 22)
    (target := btcdAMD64OpcodeEqualBase + 47)
    ⟨Eval.preserve (path.trans next) image.1 image.2.1, image.2⟩
    addr rsp base (gg.trans thread)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans guard) arg idx
    (slice (separate (by decide) (by decide) (by decide)) head) (by decide)
    (slice (separate (by decide) (by decide) (by decide)) items.2.1)
    (by rw [stored]; exact readLE_store64 ..) (by decide)
  exact ⟨out, t, u, path, pc, next, addr, heap, tls.trans fs,
    l.trans (lo.trans c.zero.1), h.trans (hi.trans c.zero.2), ret⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
