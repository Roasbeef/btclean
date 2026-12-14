import BtcLean.Impl.ISA.X86.EngineWitnessEqualBoth

/-!
  # The linked x86-64 digest comparison and return

  Checked claims:
  * The caller reloads the saved pointer and length, checks the
    second pop and calls the linked comparison with both operands.
  * The machine compares all 20 bytes and returns to opcodeEqual
    at +118 with zero or one in the low byte of RAX.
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


variable {s t : State}

/-- At the return from the second pop the first pop's pointer and
length still occupy their separate spill locations. -/
theorem BothTaken.saved (run : BothTaken s t) :
    readLE t.mem (equalFrame + 360) 8 = 20 ∧ readLE t.mem (equalFrame + 384) 8 = 0x9003 := by
  obtain ⟨_, _, _, _, _, mem, _, _, _, _, _, _, _, _, _, _, _, heap, _⟩ := run
  rw [heap, mem]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [nippedWith, beforeSecond, equalSpill, DisjointRead.read_store, readLE_store64, and_self]

/-- The comparator only reads memory. Its call reuses the second nipN
link slot and retains the reduced stack depth. -/
def comparedMemory (s : State) : Memory :=
  storeLE 8 (nippedWith (beforeSecond s) equalFrame (window 0) (equalFrame + 400) 2)
    (equalFrame + 288) (btcdAMD64OpcodeEqualBase + 118)

/-- Both actual pointers feed the twenty-byte runtime comparison.
The returned bit tests the bytes in the same memory. -/
def Compared (s t : State) : Prop :=
  (∃ second call last, BothTaken s second ∧ CheckedTrace permissions second call ∧
    call.pc = btcdAMD64MemEqualBase ∧ call.regs 0 = 0x9003 ∧ call.regs 3 = window 4 ∧
    call.regs 1 = 20 ∧ t.mem = call.mem ∧ CheckedTrace permissions call last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep permissions last t) ∧
  t.pc = btcdAMD64OpcodeEqualBase + 118 ∧
  t.regs 4 = equalFrame + 296 ∧ t.regs 5 = equalFrame + 400 ∧
  t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.mem = comparedMemory s ∧
  ((t.regs 0).truncate 8 = 1 ↔ ∀ j : Nat, j < 20 →
    t.mem (0x9003 + word j) = t.mem (window 4 + word j)) ∧
  ((t.regs 0).truncate 8 = 0 ∨ (t.regs 0).truncate 8 = 1)

/-- Both successful pops lead to the checked runtime comparison and
its actual RET to the live handler. -/
theorem BothTaken.compare (run : BothTaken s t) (code : EqualCode s.mem) :
    ∃ out, Compared s out := by
  obtain ⟨first, item⟩ := run.saved
  obtain ⟨prev, call, path, part, _, mem, fs, low, high, take⟩ := id run
  obtain ⟨_, _, a, _, b, _, _, _, _, _, left⟩ := path
  have prior := ((a.trans b).trans left.trace).trans (part.trans take.trace)
  obtain ⟨_, pc, rsp, base, g, tls, l, h, heap, ptr, len, _, ok, _⟩ := take
  have entry := compareCall (f := t.flags) (fs := t.fsBase)
    (Eval.preserve prior code.equal.1 code.equal.2.1) code.equal.2.1
    (writable (by decide) (by decide)) (readable (by decide)) rsp ok len first item
  rw [← pc] at entry
  obtain ⟨_, u, path, addr, top, bp, gg, seg, lo, hi, x, y, n, image⟩ := entry
  have y' := y.trans ptr
  have all := prior.trans path
  have link : readLE u.mem (u.regs 4) 8 = btcdAMD64OpcodeEqualBase + 118 := by
    rw [top, image]
    exact readLE_store64 ..
  have result := memEqual (f := u.flags) (fs := u.fsBase)
    (Eval.preserve all code.compare.1 code.compare.2.1) code.compare.2.1
    (Eval.preserve all code.body.1 code.body.2.1) code.body.2.1
    (by decide) x y' n (readable (by decide)) (readable (by decide))
    (by rw [top]; exact readable (by decide)) (by rw [link]; decide)
  rw [← addr] at result
  obtain ⟨last, out, body, ret, step, toPC, stack, frame, thread, f, l', h', same, bit, cases⟩ :=
    result
  refine ⟨out, ⟨t, u, last, run, path, addr, x, y', n, same, body, ret, step⟩, toPC.trans link,
    ?_, frame.trans (bp.trans base), thread.trans (gg.trans g), f.trans (seg.trans (tls.trans fs)),
    l'.trans (lo.trans (l.trans low)), h'.trans (hi.trans (h.trans high)), ?_, ?_, cases⟩
  · rw [stack, top]
    rfl
  · rw [same, image, heap, mem]
    rfl
  rw [same]
  exact bit

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
