import BtcLean.Impl.ISA.X86.EngineWitnessVerifyConcat

/-!
  # The x86-64 verification returns

  Checked claims:
  * Both fetched RETs restore the saved links and preserve the
    interface returned by the verification helper.
  * A successful comparison returns a nil error to dispatch.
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


variable {u s t : State} {tag obj : Word}

/-- The helper popped its frame and returned the indicated error
interface to the original wrapper. -/
def VerifyBack (u a : State) (tag obj : Word) : Prop :=
  a.pc = btcdAMD64OpcodeEqualVerifyBase + 62 ∧ a.regs 4 = equalFrame + 416 ∧
  a.regs 5 = equalFrame + 456 ∧ a.regs 14 = 0x6000 ∧ a.fsBase = u.fsBase ∧
  a.regs 46 = 0 ∧ a.regs 47 = 0 ∧ a.mem = u.mem ∧ a.regs 0 = tag ∧ a.regs 3 = obj

/-- The dispatcher receives the exact interface and stack at the
return link selected by its own call to opcodeEqualVerify. -/
def VerifyExit (u y : State) (tag obj : Word) : Prop :=
  (∃ a, Returns permissions u (· = a) ∧ VerifyBack u a tag obj ∧ Returns permissions a (· = y)) ∧
  y.pc = btcdAMD64DispatchOpcodeBase + 1541 ∧ y.regs 4 = equalFrame + 472 ∧
  y.regs 5 = child old + 32 ∧ y.regs 14 = 0x6000 ∧ y.fsBase = u.fsBase ∧
  y.regs 46 = 0 ∧ y.regs 47 = 0 ∧ y.mem = u.mem ∧ y.regs 0 = tag ∧ y.regs 3 = obj

/-- The reached handler epilogue returns the actual helper's two
interface words to dispatch without intervening writes. -/
theorem verifyExit (ret : Returns permissions u (fun a => VerifyBack u a tag obj))
    (code : EqualCode u.mem) (saved : VerifySaved u.mem) :
    ∃ y, VerifyExit u y tag obj := by
  obtain ⟨p, a, before, decode, step, back⟩ := ret
  obtain ⟨pc, top, _, thread, seg, lo, hi, mem, left, right⟩ := id back
  have run := leaveVerify (r := a.regs) (f := a.flags) (fs := a.fsBase)
    (sp := equalFrame + 416) code.handler.1 code.handler.2.1 (readable (by decide))
    top saved.2.2.2.2.1 saved.2.2.2.2.2
  rw [← pc, ← mem] at run
  obtain ⟨q, y, trace, dec, last, addr, rsp, bp, g, fs, l, h, same, tag', obj'⟩ := run
  exact ⟨y, ⟨a, ⟨p, a, before, decode, step, rfl⟩, back, q, y, trace, dec, last, rfl⟩,
    addr, rsp, bp, g.trans thread, fs.trans seg, l.trans lo, h.trans hi,
    same.trans mem, tag'.trans left, obj'.trans right⟩

/-- A matching comparison selects the real nil return at the
verification helper and passes it through the wrapper. -/
theorem TestedEqual.success (test : TestedEqual m sig h signature key s t v u)
    (hit : Hash160.hash160 key.data = h) (code : EqualCode u.mem) :
    ∃ y, VerifyExit u y 0 0 := by
  obtain ⟨_, pc, top, _, thread, _, lo, hi, _, result, nil, _⟩ := test.bit
  rw [decide_eq_true hit] at result
  have ret := verifyMatch (sp := equalFrame + 336) (f := u.flags) (fs := u.fsBase)
    code.verify.1 code.verify.2.1 (readable (by decide)) top nil result
    test.saved.1 test.saved.2.1
  rw [← pc] at ret
  obtain ⟨p, a, before, decode, step, target, rsp, bp, g, fs, l, r, same, rest⟩ := ret
  exact verifyExit ⟨p, a, before, decode, step, target, rsp, bp, g.trans thread,
    fs, l.trans lo, r.trans hi, same, rest⟩ code test.saved

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
