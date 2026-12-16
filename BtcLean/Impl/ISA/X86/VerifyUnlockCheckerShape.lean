import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerBounds

/-!
  # Deciding length and tag from the reached public key

  The two-slot stack provides the first byte and both endpoints.
  Eligibility for a possible key copy is distinct from acceptance
  as a public key, including on the two hybrid tags.

  Checked claims:
  * The original public key's shape selects +91 or +122.
  * The same allocation, caller and post-deletion script survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The tag and length test has used the original second slot.
The first possible copy is at +122 and failure starts at +91. -/
structure KeyChecked (hash signature key : List UInt8) (ptr address array : Word)
    (entry t : State) : Prop where
  /-- The checked path includes the two measured endpoints and first byte. -/
  path : ∃ z, AtKeyByte address array key entry z ∧ CheckedTrace permissions z t
  /-- Only the six register saves and guard have changed. -/
  mem : t.mem = checkerSaves entry
  /-- The stack frame is ready either for return or the key copy. -/
  frame : t.regs 5 = checkerSP + 208 ∧ t.regs 4 = checkerSP ∧ t.fsBase = 0x6000
  /-- The measured pointers and mode remain available. -/
  args : t.regs 6 = address ∧ t.regs 12 = array ∧ t.regs 3 = 0x4800 ∧
    t.regs 14 = scriptCode ∧ t.regs 13 = 0
  /-- The original script and input vectors remain owned. -/
  memory : CheckerData hash signature key array ptr address t.mem
  /-- A malformed header or length selects the false block. -/
  reject : ¬ Spend.HasKeyShape key → t.pc = coreAMD64CheckECDSASignatureBase + 91
  /-- A consistent header selects the copy with all three measured sizes. -/
  copy : Spend.HasKeyShape key → t.pc = coreAMD64CheckECDSASignatureBase + 122 ∧
    t.regs 0 = word key.length ∧ t.regs 1 = word key.length ∧ t.regs 2 = word key.length

/-- The original bytes supply every needed value for the checked shape
decision, with no public key parsing hypothesis. -/
theorem AtChecker.test
    (h : AtChecker hash signature key ptr address array v u entry)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, KeyChecked hash signature key ptr address array entry t := by
  rcases key with _ | ⟨tag, rest⟩
  · simp at pos
  obtain ⟨z, loaded⟩ := h.load pos limit
  have current := h.memory.retain (checkerGuardFrame entry) size bound
  rw [← loaded.mem] at current
  have slot : Core.Output.Holds z.mem (array + 24) address
      (address + word (tag :: rest).length) (tag :: rest) := current.stack.storage.1 1 (by simp)
  have val : z.mem (z.regs 6) = tag.toBitVec := by
    rw [loaded.bounds.1]
    simpa [word] using slot.2 0 pos
  have access : UserSpan permissions.readable address (tag :: rest).length :=
    (current.stack.storage.2.1.fresh (ptr := address) (bytes := tag :: rest) (by simp)).1.2.1
  have byte : UserSpan permissions.readable (z.regs 6) 1 := by
    rw [loaded.bounds.1]
    simpa using access.field 0 1 pos
  have diff : z.regs 0 - z.regs 6 = word (tag :: rest).length := by
    rw [loaded.bounds.2, loaded.bounds.1, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨_, t, path, pc, tls, mem, bp, rsp, src, sig, obj, code, ver, count⟩ :=
    Eval.Checker.shape (fs := z.fsBase) (f := z.flags) (current.source.checker size).2.2.2
      (executable (by decide) (by decide +kernel)) tag val byte loaded.args.2.2.2 diff pos limit
  rw [← loaded.pc] at path
  refine ⟨t, ⟨z, loaded, path⟩, mem.trans loaded.mem, ⟨bp.trans loaded.frame.1,
    rsp.trans loaded.frame.2.1, tls.trans loaded.frame.2.2⟩, ⟨src.trans loaded.bounds.1,
    sig.trans loaded.args.1, obj.trans loaded.args.2.1, code.trans loaded.args.2.2.1, ver⟩,
    mem.symm ▸ current, ?_, ?_⟩
  · intro bad
    rw [Spend.HasKeyShape] at bad
    rw [pc, ite_eq_right bad]
  · intro good
    rw [Spend.HasKeyShape] at good
    exact ⟨by rw [pc, ite_eq_left good], count good⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
