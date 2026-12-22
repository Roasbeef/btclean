import BtcLean.Impl.ISA.X86.VerifyNullMethodKey
import BtcLean.Impl.ISA.X86.EvalCheckerShape

/-!
  # Checking the second slot before testing the empty signature

  Checked claims:
  * The first key byte and its measured size select the correct branch.
  * The null header and the key survive that test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The check reads the original key tag and length. Invalid shapes
select the false path. Valid shapes advance to the local key copy. -/
structure NullKeyChecked (key : List UInt8) (array : Word) (entry t : State) : Prop where
  /-- The checked path includes the two measured endpoints and first byte. -/
  path : ∃ z, AtKeyByte keySlot array key entry z ∧ CheckedTrace permissions z t
  /-- Only the six register saves and guard have changed. -/
  mem : t.mem = checkerSaves entry
  /-- The stack frame is ready either for return or the key copy. -/
  frame : t.regs 5 = checkerSP + 208 ∧ t.regs 4 = checkerSP ∧ t.fsBase = 0x6000
  /-- The measured pointers and mode remain available. -/
  args : t.regs 6 = keySlot ∧ t.regs 12 = array ∧ t.regs 3 = 0x4800 ∧
    t.regs 14 = scriptCode ∧ t.regs 13 = 0
  /-- The null signature and original key remain in their slots. -/
  stack : ItemStack permissions live t.mem sp array 4 [(0, []), (keySlot, key)]
  /-- A malformed header or length selects the false block. -/
  reject : ¬ Spend.HasKeyShape key → t.pc = coreAMD64CheckECDSASignatureBase + 91
  /-- A consistent header selects the copy with all three measured sizes. -/
  copy : Spend.HasKeyShape key → t.pc = coreAMD64CheckECDSASignatureBase + 122 ∧
    t.regs 0 = word key.length ∧ t.regs 1 = word key.length ∧ t.regs 2 = word key.length

/-- Every nonempty key up to the element limit takes the measured
branch for its first byte and actual length. -/
theorem NullMethod.test
    (h : NullMethod flags hash key array last out result entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, NullKeyChecked key array entry t := by
  rcases key with _ | ⟨tag, rest⟩
  · simp at pos
  obtain ⟨z, loaded⟩ := h.load pos limit
  have current := h.retained
  rw [← loaded.mem] at current
  have slot : Core.Output.Holds z.mem (array + 24) keySlot
      (keySlot + word (tag :: rest).length) (tag :: rest) := current.storage.1 1 (by simp)
  have val : z.mem (z.regs 6) = tag.toBitVec := by
    rw [loaded.bounds.1]
    simpa [word] using slot.2 0 pos
  have access : UserSpan permissions.readable keySlot (tag :: rest).length :=
    (current.storage.2.1.fresh (ptr := keySlot) (bytes := tag :: rest) (by simp) pos).1.2.1
  have byte : UserSpan permissions.readable (z.regs 6) 1 := by
    rw [loaded.bounds.1]
    simpa using access.field 0 1 pos
  have diff : z.regs 0 - z.regs 6 = word (tag :: rest).length := by
    rw [loaded.bounds.2, loaded.bounds.1, BitVec.add_comm, BitVec.add_sub_cancel]
  have mapped := Eval.preserve loaded.path h.mapped.2.2.2
    (executable (by decide) (by decide +kernel))
  obtain ⟨_, t, path, pc, tls, mem, bp, rsp, src, sig, obj, code, ver, count⟩ :=
    Eval.Checker.shape (fs := z.fsBase) (f := z.flags) mapped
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
