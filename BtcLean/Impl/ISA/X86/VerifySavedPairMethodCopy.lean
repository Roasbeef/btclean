import BtcLean.Impl.ISA.X86.EvalCheckerKeyTag
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRoute

/-!
  # The original public key in the flagged checker frame

  The checked indirect call supplies the direction flag. The checker
  saves R13 on the stack before reusing it for the base script version.
  The key copy works for every admitted consensus word.

  Checked claims:
  * The key copy at +122 reads the second unlocking push.
  * The tag retest reaches +167 with the signature and script pointers intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {flags : Script.Flags} {result entry t : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker has copied and retested the input key and is ready
to read the signature in the first occupied slot. -/
structure MethodCopy (hash signature key : List UInt8) (ptr address array : Word)
    (entry z : State) : Prop where
  /-- The key shape and both copy instructions belong to the same trace. -/
  path : ∃ t, KeyChecked hash signature key ptr address array entry t ∧
    CheckedTrace permissions t z ∧ Scan.Framed t.mem z.mem (checkerSP + 80) key.length
  /-- The next instruction reads the signature's end pointer. -/
  pc : z.pc = coreAMD64CheckECDSASignatureBase + 167
  /-- Every copied byte comes from the original key. -/
  bytes : ∀ i, ∀ hi : i < key.length, z.mem (checkerSP + 80 + word i) = key[i].toBitVec
  /-- The stack frame and direction flag survive the copy. -/
  frame : z.regs 5 = checkerSP + 208 ∧ z.regs 4 = checkerSP ∧
    z.fsBase = 0x6000 ∧ z.directionFlag = false
  /-- The first input slot, receiver, script, mode and local key remain live. -/
  args : z.regs 12 = array ∧ z.regs 3 = 0x4800 ∧ z.regs 14 = scriptCode ∧
    z.regs 13 = 0 ∧ z.regs 15 = checkerSP + 80
  /-- The caller retains the original vectors and active script code. -/
  memory : CheckerData hash signature key array ptr address z.mem

/-- At the flagged checker entry, a matching key shape takes the copy
branch and retests its tag. The local buffer holds every original byte. -/
theorem AtMethod.copyPublicKey
    (gate : AtMethod flags hash signature key ptr address array result entry)
    (h : KeyChecked hash signature key ptr address array entry t)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) :
    ∃ z, MethodCopy hash signature key ptr address array entry z := by
  rcases key with _ | ⟨tag, rest⟩
  · simp [Spend.HasKeyShape] at good
  obtain ⟨valid, count, len, choices⟩ := keyLayout good
  obtain ⟨pc, _, _, dx⟩ := h.copy good
  rw [len] at dx
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  have code := (h.memory.source.checker size).2.2.2
  obtain ⟨_, a, step, next, fs, mem, n, zero, f, src, dst, localKey, top,
      bp, bx, sig, ver, script⟩ :=
    keyCount (f := t.flags) (fs := t.fsBase) code ex h.frame.1 dx choices
  rw [← pc] at step
  have first : CheckedTrace permissions t a := step
  obtain ⟨_, loaded, tail⟩ := h.path
  have prior : CheckedTrace permissions entry a := loaded.path.trans (tail.trans first)
  have clear := prior.direction.trans gate.call.frame.2.2
  have alloc := h.memory.stack.storage.2.1.fresh
    (ptr := address) (bytes := tag :: rest) (by simp)
  have above : 0x4000000 ≤ address.toNat := by
    have outside := alloc.1.2.2.2 0 (by simp)
    simpa [live] using outside
  have read : UserSpan permissions.readable address (8 * count + 1) := len ▸ alloc.1.2.1
  have enough : 8 * count + 1 ≤ 65 := by omega
  have low : (checkerSP + 80 : Word).toNat + (8 * count + 1) ≤ address.toNat :=
    (Nat.add_le_add_left enough _).trans ((by decide : (checkerSP + 80 : Word).toNat + 65 ≤
      0x4000000).trans above)
  have write : UserSpan permissions.writable (checkerSP + 80) (8 * count + 1) :=
    writable (by decide) ((Nat.add_le_add_left enough _).trans (by decide)) (.inr (by decide))
  obtain ⟨_, b, transfer, endPC, seg, copied, top', bp', bx', sig', ver', script', loc'⟩ :=
    Eval.Checker.copyKey (fs := a.fsBase) (Eval.preserve first code ex) ex
      (src.trans h.args.1) dst n zero clear read write low
  rw [← next, ← f] at transfer
  have second : CheckedTrace permissions a b := transfer
  rw [mem] at copied
  have slot : Core.Output.Holds t.mem (array + 24) address
      (address + word (tag :: rest).length) (tag :: rest) := h.memory.stack.storage.1 1 (by simp)
  have bytes (i : Nat) (hi : i < (tag :: rest).length) :
      b.mem (checkerSP + 80 + word i) = (tag :: rest)[i].toBitVec := by
    have fit := write.1
    have sr := read.1
    have apart : SeparateWords address (checkerSP + 80) count :=
      ⟨by omega, by omega, .inr (by omega)⟩
    rw [copied, keyBytes_read _ apart (by omega) (by omega)]
    exact slot.2 i hi
  have val : b.mem (checkerSP + 80#64) = tag.toBitVec := by
    have head : b.mem (checkerSP + 80 + word 0) = tag.toBitVec := bytes 0 (by simp)
    simpa [word] using head
  obtain ⟨_, z, test, site, tls, same, rsp, rbp, obj, arrayAt, mode, codeAt, keyAt⟩ :=
    copiedTag (f := b.flags) (fs := b.fsBase) (Eval.preserve (first.trans second) code ex)
      ex (bp'.trans bp) tag val (readable (by decide)) valid
  rw [← endPC] at test
  have last : CheckedTrace permissions b z := test
  have frame : Scan.Framed t.mem z.mem (checkerSP + 80) (tag :: rest).length := by
    rw [same, copied, len]
    exact keyBytes_frame _ _ _ _
  have kept : Scan.Framed t.mem z.mem checkerSP 216 :=
    fun a n gap => frame a n (gap.storeField 80 _ (by omega))
  exact ⟨z, ⟨t, h, first.trans (second.trans last), frame⟩, site, same.symm ▸ bytes,
    ⟨rbp, rsp.trans (top'.trans (top.trans h.frame.2.1)), tls.trans (seg.trans
      (fs.trans h.frame.2.2)), (CheckedTrace.direction (second.trans last)).trans clear⟩,
    ⟨arrayAt.trans (sig'.trans (sig.trans h.args.2.1)),
      obj.trans (bx'.trans (bx.trans h.args.2.2.1)),
      codeAt.trans (script'.trans (script.trans h.args.2.2.2.1)),
      mode.trans (ver'.trans (ver.trans h.args.2.2.2.2)), keyAt.trans (loc'.trans localKey)⟩,
    h.memory.retain kept size bound⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
