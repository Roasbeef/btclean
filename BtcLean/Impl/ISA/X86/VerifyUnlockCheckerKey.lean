import BtcLean.Impl.ISA.X86.EvalCheckerKeyTag
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReject

/-!
  # The original key in the x86-64 checker frame

  A matching shape permits a copy of the second unlocking push.
  The live allocation supplies the readable key span and puts it
  above the local frame. The checked call supplies a clear DF.

  Checked claims:
  * Each key byte reaches the local buffer without a parsing premise.
  * The checker reads the copied tag and reaches +167 with the
    signature vector and base-mode arguments intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z back done out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker has copied and retested the input key and is ready
to read the signature in the first occupied slot. -/
structure CopiedKey (hash signature key : List UInt8) (ptr address array : Word)
    (v u entry z : State) : Prop where
  /-- The virtual method received this pair of vectors. -/
  start : AtChecker hash signature key ptr address array v u entry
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

/-- The two live vectors and the measured shape suffice for the complete
copy and tag retest, including the trailing byte on both key lengths. -/
theorem KeyChecked.copyBytes (h : KeyChecked hash signature key ptr address array entry t)
    (start : AtChecker hash signature key ptr address array v u entry)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) :
    ∃ z, CopiedKey hash signature key ptr address array v u entry z := by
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
  obtain ⟨_, _, call⟩ := start.path
  obtain ⟨_, loaded, tail⟩ := h.path
  have prior : CheckedTrace permissions entry a := loaded.path.trans (tail.trans first)
  have clear := prior.direction.trans call.frame.2.2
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
    copyKey (fs := a.fsBase) (Eval.preserve first code ex) ex (src.trans h.args.1) dst n zero
      clear read write low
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
  exact ⟨z, start, ⟨t, h, first.trans (second.trans last), frame⟩, site, same.symm ▸ bytes,
    ⟨rbp, rsp.trans (top'.trans (top.trans h.frame.2.1)), tls.trans (seg.trans
      (fs.trans h.frame.2.2)), (CheckedTrace.direction (second.trans last)).trans clear⟩,
    ⟨arrayAt.trans (sig'.trans (sig.trans h.args.2.1)),
      obj.trans (bx'.trans (bx.trans h.args.2.2.1)),
      codeAt.trans (script'.trans (script.trans h.args.2.2.2.1)),
      mode.trans (ver'.trans (ver.trans h.args.2.2.2.2)), keyAt.trans (loc'.trans localKey)⟩,
    h.memory.retain kept size bound⟩

/-- Every admissible chain of comparison replies with a matching hash
and key shape reaches the signature load with the full key copy. -/
theorem reachCopiedKey {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry z,
        CopiedKey hash signature.data key.data ptr address array target u entry z) := by
  apply (reachKeyShape seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, t, start, h⟩
  exact ⟨entry, h.copyBytes start size (seq.bounds signature (by simp)).2 good⟩

/-- A matching pair admits a checked path from the original scripts
to the signature load with the local key and both vectors present. -/
theorem existsCopiedKey {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    ∃ array ptr address target u entry z,
      CopiedKey hash signature.data key.data ptr address array target u entry z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 167 := by
  obtain ⟨array, ptr, address, _, target, u, entry, z, result⟩ :=
    (reachCopiedKey seq pk size same good).witness
  exact ⟨array, ptr, address, target, u, entry, z, result, result.pc⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
