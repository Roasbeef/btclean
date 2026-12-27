import BtcLean.Impl.ISA.X86.EvalCheckerKeyTag
import BtcLean.Impl.ISA.X86.VerifyNullKeyChecked

/-!
  # The checked x86-64 key copy with a null first slot

  Checked claims:
  * The recognized key reaches the next test with unchanged bytes and equal signature bounds.
  * All copy writes lie below the saved guard.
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

/-- The checker has copied and retested the original key and is ready
to read the null signature slot. -/
structure NullMethodCopy (key : List UInt8) (array : Word) (entry z : State) : Prop where
  /-- The checked copy and tag test follow the measured bounds. -/
  path : ∃ t, NullKeyChecked key array entry t ∧ CheckedTrace permissions t z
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
  /-- The copy fits below the saved guard. -/
  writes : Scan.Framed (checkerSaves entry) z.mem checkerSP 152
  /-- The original slot still has two equal pointers. -/
  empty : readLE z.mem (array + 8) 8 = readLE z.mem array 8

/-- A key with a recognized shape reaches the signature test after the
checked copy. Its local bytes touch neither the guard nor the input slots. -/
theorem NullMethod.copyPublicKey
    (gate : NullMethod flags hash key array last out result entry)
    (h : NullKeyChecked key array entry t) (good : Spend.HasKeyShape key) :
    ∃ z, NullMethodCopy key array entry z := by
  rcases key with _ | ⟨tag, rest⟩
  · simp [Spend.HasKeyShape] at good
  obtain ⟨valid, count, len, choices⟩ := keyLayout good
  obtain ⟨pc, _, _, dx⟩ := h.copy good
  rw [len] at dx
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, loaded, tail⟩ := h.path
  have code := Eval.preserve (loaded.path.trans tail) gate.mapped.2.2.2 ex
  obtain ⟨_, a, step, next, fs, mem, n, zero, f, src, dst, localKey, top,
      bp, bx, sig, ver, script⟩ :=
    keyCount (f := t.flags) (fs := t.fsBase) code ex h.frame.1 dx choices
  rw [← pc] at step
  have first : CheckedTrace permissions t a := step
  have prior : CheckedTrace permissions entry a := loaded.path.trans (tail.trans first)
  have clear := prior.direction.trans gate.call.frame.2.2
  have alloc := h.stack.storage.2.1.fresh
    (ptr := keySlot) (bytes := tag :: rest) (by simp) (by simp)
  have above : 0x4000000 ≤ keySlot.toNat := by
    have outside := alloc.1.2.2.2 0 (by simp)
    simpa [live] using outside
  have read : UserSpan permissions.readable keySlot (8 * count + 1) := len ▸ alloc.1.2.1
  have enough : 8 * count + 1 ≤ 65 := by omega
  have low : (checkerSP + 80 : Word).toNat + (8 * count + 1) ≤ keySlot.toNat :=
    (Nat.add_le_add_left enough _).trans ((by decide : (checkerSP + 80 : Word).toNat + 65 ≤
      0x4000000).trans above)
  have write : UserSpan permissions.writable (checkerSP + 80) (8 * count + 1) :=
    writable (by decide) ((Nat.add_le_add_left enough _).trans (by decide))
      (.inr (by decide))
  obtain ⟨_, b, transfer, endPC, seg, copied, top', bp', bx', sig', ver', script', loc'⟩ :=
    Eval.Checker.copyKey (fs := a.fsBase) (Eval.preserve first code ex) ex
      (src.trans h.args.1) dst n zero clear read write low
  rw [← next, ← f] at transfer
  have second : CheckedTrace permissions a b := transfer
  rw [mem] at copied
  have slot : Core.Output.Holds t.mem (array + 24) keySlot
      (keySlot + word (tag :: rest).length) (tag :: rest) := h.stack.storage.1 1 (by simp)
  have bytes (i : Nat) (hi : i < (tag :: rest).length) :
      b.mem (checkerSP + 80 + word i) = (tag :: rest)[i].toBitVec := by
    have fit := write.1
    have sr := read.1
    have apart : SeparateWords keySlot (checkerSP + 80) count :=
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
  have kept : Scan.Framed (checkerSaves entry) z.mem checkerSP 152 := by
    rw [← h.mem]
    exact fun a n gap => frame a n (gap.storeField 80 _ (by omega))
  refine ⟨z, ⟨t, h, first.trans (second.trans last)⟩, site, same.symm ▸ bytes,
    ⟨rbp, rsp.trans (top'.trans (top.trans h.frame.2.1)), tls.trans (seg.trans
      (fs.trans h.frame.2.2)), (CheckedTrace.direction (second.trans last)).trans clear⟩,
    ⟨arrayAt.trans (sig'.trans (sig.trans h.args.2.1)),
      obj.trans (bx'.trans (bx.trans h.args.2.2.1)),
      codeAt.trans (script'.trans (script.trans h.args.2.2.2.1)),
      mode.trans (ver'.trans (ver.trans h.args.2.2.2.2)), keyAt.trans (loc'.trans localKey)⟩,
    kept, ?_⟩
  have item : Core.Output.Holds t.mem array 0 0 [] := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  have gap : DisjointRead (checkerSP + 80) (tag :: rest).length array 96 :=
    h.stack.apart (held ((Nat.add_le_add_left (show (tag :: rest).length ≤ 65 by omega) _).trans
      (by decide)))
  rw [frame (array + 8) 8 (gap.field 8 8 (by decide)),
    frame array 8 (by simpa using gap.field 0 8 (by decide)),
    item.1.1, item.1.2.1]
  decide

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
