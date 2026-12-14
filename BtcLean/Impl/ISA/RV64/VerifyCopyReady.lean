import BtcLean.Impl.ISA.RV64.VerifyCopyFinish
import BtcLean.Impl.ISA.RV64.VerifyCopyInstall

/-!
  # RV64 verifier state after saving the numeric stack

  Checked claims:
  * Publishing the saved stack preserves the original stack, both
    payloads, the caller's register saves and the chosen witness.
  * The verifier resumes at the same locking script setup as the
    path with P2SH disabled, with the P2SH flag still set.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (owned own Success Both ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh dst ptr a : Word} {count n k : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t u : State}



/-- The main stack and the P2SH copy both contain the encoded number
when the verifier resumes at the locking script setup. -/
def Copied (live : Word → Prop) (bias sp low guard canary : Word) (r : Nat → Word)
    (m : Memory) (n : Nat) (buf fresh dst ptr : Word) (u : State) : Prop :=
  u.pc = bias + coreRV64VerifyScriptBase + 254 ∧ Live r sp guard u.regs ∧
  u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  u.regs 26 = sp + 56 ∧ readLE u.mem (sp + 8) 8 = 1 ∧ Saved u.mem sp canary r ∧
  Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  Output.Header u.mem (sp + 80) dst (dst + 24) (dst + 24) ∧
  Output.Holds u.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Output.Holds u.mem dst ptr (ptr + 1) (Script.ScriptNum.encode n) ∧
  ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k

private theorem holdsAfter {elem payload : Word}
    (h : Output.Holds heap elem payload (payload + 1) (Script.ScriptNum.encode n))
    (size : (Script.ScriptNum.encode n).length = 1)
    (hdr : DisjointRead sp 720 elem 24) (data : DisjointRead sp 720 payload 1)
    (writes : Scan.Framed heap out (sp + 80) 24) :
    Output.Holds out elem payload (payload + 1) (Script.ScriptNum.encode n) := by
  have sep := hdr.storeField 80 24 (by decide)
  exact ⟨h.1.after fun i hi => writes _ _ (sep.field i 8 hi),
    fun i hi => (writes.byte (data.storeField 80 24 (by decide)) (size ▸ hi)).trans (h.2 i hi)⟩

/-- The verifier installs the saved header without overwriting
either element or the main stack. -/
theorem publishCopyNumber
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (vec : StackMove.Allocation (sourceLive live buf fresh) p dst)
    (alloc : Number.Allocation (vectorLive live buf fresh dst) p ptr)
    (pc : s.pc = bias + coreRV64VerifyScriptBase + 956) (liveArgs : Live r sp guard s.regs)
    (witness : s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12))
    (stack : s.regs 26 = sp + 56) (slot : readLE s.mem (sp + 16) 8 = dst)
    (src : CopySource live sp low canary r m n buf fresh s.mem)
    (copy : Output.Holds s.mem dst ptr (ptr + 1) (Script.ScriptNum.encode n)) :
    CheckedArrives p s (Copied live bias sp low guard canary r m n buf fresh dst ptr) := by
  obtain ⟨addr, rs, mem⟩ := s
  dsimp only at pc liveArgs witness stack slot src copy
  subst addr
  obtain ⟨flag, len, _, saved, header, holds, keep⟩ := src
  obtain ⟨mapped, ex, safe⟩ := loaded.verdictText
  have code := Protected.ofText num.number.write ex body safe
  have gap : DisjointRead sp 104 (bias + coreRV64VerifyScriptBase) verdictCode.size :=
    fun i hi => le_trans (by decide : 104 ≤ 720) (safe.1 i hi)
  have aligned : sp.toNat % 8 = 0 := by have := frames.2.2.1; omega
  obtain ⟨u, path, endPc, args, key, main, shadow, writes⟩ :=
    installCopy (code.mapped keep mapped) gap frames.1 frames.2.1 aligned liveArgs len slot ex
  have high : Keeps sp 600 720 mem u.mem := by
    intro off lo hi
    apply writes
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := i.isLt
    change 24 ≤ (2 ^ 64 - 80 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have first : Span (sourceLive live buf fresh) sp 720 := frame.mono (fun _ h => .inl (.inl h))
  have second : Span (vectorLive live buf fresh dst) sp 720 := first.mono (fun _ h => .inl h)
  have size : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
  refine ⟨u, path, endPc, args, key.trans witness, main.trans stack, ?_, saved.after high, ?_,
    shadow, holdsAfter holds size (positiveApart item frame) (byte.1.apart frame) writes,
    holdsAfter copy size (vec.1.apart first) (alloc.1.apart second) writes, ?_⟩
  · exact (writes _ _ (DisjointRead.atOffsets _ (by decide))).trans flag
  · have sep : DisjointRead (sp + 80) 24 (sp + 56) 24 := DisjointRead.atOffsets _ (by decide)
    exact header.after fun i hi => writes _ _ (sep.field i 8 hi)
  · intro a k h
    exact (writes _ _ (h.2.2.1.storeField 80 24 (by decide))).trans (keep a k h)

end BtcLean.Impl.ISA.RV64.Verify
