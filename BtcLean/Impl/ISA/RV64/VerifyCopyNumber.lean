import BtcLean.Impl.ISA.RV64.VerifyCopyRequest
import BtcLean.Impl.ISA.RV64.VerifyLegacy

/-!
  # A saved stack allocation for the actual RV64 numeric input

  The P2SH branch reuses the operator new image required for the
  first script's numeric push. The initial two allocation responses
  preserve that image along with the verifier and its caller frame.

  Checked claims:
  * At the reached request the verifier passes 24 bytes to the
    linked allocator and retains the input's vector and byte.
  * No copy allocation response is required to reach this point.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh : Word} {count n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- At the saved stack allocation the source holds the encoded
input value and the verifier is still waiting for its copy. -/
def CopyRequest (p : Permissions) (live : Word → Prop) (bias sp low guard canary : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf fresh : Word) (u : State) : Prop :=
  u.pc = bias + coreRV64OperatorNewBase ∧
  Text.Mapped u.pc coreRV64OperatorNew u.mem ∧ TextAccess p u.pc coreRV64OperatorNew.size ∧
  u.regs 1 = bias + coreRV64VerifyScriptBase + 748 ∧ u.regs 10 = 24 ∧
  Live r sp guard u.regs ∧ u.regs 26 = sp + 56 ∧
  u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
  u.regs 22 = fresh ∧ u.regs 27 = fresh + 24 ∧
  readLE u.mem (sp + 8) 8 = 1 ∧ readLE u.mem sp 8 = 24 ∧
  EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
  Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds u.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k

/-- After a numeric input with P2SH enabled the next linked call
requests one vector header. Its source is the actual stack item,
and the verifier retains the encoded byte and its caller frame. -/
theorem copyNumber {bytes : List UInt8}
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (onFlag : r 13 &&& 1 = 1)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (start : Unlocked live bias sp low guard canary r m bytes buf fresh t) :
    CheckedArrives p t (CopyRequest p live bias sp low guard canary r m n buf fresh) := by
  obtain ⟨pc, regs, mem⟩ := t
  obtain ⟨addr, yes, ptr, chosen, args, empty, saved, header, _, keep⟩ := start
  obtain ⟨_, _, _, byte, item, _, holds, _⟩ := done
  dsimp only at addr yes ptr chosen args empty saved header keep holds
  subst pc
  obtain ⟨mapped, ex, safe⟩ := loaded.verdictText
  have code := Protected.ofText num.number.write ex body safe
  have last := header.2.1
  rw [BitVec.add_assoc] at last
  have aligned : sp.toNat % 8 = 0 := by have := frames.2.2.1; omega
  obtain ⟨u, trace, pc, link, size, kept, vec, witness, src, stop, bit, length, effects⟩ :=
    requestStackCopy (depth := 1) (code.mapped keep mapped)
      (fun i hi => le_trans (by decide : 16 ≤ 720) (safe.1 i hi)) frames.1 frames.2.1
      aligned args onFlag ptr yes (by decide) (by decide) header.1 last ex
  have target : bias + coreRV64VerifyScriptBase + 0x20a77c = bias + coreRV64OperatorNewBase := by
    rw [BitVec.add_assoc]
    rfl
  have alloc : u.pc = bias + coreRV64EvalScriptBase + 1318 + -0x1a28 + 0x210bc0 := by
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have linked := Protected.ofText num.number.write num.move.entry num.move.alloc.span
    num.allocSafe
  have preserve : Preserved sp (r 15) mem u.mem :=
    fun a k h => effects a k (fun i hi => le_trans (by decide : 16 ≤ 720) (h.1 i hi))
  have words := keeps_upper effects
  have bufAway : Outside sp (r 15) buf 1 :=
    ⟨(byte.apart frame).flip, (byte.apart num.reserved.frame).flip,
      fun nz => (byte.apart (num.reserved.status nz).1).flip⟩
  have vecAway : Outside sp (r 15) fresh 24 :=
    ⟨positiveApart item frame, positiveApart item num.reserved.frame,
      fun nz => positiveApart item (num.reserved.status nz).1⟩
  refine ⟨u, trace, pc.trans target, ?_, ?_, link, size, kept, vec, witness.trans chosen,
    src, stop, bit, length, ?_, saved.after (fun k lo hi => words k (by omega) hi), ?_,
    preserve.number vecAway bufAway pos bound holds,
    fun a k h => (preserve a k h.2.2).trans (keep a k h)⟩
  · rw [alloc]
    exact trace.mapped (linked.mapped keep num.move.alloc.mapped) num.move.entry.2
  · rw [alloc]
    exact num.move.entry
  · unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty
  · simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header

/-- With SIGPUSHONLY off and P2SH enabled, VerifyScript evaluates the
numeric input and requests a saved vector for its actual item. -/
theorem reachCopyNumber {input : TxIn}
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (frame : Span live sp 720)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (body : Span live (bias + coreRV64VerifyScriptBase) verdictCode.size)
    (onFlag : r 13 &&& 1 = 1)
    (heap : UnlockHeap p live fn response bias sp low guard r m) :
    ∃ s t buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      Unlocked live bias sp low guard canary r m input.scriptSig.code.val buf fresh t ∧
      CheckedArrives p t (CopyRequest p live bias sp low guard canary r m n buf fresh) := by
  obtain ⟨s, t, buf, fresh, path, call, run, done, start⟩ :=
    unlock_numeric sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read frame num heap
  exact ⟨s, t, buf, fresh, path, call, run, done, start,
    copyNumber num frame pos bound loaded frames body onFlag done start⟩

end BtcLean.Impl.ISA.RV64.Verify
