import BtcLean.Impl.ISA.X86.EngineWitnessSigningFrame

/-!
  # Setting up the signing frame

  Checked claims:
  * Both disjoint header areas are filled from the actual return
    registers and the working copy keeps the caller frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State}

/-- The working header is the result of saving and then copying
the eight returned register values. -/
def signingWorking (z : State) : Memory :=
  copyFields (signingLocal z.mem signingSP z.regs) (signingSP + 144) (signingSP + 72) 8

/-- The second phase is confined to the lower header. -/
theorem signingWorking_frame (z : State) :
    Framed (signingLocal z.mem signingSP z.regs) (signingWorking z) (signingSP + 72) 64 :=
  copyFields_span _ _ _ _ 8 le_rfl (by decide)

/-- Only the two headers change while preparing the loop. -/
theorem signingWorking_kept (z : State) : SigningFrame z.mem (signingWorking z) :=
  fun x n _ h k => (signingWorking_frame z x n h).trans (signingLocal_frame z x n k)

/-- The signing caller reaches the script reloads with the mutable
header in place and both saved stack registers intact. -/
theorem CloneReturn.prepare (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (ret : CloneReturn body y z)
    (copied : CloneCopied body i method ptr code a b z) :
    ∃ w, CheckedTrace permissions z w ∧ w.pc = btcdAMD64CalcSignatureHashBase + 262 ∧
      w.mem = signingWorking z ∧
      w.regs 4 = signingSP + 8 ∧ w.regs 5 = signingSP + 240 ∧ w.regs 14 = 0x6000 ∧
      w.fsBase = z.fsBase ∧ w.regs 46 = 0 ∧ w.regs 47 = 0 := by
  obtain ⟨image, ex, _⟩ := entry.signing.after (start.kept copied.kept)
  obtain ⟨rsp, rbp, gor, _, lo, hi⟩ := ret.caller
  obtain ⟨_, u, store, pc, regs, fs, mem⟩ :=
    signingStore (f := z.flags) (fs := z.fsBase) image ex
      (writable (by decide) (by decide)) rsp
  rw [← ret.pc] at store
  have top : u.regs 4 = signingSP + 8 := by rw [regs, rsp]
  obtain ⟨_, v, address, loc, sp, bp, thread, tls, low, high, dst, src, old⟩ :=
    signingCopyStart (f := u.flags) (fs := u.fsBase) (Eval.preserve store image ex) ex top
  rw [← pc] at address
  obtain ⟨_, w, step, dest, stack, base, g, seg, l, h, writes⟩ :=
    signingCopy (f := v.flags) (fs := v.fsBase) (Eval.preserve (store.trans address) image ex)
      ex (separate (by decide) (by decide) (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) src dst
  rw [← loc] at step
  refine ⟨w, (store.trans address).trans step, dest, ?_, stack.trans sp, ?_, ?_,
    seg.trans (tls.trans fs), ?_, ?_⟩
  · rw [writes, old, mem]; rfl
  · rw [base, bp, regs, rbp]
  · rw [g, thread, regs, gor]
  · rw [l, low, regs, lo]
  rw [h, high, regs, hi]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
