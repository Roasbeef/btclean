import BtcLean.Impl.ISA.X86.ExecutePopBytes
import BtcLean.Impl.ISA.X86.ExecuteObserve

/-!
  # Returning a payload's Boolean from x86-64 btcd PopBool

  Once nipN has returned a slice and a nil error, PopBool starts
  the byte scan at zero and restores the final condition frame.

  Checked claims:
  * The checked return conveys the Script Boolean and a nil error.
  * The scan leaves the stack depth at zero and preserves live memory.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}


variable {heap : Memory} {buf bp : Word} {pk : List UInt8}

/-- A successful nipN of a represented item reaches the PopBool
epilogue and returns castToBool with a nil Go error. -/
theorem leavePopBytes (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 296)
    (saved : readLE m (sp + 312) 8 = sp + 368)
    (link : readLE m (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 314)
    (nil : r 7 = 0) (size : r 3 = word bytes.length) (ptr : r 0 = buf)
    (payload : UserSpan p.readable buf bytes.length) (bound : bytes.length ≤ 520)
    (contents : ∀ j (h : j < bytes.length), m (buf + word j) = bytes[j].toBitVec) :
    RunToRet (some p) ⟨btcdAMD64PopBoolBase + 22, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 314 ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = sp + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = (if Script.castToBool bytes then 1 else 0) ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  have first (j : Nat) (h : j < bytes.length) :
      m (buf + word (0 + j)) = bytes[j].toBitVec := by simpa using contents j h
  obtain ⟨_, ⟨pc, rs, flags, heap, tls⟩, run, dest, same, seg, value, keep⟩ :=
    scanPop (fs := fs) (i := 0) (f := .logic false 0) (r := put r 1 0)
      mapped ex rfl size ptr payload bound (by simp) first
  dsimp only at dest same seg value keep
  subst pc heap tls
  have finish : RunToRet (some p) ⟨btcdAMD64PopBoolBase + 88, rs, flags, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 314 ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = sp + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = (if Script.castToBool bytes then 1 else 0) ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
    x86_block mapped
    have stack : rs 4 = sp + 296 := (keep 4 (.inl rfl)).trans top
    rw [stack, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    have target : (readLE m (sp + 320) 8).toNat < 2 ^ 47 := by rw [link]; decide
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved,
      keep 14 (by decide), keep 46 (by decide), keep 47 (by decide), value⟩
  obtain ⟨before, t, trace, post⟩ := finish
  exact ⟨before, t, run.trans trace, post⟩

/-- With d items remaining, PopBool returns the Boolean cast of
the exact bytes in the removed slice. -/
theorem RemovedAt.payload {d : Nat}
    (req : RemovedAt live m heap old fs vm bp ra (r 14) buf (word bytes.length) capacity d t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (payload : UserSpan p.readable buf bytes.length) (bound : bytes.length ≤ 520)
    (contents : ∀ j (h : j < bytes.length), t.mem (buf + word j) = bytes[j].toBitVec) :
    Returns p t (ObservedAt live m old fs vm bp ra (r 14)
      (if Script.castToBool bytes then 1 else 0) d) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, _, thread, seg, lo, hi, ptr, size, _, nil, _, _, depth, base,
    link, caller, outer, kept⟩ := req
  dsimp only at addr top thread seg lo hi ptr size nil depth base link caller outer kept contents
  subst pc tls
  have image := images.pop.after kept
  obtain ⟨before, u, run, decoded, last, dest, stack, base', tg, segment, l, h, same,
    value, err, obj⟩ :=
    leavePopBytes (f := flags) (fs := fs) image.1 image.2.1 (region ctx.access.layout.read env.read)
      top base link nil size ptr payload bound contents
  refine ⟨before, u, run, decoded, last, dest, stack, base', tg.trans thread, segment,
    l.trans lo, h.trans hi, value, err, obj, ?_⟩
  rw [same]
  exact ⟨depth, caller, outer, kept⟩

/-- The final condition method observes castToBool for the same
bytes supplied by the linked stack removal. -/
theorem Removed.payload
    (req : Removed live m heap old fs vm bp ra (r 14) buf (word bytes.length) capacity t)
    (env : Setup p live old m) (images : CheckImages p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (payload : UserSpan p.readable buf bytes.length) (bound : bytes.length ≤ 520)
    (contents : ∀ j (h : j < bytes.length), t.mem (buf + word j) = bytes[j].toBitVec) :
    Returns p t (Observed live m old fs vm bp ra (r 14)
      (if Script.castToBool bytes then 1 else 0)) := by
  exact RemovedAt.payload (d := 0) req env images ctx payload bound contents

end BtcLean.Impl.ISA.X86.Execute
