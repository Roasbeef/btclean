import BtcLean.Impl.ISA.X86.EvalNopInputs

/-!
  # The x86-64 position increment and repeated GetScriptOp call

  At the stack-limit join, the cursor points after a constant and all
  counted OP_NOPs so far. A live suffix takes the checked back edge
  and supplies the original prevector to the next reader call.

  Checked claims:
  * If another OP_NOP follows, the linked reader returns it, advances
    the cursor by one, and leaves the operation count unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

/-- At the position update the script, count, cursor and the
original singleton stack agree on k completed OP_NOPs. -/
def ItemSite (holds : Memory → Prop) (p : Permissions) (live : Word → Prop)
    (r : Nat → Word) (m : Memory)
    (base low sp fs err ret data stop fresh : Word) (k : Nat) (t : State) : Prop :=
  t.pc = base + 723 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
    ItemFrame holds p live r m base low sp fs err ret stop fresh t.mem ∧
    readLE t.mem (sp + 184#64) 8 = data + word (k + 1) ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 k

/-- At the position update the script, count, cursor and the
original empty item agree on k completed OP_NOPs. -/
def NopSite (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret data stop fresh : Word) (k : Nat) (t : State) : Prop :=
  t.pc = base + 723 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
    NopFrame p live r m base low sp fs err ret stop fresh t.mem ∧
    readLE t.mem (sp + 184#64) 8 = data + word (k + 1) ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 k

variable {holds : Memory → Prop}

/-- A following OP_NOP takes the checked back edge and returns
from GetScriptOp at the next byte with the old count. -/
theorem ItemSite.readNop {tail : List UInt8}
    (site : ItemSite holds p live r m base low sp fs err ret data stop fresh k s)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (more : k + 1 < bytes.length)
    (suffix : bytes.drop (k + 1) = 97 :: tail) :
    CheckedArrives p s (fun t =>
      t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧ t.regs 0 = 1 ∧
      ItemFrame holds p live r m base low sp fs err ret stop fresh t.mem ∧
      readLE t.mem (sp + 184#64) 8 = data + word (k + 2) ∧
      readLE t.mem (sp + 180#64) 4 = 97 ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 k) := by
  obtain ⟨pc, regs, flags, out, seg⟩ := s
  obtain ⟨addr, tls, ⟨top, bp, script⟩, frame, cursor, count⟩ := site
  dsimp only at addr tls top bp script frame cursor count
  subst pc seg
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.exit.image 0 2048
  have ex := region_span frame.exit.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have live := prog.view.drop (le_of_lt more)
  rw [suffix] at live
  have continuing : (readLE out (sp + 184#64) 8).toNat <
      (readLE out (sp + 144#64) 8).toNat := by rw [cursor, frame.last]; exact live.live
  obtain ⟨initial, ⟨pc, rs, fl, heap, seg⟩, step, next, same, thread, keep⟩ :=
    advance (f := flags) (fs := fs) code bp prog.access prog.write
      (frame.exit.exec.2 8080 (by decide +kernel)).1 ex
  dsimp only at next same thread keep
  rw [ite_eq_left continuing] at next
  subst pc heap seg
  have now := frame.after reserved env prog.reader.exec step (NopWrites.position sp out)
  obtain ⟨last, view, reader⟩ := now.inputs prog inputs more
  rw [suffix] at view reader
  have obj := (keep 12 (by decide)).trans script
  have pos : readLE (increment out sp) (sp + 184#64) 8 = data + word (k + 1) := by
    simp (disch := decide) only [increment, DisjointRead.read_field, cursor]
  obtain ⟨_, t, path, dest, tls, restored, saved, cur, op, success, _⟩ :=
    readOne (fs := fs) (f := fl) (preserve step code ex) prog.access prog.write
      ((keep 4 (by decide)).trans top) ((keep 5 (by decide)).trans bp) now.refs
      (by rw [obj]; exact last) (by rw [obj]; exact prog.size) (by rw [obj]; exact prog.ptr)
      ex reader view pos (.inr (by decide)) now.empty
  rw [obj] at restored
  refine ⟨initial, t, step.trans path, dest, tls, restored, success,
    now.after reserved env prog.reader.exec path (NopWrites.reader saved), ?_, op, ?_⟩
  · rw [cur, BitVec.add_assoc]
    exact congrArg (data + ·) (BitVec.ofNat_add ..).symm
  have gap : (slots sp).Clear 96 (sp + 100#64) 4 :=
    ⟨(belowReader sp).field 100 4 (by decide), DisjointRead.atOffsets _ (by decide),
      DisjointRead.atOffsets _ (by decide)⟩
  rw [saved _ _ gap]
  simp (disch := decide) only [increment, DisjointRead.read_field, count]

/-- A following OP_NOP takes the checked back edge and returns
from GetScriptOp at the next byte with the old count. -/
theorem NopSite.readNop {tail : List UInt8}
    (site : NopSite p live r m base low sp fs err ret data stop fresh k s)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (alloc : StackMove.Allocation live p fresh) (more : k + 1 < bytes.length)
    (suffix : bytes.drop (k + 1) = 97 :: tail) :
    CheckedArrives p s (fun t =>
      t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧ t.regs 0 = 1 ∧
      NopFrame p live r m base low sp fs err ret stop fresh t.mem ∧
      readLE t.mem (sp + 184#64) 8 = data + word (k + 2) ∧
      readLE t.mem (sp + 180#64) 4 = 97 ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 k) := by
  obtain ⟨addr, thread, regs, frame, cursor, count⟩ := site
  obtain ⟨initial, t, path, pc, tls, live, ok, now, next, op, cnt⟩ :=
    ItemSite.readNop (s := s) ⟨addr, thread, regs, frame.toItem, cursor, count⟩
      prog reserved (env.loopAccess reserved alloc) inputs more suffix
  exact ⟨initial, t, path, pc, tls, live, ok, NopFrame.ofItem now, next, op, cnt⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
