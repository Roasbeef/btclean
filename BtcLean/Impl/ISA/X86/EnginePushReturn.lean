import BtcLean.Impl.ISA.X86.EnginePushReach

/-!
  # Returning from the x86-64 constructor's push-only scan

  The scanner uses the low sixteen bytes of the caller's frame
  and the 232 bytes below it. All argument spills lie at or above
  offset 72. The engine allocation must also miss this scanner area.

  Checked claims:
  * The push-only return preserves every argument spill, the engine
    pointer, the initialized engine and all protected external reads.
  * The checked return reaches NewEngine offset 680 with RAX set to one.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {live : Word → Prop}
  {sp vm fs script len cap : Word} {sig : List UInt8} {s : State}

/-- On the successful push-only return the constructor has its
original spills, engine pointer and initialized engine. -/
def AfterPush (p : Permissions) (live : Word → Prop) (sp fs vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdAMD64NewEngineBase + 680 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
  Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧ readLE t.mem (sp + 184) 8 = vm ∧
  Spills m t.mem sp r script len cap ∧ Preserved live sp 296 m t.mem

private theorem savedSlot (frame : Framed heap out (child sp) 248)
    (off : Word) (n : Nat) (lo : 72 ≤ off.toNat) (fits : off.toNat + n ≤ 296) :
    readLE out (sp + off) n = readLE heap (sp + off) n := by
  apply frame
  unfold child
  apply DisjointRead.atOffsets
  intro i
  have := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [BitVec.reduceNeg, BitVec.toNat_ofNat]
  omega

/-- The inline P2SH path returns from the actual push-only scan
with the initialized engine and caller state ready for the marker store. -/
theorem AtPush.run (env : Setup p live sp m)
    (call : AtPush p live sp fs vm m r script (word sig.length) cap s)
    (image : ParserImage p live m sp (r 14)) (push : PushImage p live m sp)
    (free : StackClearAt true live sp)
    (apart : DisjointRead (child sp) 248 vm 440)
    (ctx : ParseInput p live m sp (r 14) script cap sig)
    (bound : sig.length < 2 ^ 31) (valid : Script.isPushOnly sig = true) :
    Returns p s (AfterPush p live sp fs vm m r script (word sig.length) cap) := by
  obtain ⟨pc, rs, f, mem, tls⟩ := s
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, length, capacity,
    fresh, init, slot, args, kept, link⟩ := call
  dsimp only at addr top base thread seg lo hi ptr length capacity init slot args kept link
  subst pc tls
  obtain ⟨before, t, run, ret, last, back, stack, bp, tg, segment, low, high, yes, frame⟩ :=
    ctx.runPushOnly (f := f) (fs := fs) env image push free kept bound valid top thread lo hi
      ptr length capacity link
  refine ⟨before, t, run, ret, last, back, stack, bp.trans base, tg, segment, low, high, yes,
    fresh, init.after ?_, (savedSlot frame _ _ (by decide) (by decide)).trans slot,
    args.transfer (savedSlot frame), ?_⟩
  · intro off n fits
    exact frame _ _ (by simpa using apart.field off.toNat n fits)
  · intro a n alive outside
    have sep := (free a n alive outside).clear.2.1
    exact (frame _ _ (by simpa using sep.storeField 0 248 (by decide))).trans
      (kept _ _ alive outside)

end BtcLean.Impl.ISA.X86.NewEngine
