import BtcLean.Impl.ISA.RV64.EnginePushReach

/-!
  # Returning from the RV64 constructor's push-only call

  The scan saves its incoming data pointer at offset eight of
  the constructor frame. The return link below that slot and
  all other live arguments above it must survive.

  Checked claims:
  * On a push-only unlocking script the scanner returns one to
    the constructor and preserves its initialized engine, original
    arguments and protected reads.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r args : Nat → Word} {live : Word → Prop}
  {sp vm script len cap : Word} {sig pk : List UInt8}

open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {s : State} {out : Memory}

/-- The engine pointer, unlocking and locking script arguments and
initialized engine accompany the successful push-only bit. -/
def AfterPush (p : Permissions) (live : Word → Prop) (sp vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdRV64NewEngineBase + 582 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
  t.regs 10 = 1 ∧ Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧
  readLE t.mem (sp + 192) 8 = vm ∧ Spills t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

private theorem savedSlot (frame : Framed heap out (child sp + 16) 224)
    (off : Word) (n : Nat) (lo : 72 ≤ off.toNat) (fits : off.toNat + n ≤ 296) :
    readLE out (sp + off) n = readLE heap (sp + off) n := by
  apply frame
  unfold child
  rw [BitVec.add_assoc]
  apply DisjointRead.atOffsets
  intro i
  have := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add off, BitVec.toNat_ofNat]
  change 224 ≤ (2 ^ 64 - 18446744073709551408 +
    (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
  omega

/-- A linked push-only call restores the constructor's link and
all other live argument spills. -/
theorem Spills.afterPush (args : Spills heap sp r script len cap)
    (frame : Framed heap out (child sp + 16) 224)
    (link : readLE out sp 8 = readLE heap sp 8) : Spills out sp r script len cap := by
  constructor
  · simpa using link.trans (by simpa using args.link)
  all_goals rw [savedSlot frame _ _ (by decide) (by decide)]
  exacts [args.length, args.capacity, args.offset, args.ptr, args.pk,
    args.pkLength, args.pkCap, args.tx, args.index, args.flags, args.sigCache,
    args.hashCache, args.amount, args.itab, args.fetcher]

/-- The push-only predicate gives a successful return from the
actual linked call while retaining the initialized engine and all
live caller arguments. -/
theorem AtPush.run (env : Setup p live sp m)
    (call : AtPush p live sp vm m r script (word sig.length) cap s)
    (image : ParserImage p live m sp (r 27)) (push : PushImage p live m sp)
    (free : StackClear live sp) (apart : DisjointRead (child sp) 248 vm 440)
    (ctx : ParseInput p live m sp (r 27) script cap sig)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true) :
    Returns p s (AfterPush p live sp vm m r script (word sig.length) cap) := by
  obtain ⟨pc, rs, mem⟩ := s
  obtain ⟨addr, link, top, thread, ptr, length, capacity, fresh, init, slot, args, kept⟩ := call
  dsimp only at addr link top thread ptr length capacity init slot args kept
  subst pc
  obtain ⟨before, t, run, ret, last, back, stack, tg, yes, frame, same⟩ :=
    ctx.runPushOnly image push free env kept (by omega) link top thread ptr length capacity
  rw [valid, ite_eq_left rfl] at yes
  refine ⟨before, t, run, ret, last, back, stack, tg, yes, fresh, init.after ?_,
    (savedSlot frame _ _ (by decide) (by decide)).trans slot,
    args.afterPush frame same, ?_⟩
  · intro off n fits
    have stable := apart.storeField 16 224 (by decide)
    exact frame _ _ (by simpa using stable.field off.toNat n fits)
  · intro a n alive outside
    have sep := (free a n alive outside).2.1
    exact (frame _ _ (sep.storeField 16 224 (by decide))).trans (kept _ _ alive outside)

end BtcLean.Impl.ISA.RV64.NewEngine
