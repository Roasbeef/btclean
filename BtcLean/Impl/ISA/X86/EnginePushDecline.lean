import BtcLean.Impl.ISA.X86.EnginePushFailure

/-!
  # Returning to the x86-64 constructor with a false push-only result

  The locking script matched the active P2SH template. The
  scanner can stop at a non-push or at a truncated push. Only
  the latter path needs the tokenizer's two runtime responses.

  Checked claims:
  * The selected unlocking slice supplies the checked scanner
    without assuming that it parses successfully.
  * The false result reaches the constructor at offset 680 with
    both saved caller words and external live reads intact.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

/-- An unlocking slice available to the scanner, including a
slice with an incomplete final push. -/
structure PushInput (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp g data cap : Word) (sig : List UInt8) : Prop where
  /-- All scanner and ordinary tokenizer accesses are permitted. -/
  access : PushOnly.Access p (Scan.frame sp) g data sig
  /-- The slice and linked tables miss the constructor frame. -/
  outside : OutsideTables sp 296 data sig.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The engine allocation preserves the script bytes. -/
  backing : Span live data sig.length
  /-- The original memory contains this unlocking script. -/
  contents : ∀ i (hi : i < sig.length), m (data + word i) = sig[i].toBitVec
  /-- The tokenizer's signed cursor can reach the end. -/
  bound : sig.length < 2 ^ 31
  /-- The slice fits in its backing storage. -/
  fits : sig.length ≤ cap.toNat
  /-- The capacity is nonnegative as a Go int. -/
  limit : cap.toNat < 2 ^ 63

/-- The scanner has returned false to NewEngine with the original
caller words and all external live bytes intact. -/
def Declined (live : Word → Prop) (m : Memory) (sp fs : Word) (r : Nat → Word) (t : State) :
    Prop :=
  t.pc = btcdAMD64NewEngineBase + 680 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 192 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧
  readLE t.mem (sp + 192) 8 = r 5 ∧ readLE t.mem (sp + 200) 8 = readLE m (sp + 200) 8 ∧
  Preserved live sp 296 m t.mem

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm fs data cap : Word} {sig : List UInt8} {s : State}

/-- For a non-push script the scanner returns false with the original
caller frame, even if Next first has to construct an error. -/
theorem AtPush.decline (env : Setup p live sp m)
    (call : AtPush p live sp fs vm m r data (word sig.length) cap s)
    (image : ParserImage p live m sp (r 14)) (scan : PushImage p live m sp)
    (free : StackClearAt true live sp)
    (ctx : PushInput p live m sp (r 14) data cap sig)
    (err : PushErrorImage p live protect m sp)
    (bad : Script.isPushOnly sig = false)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p) s
      (Next.frame (Scan.frame sp - 8)) (Scan.frame sp - 8 - 8) (r 14) fs) :
    ∃ t, ViaPush p respond (Scan.frame sp) data sig s t ∧ Declined live m sp fs r t := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, size, capacity,
    _, _, _, saved, kept, link⟩ := call
  dsimp only at addr top base thread seg lo hi ptr size capacity saved kept link
  subst pc tls
  have access : PushOnly.Access p (Scan.frame (rs 4)) (rs 14) (rs 0) sig := by
    rw [top, ptr, thread]
    exact ctx.access
  have room : (readLE heap (rs 14 + 16) 8).toNat < (Scan.frame (rs 4) - 8).toNat := by
    rw [thread, kept _ _ image.guard image.apart, ← Scan.callAddr, top, pushBottom]
    have span := ctx.access.read.1
    rw [pushBottom] at span
    have guard := image.room
    rw [BitVec.toNat_add]
    change _ < ((child sp).toNat + 120) % 2 ^ 64
    omega
  have run := PushOnly.returns_all (f := flags) (fs := fs) access (scan.1.after kept).1
    (by rw [top]; exact err.after image ctx.outside kept) room (by rw [top, link]; decide)
    lo hi size (env.after kept).disabled (by
      intro i hi
      rw [ptr]
      exact (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (image.afterTables ctx.outside kept) ctx.bound (by rw [capacity]; exact ctx.fits)
    (by rw [capacity]; exact ctx.limit)
    (respond := respond) (protect := protect) (by rw [top, thread]; exact runtime)
  rw [top, ptr, thread, link, bad] at run
  obtain ⟨t, path, ⟨back, stack, bp, tg, segment, no, stable⟩, low, high⟩ := viaPush_of_false run
  have restore : Scan.frame sp + 112 = sp + 8 := by
    simp [Scan.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have after (a : Word) (n : Nat) (alive : Span live a n)
      (away : DisjointRead (child sp) 248 a n) : readLE t.mem a n = readLE heap a n :=
    stable _ _ (alive.mono err.protects) (by rwa [pushBottom])
  refine ⟨t, path, back, stack.trans restore, bp.trans base, tg, segment, low, high, no,
    (after _ _ ?_ ?_).trans saved.bp, (after _ _ ?_ ?_).trans saved.link, ?_⟩
  · simpa [BitVec.add_assoc] using env.frame.field 120 8 (by decide)
  · exact DisjointRead.atOffsets _ (by decide)
  · simpa [BitVec.add_assoc] using env.frame.field 128 8 (by decide)
  · exact DisjointRead.atOffsets _ (by decide)
  · intro a n alive outside
    exact (after a n alive (by
      simpa using (free a n alive outside).clear.2.1.storeField 0 248 (by decide))).trans
      (kept a n alive outside)

end BtcLean.Impl.ISA.X86.NewEngine
