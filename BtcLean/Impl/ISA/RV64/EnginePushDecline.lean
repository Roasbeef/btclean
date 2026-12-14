import BtcLean.Impl.ISA.RV64.EnginePushFailure

/-!
  # Returning to the RV64 constructor with a false push-only result

  The locking script matched the active P2SH template. The
  scanner can stop at a non-push or at a truncated push. Only
  the latter path needs the tokenizer's two runtime responses.

  Checked claims:
  * The selected unlocking slice supplies the checked scanner
    without assuming that it parses successfully.
  * The false result reaches the constructor at offset 582 with
    the saved caller link and external live reads intact.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

/-- An unlocking slice available to the scanner, including a
slice with an incomplete final push. -/
structure PushInput (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp g data cap : Word) (sig : List UInt8) : Prop where
  /-- All scanner and ordinary tokenizer accesses are permitted. -/
  access : PushOnly.Access p (pushStack sp) g data sig
  /-- The slice and linked tables miss the constructor frame. -/
  outside : OutsideTables sp 296 data sig.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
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
link and all external live bytes intact. -/
def Declined (live : Word → Prop) (m : Memory) (sp : Word) (r : Nat → Word) (t : State) : Prop :=
  t.pc = btcdRV64NewEngineBase + 582 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
  readLE t.mem sp 8 = r 1 ∧ Preserved live sp 296 m t.mem

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp vm data cap : Word} {sig : List UInt8} {s : State}

/-- A false push-only check reaches the rejection branch after a
direct return or a failed token read and two runtime replies. -/
theorem AtPush.decline (env : Setup p live sp m)
    (call : AtPush p live sp vm m r data (word sig.length) cap s)
    (image : ParserImage p live m sp (r 27)) (scan : PushImage p live m sp)
    (free : StackClear live sp) (space : Span p.writable (child sp) 248)
    (ctx : PushInput p live m sp (r 27) data cap sig)
    (err : PushErrorImage p live protect m sp data sig.length)
    (bad : Script.isPushOnly sig = false)
    (runtime : Next.ErrorRuntime respond protect p.readable s
      (Next.frame (pushStack sp)) (r 27)) :
    ∃ t, ViaPush p respond (pushStack sp) data sig s t ∧ Declined live m sp r t := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, link, stack, thread, ptr, size, capacity, _, _, _, saved, kept⟩ := call
  dsimp only at addr link stack thread ptr size capacity saved kept
  subst pc
  have access : PushOnly.Access p (pushStack sp) (rs 27) (rs 10) sig := by
    rw [ptr, thread]
    exact ctx.access
  have top : rs 2 = pushStack sp + 104 := by
    rw [stack, pushStack, BitVec.add_assoc]
    exact (child_top sp).symm
  have room : (readLE heap (rs 27 + 16) 8).toNat < (pushStack sp).toNat := by
    rw [thread, kept _ _ image.guard image.apart, pushStack, BitVec.toNat_add]
    have bound := space.1
    have guard := image.room
    change _ < ((child sp).toNat + 120) % 2 ^ 64
    omega
  have run := PushOnly.returns_all access (scan.1.after kept).1 (image.next.after kept).1
    (by rw [ptr]; exact err.after image ctx.outside kept) top size (by rw [link]; decide +kernel)
    room (env.after kept).disabled (by
      intro j hj
      rw [ptr]
      exact (kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj))
    (image.afterTables ctx.outside kept) ctx.bound (by rw [capacity]; exact ctx.fits)
    (by rw [capacity]; exact ctx.limit) (respond := respond) (protect := protect)
    (by rw [thread]; exact runtime)
  obtain ⟨t, path, back, rsp, tg, no, caller, stable⟩ := viaPush_of_false run bad
  rw [ptr] at path
  rw [stack] at caller
  refine ⟨t, path, back.trans link, rsp.trans stack, tg.trans thread, no,
    caller.trans (by simpa using saved.link), ?_⟩
  intro a n alive outside
  have clear := (free a n alive outside).2.1.storeField 16 224 (by decide)
  exact (stable a n (alive.mono err.protects) (by rw [pushBottom]; exact clear)).trans
    (kept a n alive outside)

end BtcLean.Impl.ISA.RV64.NewEngine
