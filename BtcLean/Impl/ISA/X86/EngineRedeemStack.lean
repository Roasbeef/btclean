import BtcLean.Impl.ISA.X86.BuildWitnessRedeemAccess
import BtcLean.Impl.ISA.X86.EnginePushAccess
import BtcLean.Impl.ISA.X86.EngineScratch
import BtcLean.Impl.ISA.X86.EngineWitnessCode

/-!
  # The stack of btcd's NewEngine for a P2SH input under the witness rule on x86-64

  NewEngine looks for a witness program in the redeem script. The calls for this go
  392 bytes below its stack pointer, which is deeper than the calls of its other
  paths.

  Checked claims:
  * The calls keep the engine, both script headers and the saved words of
    NewEngine.
  * The functions that find the redeem script can run on the input script.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.BuildWitness (RedeemAccess frame lowest lowest_at)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m heap : Memory}
  {r : Nat → Word} {sp fs vm pair data cap a : Word} {n : Nat} {f : Flags} {sig : List UInt8}

/-- The caller provides 392 bytes of stack below the stack pointer of NewEngine. -/
structure RedeemStack (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (sp fs : Word) : Prop where
  /-- They can be read. -/
  read : UserSpan p.readable (lowest sp) 392
  /-- They can be written. -/
  write : UserSpan p.writable (lowest sp) 392
  /-- The live bytes outside the frame lie outside them. -/
  free : ∀ a n, Span live a n → DisjointRead sp 296 a n → DisjointRead (lowest sp) 392 a n
  /-- So do the engine and the pair of script headers. -/
  objects : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
    DisjointRead (lowest sp) 392 vm 440 ∧ DisjointRead (lowest sp) 392 pair 48
  /-- The goroutine has enough stack. -/
  room : (readLE m (r 14 + 16) 8).toNat < (lowest sp + 40).toNat

private theorem lowest_add {i : Nat} (above : 392 ≤ i) :
    lowest sp + BitVec.ofNat 64 i = sp + BitVec.ofNat 64 (i - 392) := by
  conv => rhs; rw [← (lowest_at sp).1]
  rw [BitVec.add_assoc]
  congr 1
  change _ = BitVec.ofNat 64 392 + _
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le above]

/-- The stack below the frame and the frame form one area. -/
theorem lowest_join (low : DisjointRead (lowest sp) 392 a n) (high : DisjointRead sp 296 a n) :
    DisjointRead (lowest sp) 457 a n := by
  apply DisjointRead.flip
  intro i hi
  by_cases below : i < 392
  · exact low.flip i below
  · rw [lowest_add (by omega)]
    exact high.flip (i - 392) (by omega)

/-- The permissions of both parts. -/
theorem lowest_span {q : Word → Prop} (low : UserSpan q (lowest sp) 392)
    (high : UserSpan q sp 296) :
    UserSpan q (lowest sp) 457 := by
  have top := congrArg BitVec.toNat (lowest_at sp).1
  rw [BitVec.toNat_add] at top
  change ((lowest sp).toNat + 392) % 2 ^ 64 = sp.toNat at top
  have first := low.1
  have second := high.1
  have user := (low.2 0 (by decide)).1
  rw [show lowest sp + BitVec.ofNat 64 0 = lowest sp from BitVec.add_zero _] at user
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases below : i < 392
  · exact low.2 i below
  · rw [lowest_add (by omega)]
    exact high.2 (i - 392) (by omega)

namespace RedeemStack

/-- The calls keep everything that NewEngine reads later. -/
theorem scratch (h : RedeemStack p live respond m r f sp fs) {t : State}
    (path : ViaPair p live respond sp fs vm pair r f m t) (engine : Clear sp vm 440)
    (array : Clear sp pair 48) : Scratch live sp vm pair (lowest sp) 457 :=
  ⟨fun a n alive away => lowest_join (h.free a n alive away) away,
    lowest_join (h.objects vm pair t path).1 engine.1,
    lowest_join (h.objects vm pair t path).2 array.1,
    saved_apart (d := 392) (lowest_at sp).1 (by decide) (by decide)⟩

/-- IsPushOnlyScript and finalOpcodeData can run on the input script. -/
theorem access (h : RedeemStack p live respond m r f sp fs) (env : Setup p live sp m)
    (ctx : ParseInput p live m sp (r 14) data cap sig) (image : ParserImage p live m sp (r 14))
    (scanner : PushImage p live m sp) (code : WitnessCode p live m sp)
    (kept : Preserved live sp 296 m heap) (short : sig.length ≤ 10000) :
    RedeemAccess p heap sp (r 14) data cap sig where
  scan := scanner.1.2.1
  take := code.last.2.1
  next := image.next.2.1
  scanned := (scanner.1.after kept).1
  taken := (code.last.after kept).1
  parsed := (image.next.after kept).1
  read := lowest_span h.read env.read
  write := lowest_span h.write env.write
  tables := ⟨lowest_join (h.free _ _ ctx.backing ctx.outside.1) ctx.outside.1,
    lowest_join (h.free _ _ image.pointer ctx.outside.2.1) ctx.outside.2.1,
    lowest_join (h.free _ _ image.records ctx.outside.2.2.1) ctx.outside.2.2.1,
    lowest_join (h.free _ _ image.hits ctx.outside.2.2.2) ctx.outside.2.2.2⟩
  guard := ctx.access.guard
  safe := lowest_join (h.free _ _ image.guard image.apart) image.apart
  room := by
    rw [kept _ _ image.guard image.apart]
    exact h.room
  barrier := env.flag
  flag := lowest_join (h.free _ _ env.protectedFlag env.separate) env.separate
  disabled := (env.after kept).disabled
  lookup := ctx.access.lookup
  opcode := scanner.2
  live := image.afterTables ctx.outside kept
  contents := fun i hi => (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)
  script := by
    by_cases none : sig.length = 0
    · rw [none]
      exact ⟨by have := data.isLt; omega, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · exact (ctx.access.lookup 0 (by omega)).2.2.1
  short := by omega
  fits := ⟨ctx.fits, ctx.limit⟩

end RedeemStack

end BtcLean.Impl.ISA.X86.NewEngine
