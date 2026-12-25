import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemReturn
import BtcLean.Impl.ISA.RV64.EnginePushAccess
import BtcLean.Impl.ISA.RV64.EngineScratch

/-!
# The stack that btcd's NewEngine needs for a P2SH input on RV64

With the witness rule on, btcd's `NewEngine` also looks at the redeem script of a P2SH
input. The calls for this go deeper than its other calls: they use 440 bytes below its
stack pointer.

Checked claims:

* `RedeemStack.scratch`: the calls keep the data of `NewEngine`.
* `RedeemStack.access`: the premises of `NewEngine` give the premises of the search.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.BuildWitness (RedeemAccess frame lowest lowest_at)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m heap : Memory}
  {r : Nat → Word} {sp vm pair data cap a : Word} {n : Nat} {sig : List UInt8}

/-- The lowest byte that the calls write. -/
def deepest (sp : Word) : Word := lowest (frame sp)

/-- It lies 440 bytes below the stack pointer. -/
theorem deepest_at (sp : Word) : deepest sp + 440 = sp := by
  conv_rhs => rw [← BuildWitness.caller sp, ← (lowest_at (frame sp)).1]
  rw [BitVec.add_assoc]
  rfl

/-- The caller provides 440 bytes of stack below the stack pointer of `NewEngine`. -/
structure RedeemStack (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (sp : Word) : Prop where
  /-- They can be read. -/
  read : Span p.readable (deepest sp) 440
  /-- They can be written. -/
  write : Span p.writable (deepest sp) 440
  /-- The live bytes outside the frame lie outside them. -/
  free : ∀ a n, Span live a n → DisjointRead sp 296 a n → DisjointRead (deepest sp) 440 a n
  /-- So do the engine and the pair of script headers. -/
  objects : ∀ vm pair t, ViaPair p live respond sp vm pair r m t →
    DisjointRead (deepest sp) 440 vm 440 ∧ DisjointRead (deepest sp) 440 pair 48
  /-- The goroutine has enough stack. -/
  room : (readLE m (r 27 + 16) 8).toNat < (deepest sp + 104).toNat

private theorem deepest_add {i : Nat} (above : 440 ≤ i) :
    deepest sp + BitVec.ofNat 64 i = sp + BitVec.ofNat 64 (i - 440) := by
  conv => rhs; rw [← deepest_at sp]
  rw [BitVec.add_assoc]
  congr 1
  change _ = BitVec.ofNat 64 440 + _
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le above]

/-- The stack below the frame and the frame form one area. -/
theorem deepest_join (low : DisjointRead (deepest sp) 440 a n) (high : DisjointRead sp 296 a n) :
    DisjointRead (deepest sp) 505 a n := by
  apply DisjointRead.flip
  intro i hi
  by_cases below : i < 440
  · exact low.flip i below
  · rw [deepest_add (by omega)]
    exact high.flip (i - 440) (by omega)

/-- The permissions of both parts. -/
theorem deepest_span {q : Word → Prop} (low : Span q (deepest sp) 440) (high : Span q sp 296)
    (pos : 0 < sp.toNat) : Span q (deepest sp) 505 := by
  have top := congrArg BitVec.toNat (deepest_at sp)
  rw [BitVec.toNat_add] at top
  change ((deepest sp).toNat + 440) % 2 ^ 64 = sp.toNat at top
  have first := low.1
  have second := high.1
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases below : i < 440
  · exact low.2 i below
  · rw [deepest_add (by omega)]
    exact high.2 (i - 440) (by omega)

namespace RedeemStack

/-- The calls keep everything that `NewEngine` reads later. -/
theorem scratch (h : RedeemStack p live respond m r sp) {t : State}
    (path : ViaPair p live respond sp vm pair r m t) (engine : Clear sp vm 440)
    (array : Clear sp pair 48) : Scratch live sp vm pair (deepest sp) 505 :=
  ⟨fun a n alive away => deepest_join (h.free a n alive away) away,
    deepest_join (h.objects vm pair t path).1 engine.1,
    deepest_join (h.objects vm pair t path).2 array.1,
    saved_apart (d := 440) (deepest_at sp) (by decide) (by decide)⟩

/-- The stack pointer is not zero, since the parser has memory on both sides of it. -/
private theorem positive (ctx : ParseInput p live m sp (r 27) data cap sig) : 0 < sp.toNat := by
  have low := ctx.access.layout.read.1
  have top := congrArg BitVec.toNat (child_top sp)
  rw [BitVec.toNat_add] at top
  change ((child sp).toNat + 224) % 2 ^ 64 = sp.toNat at top
  omega

/-- `IsPushOnlyScript` and `finalOpcodeData` can run on the input script. -/
theorem access (h : RedeemStack p live respond m r sp) (env : Setup p live sp m)
    (ctx : ParseInput p live m sp (r 27) data cap sig) (image : ParserImage p live m sp (r 27))
    (scanner : PushImage p live m sp)
    (code : Loaded live sp m btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData
      (TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size))
    (kept : Preserved live sp 296 m heap) (short : sig.length ≤ 10000) :
    RedeemAccess p heap (frame sp) (r 27) data cap sig where
  scan := scanner.1.2.1
  take := code.2.1
  next := image.next.2.1
  scanned := (scanner.1.after kept).1
  taken := (code.after kept).1
  parsed := (image.next.after kept).1
  read := deepest_span h.read env.read (positive ctx)
  write := deepest_span h.write env.write (positive ctx)
  aligned := by
    have top := congrArg BitVec.toNat (deepest_at sp)
    rw [BitVec.toNat_add] at top
    change ((deepest sp).toNat + 440) % 2 ^ 64 = sp.toNat at top
    have := env.aligned
    change (deepest sp).toNat % 8 = 0
    omega
  tables := ⟨deepest_join (h.free _ _ ctx.backing ctx.outside.1) ctx.outside.1,
    deepest_join (h.free _ _ image.pointer ctx.outside.2.1) ctx.outside.2.1,
    deepest_join (h.free _ _ image.records ctx.outside.2.2.1) ctx.outside.2.2.1,
    deepest_join (h.free _ _ image.hits ctx.outside.2.2.2) ctx.outside.2.2.2⟩
  guard := ctx.access.guard
  safe := deepest_join (h.free _ _ image.guard image.apart) image.apart
  room := by
    rw [kept _ _ image.guard image.apart]
    exact h.room
  barrier := env.flag
  flag := deepest_join (h.free _ _ env.protectedFlag env.separate) env.separate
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

end BtcLean.Impl.ISA.RV64.NewEngine
