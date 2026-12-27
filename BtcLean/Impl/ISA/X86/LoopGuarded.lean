import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.LoopRuntime

/-!
  # The contracts of btcd's script loop with a guarded heap on x86-64

  The theorem about the loop needs a valid assertion cache in every memory that
  has room for one opcode. The guarded view of a heap has this property.

  Checked claims:
  * If a library meets all contracts of the loop for a heap, it also meets them
    for the guarded view of this heap.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap (guarded_le guarded_iff guarded_drop)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {H : GoHeap} {f : Fees} {I : Word → Prop}
  {start : Memory} {s : State} {d fee depth slots wide : Nat} {base : Word}
  {code : Array (BitVec 8)} {result post : State → Prop}

/-- The guarded view of the heap. -/
local notation "G" => GoHeap.guarded H writerAssert p

private theorem weaken (h : Answers lib s result) (next : ∀ t, result t → post t) :
    Answers lib s post := ⟨h.1, h.2.1, fun t reply => next t (h.2.2 t reply)⟩

private theorem serve {out : State → Prop} (h : Served p lib result s)
    (next : ∀ t, result t → out t) : Served p lib out s := h.mono fun t => next t

private theorem unguard (e : GoEnter p G depth slots base code I start s) :
    GoEnter p H depth slots base code I start s := ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

private theorem made {n : Nat} {t : State} (h : GoType.Made p H n s t) : GoType.Made p G n s t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.guarded⟩

private theorem fresh {o : Word} {n : Nat} {m heap : Memory} (h : New p H o n m heap) :
    New p G o n m heap := ⟨h.read, h.write, h.free, h.live⟩

private theorem shas (h : ShaCalls p lib H d fee) : ShaCalls p lib G d fee where
  write I start msg input s e sink h1 h2 h3 source h4 h5 :=
    weaken (h.write I start msg input s (unguard e) sink.unguard h1 h2 h3
      (guarded_source ▸ source) h4 h5) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  sum I start msg s e sink h1 h2 room :=
    weaken (h.sum I start msg s (unguard e) sink.unguard h1 h2 (room.trans guarded_le))
      fun _ ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ => ⟨r1, r2, r3, r4, r5, r6, r7, r8.guarded⟩
  single I start input s e h1 h2 h3 source h4 :=
    weaken (h.single I start input s (unguard e) h1 h2 h3 (guarded_source ▸ source) h4)
      fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  assertion I start s e h1 h2 cached room :=
    weaken (h.assertion I start s (unguard e) h1 h2 (guarded_iff.mp cached)
      (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

private theorem pool (h : Wire.Pool p lib H d) : Wire.Pool p lib G d where
  recv I start s e h1 h2 own := weaken (h.recv I start s (unguard e) h1 h2 own.unguard)
    fun _ ⟨r1, r2, r3⟩ => ⟨r1, r2.imp_right fun ⟨x, y, z⟩ => ⟨x, fresh y, z⟩, r3.guarded⟩
  send I start b s e h1 h2 source h3 h4 h5 own :=
    weaken (h.send I start b s (unguard e) h1 h2 (guarded_source ▸ source) h3 h4 h5 own.unguard)
      fun _ r => ⟨r.1, r.2.guarded⟩

private theorem parses {answer : List UInt8 → Bool}
    (h : SigParse.Parses p lib H d fee I start base code answer) :
    SigParse.Parses p lib G d fee I start base code answer :=
  fun bytes s e slice short room => serve (h bytes s (unguard e) (guarded_reads ▸ slice) short
    (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

private theorem routine {c : Word × Array (BitVec 8)} {hash : List UInt8 → List UInt8}
    (h : HashRoutine p lib H I start c wide d fee hash) :
    HashRoutine p lib G I start c wide d fee hash :=
  fun s bytes e h1 h2 h3 source h4 h5 room => serve (h s bytes (unguard e) h1 h2 h3
    (guarded_source ▸ source) h4 h5 (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

private theorem signs {pf sf cf af : Nat} (h : OpCheckSig.Calls p lib H d pf sf cf af I start) :
    OpCheckSig.Calls p lib G d pf sf cf af I start where
  copies I start s e := h.copies I start s (unguard e)
  compares I start s a b e := h.compares I start s a b (unguard e)
  slices k len cap I start s e h1 h2 h3 h4 h5 h6 h7 room :=
    weaken (h.slices k len cap I start s (unguard e) h1 h2 h3 h4 h5 h6 h7 (room.trans guarded_le))
      fun _ ⟨r1, r2, r3⟩ => ⟨r1, ⟨fresh r2.toNew, r2.lined, r2.zero⟩, r3.guarded⟩
  makes k I start s e h1 h2 h3 room :=
    weaken (h.makes k I start s (unguard e) h1 h2 h3 (room.trans guarded_le)) fun _ => made
  targets I start s e h1 h2 h3 room :=
    weaken (h.targets I start s (unguard e) h1 h2 h3 (room.trans guarded_le)) fun _ => made
  boxes I start x ptr len s e h1 h2 h3 source h4 room :=
    weaken (h.boxes I start x ptr len s (unguard e) h1 h2 h3 (guarded_source ▸ source) h4
      (room.trans guarded_le)) fun _ ⟨r1, ⟨r2, r3, r4⟩, r5⟩ => ⟨r1, ⟨r2, fresh r3, r4⟩, r5.guarded⟩
  sha := { shas h.sha.toShaCalls with silent := h.sha.silent }
  pool := pool h.pool
  keys := parses h.keys
  signatures := parses h.signatures
  verifies key der msg s e a b c h1 h2 h3 room :=
    serve (h.verifies key der msg s (unguard e) (guarded_reads ▸ a) (guarded_reads ▸ b)
      (guarded_reads ▸ c) h1 h2 h3 (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩
  classifies s e known h1 h2 h3 own room :=
    serve (h.classifies s (unguard e) (by
      unfold KnownError at known ⊢
      rwa [guarded_source] at known) h1 h2 h3 own.unguard (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

/-- The contracts of the loop hold for the guarded view of the heap. -/
theorem Runtime.guarded (h : Runtime p lib H f) :
    Runtime p lib (H.guarded writerAssert p) f where
  signing I m := signs (h.signing I m)
  joins I start s e h1 h2 h3 room :=
    weaken (h.joins I start s (unguard e) h1 h2 h3 (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.guarded⟩
  joinsFour I start s e h1 h2 h3 h4 h5 room :=
    weaken (h.joinsFour I start s (unguard e) h1 h2 h3 h4 h5 (room.trans guarded_le))
      fun _ r => ⟨r.1, r.2.guarded⟩
  grows n I start s e h1 h2 h3 h4 h5 h6 h7 source room :=
    weaken (h.grows n I start s (unguard e) h1 h2 h3 h4 h5 h6 h7 (guarded_source ▸ source)
      fun k more wide le => (room k more wide le).trans guarded_le)
      fun _ ⟨r1, r2, cap, r3, r4, r5⟩ =>
        ⟨r1, r2, cap, r3, ⟨r4.size, r4.wide, r4.lined, r4.read, r4.write, r4.free, r4.live,
          r4.copied, ⟨r4.grown.live, guarded_drop r4.grown.room r5.cached⟩⟩, r5.guarded⟩
  hashes := {
    create := fun I start s e h1 h2 room =>
      weaken (h.hashes.create I start s (unguard e) h1 h2 (room.trans guarded_le)) fun _ => made
    ripemd := fun I start => routine (h.hashes.ripemd I start)
    sha1 := fun I start => routine (h.hashes.sha1 I start) }
  sums := shas h.sums
  hash160 I start s bytes e h1 h2 h3 source h4 room :=
    weaken (h.hash160 I start s bytes (unguard e) h1 h2 h3 (guarded_source ▸ source) h4
      (room.trans guarded_le)) fun _ r => ⟨r.1, r.2.1, r.2.2.guarded⟩

end BtcLean.Impl.ISA.X86.Loop
