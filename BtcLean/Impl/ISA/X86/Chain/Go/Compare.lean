import BtcLean.Impl.ISA.RV64.Chain.Go.Text
import BtcLean.Impl.ISA.X86.Chain.Go.BlockLibrary

/-!
  # Comparing the inputs of a Go function on x86-64

  The block checks compare hashes and scripts with `memequal`. Both sides are
  inputs, so the result is about the byte strings that they stand for.

  Checked claims:
  * `Ready.inputs`: every caller leaves the inputs alone.
  * `BlockLibrary.texts`: `memequal` compares two byte strings.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l l' : List (Word × Nat)}
  {depth cost : Nat} {f : Flags} {fs : Word}

/-- Every caller leaves the inputs alone. -/
theorem Ready.inputs (ready : Ready G S r m rs l depth cost) (own : ∀ s ∈ l', Within S.I s) :
    Ready G S r m rs l' depth cost := { ready with
  shown := fun s mem x hit => ⟨ready.world.live x (own s mem x hit),
    ready.world.plain x (own s mem x hit),
    (ready.world.off x (own s mem x hit)).imp_right ready.stack.high.trans⟩
  separate := by
    have able := ready.able
    have old := ready.separate
    clear ready
    induction rs with
    | nil => trivial
    | cons r rs ih =>
      refine ⟨fun s mem x hit other => ?_, ih (fun s mem => able s (.tail _ mem)) old.2⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact old.1 s (List.mem_append_left _ mem) x hit other
      · exact (able r (.head _) x hit).2.2 (own s mem x other) }

/-- A result in AL stays the same when the caller moves it as a word of 32
bits. -/
theorem low_byte (x : Word) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The same when the caller negates it. -/
theorem flip_byte (x : Word) :
    (((x.setWidth 32) ^^^ 1#32).setWidth 64).setWidth 8 = x.setWidth 8 ^^^ 1#8 := by
  have one : (1#32).setWidth 64 = 1#64 := by decide
  have one' : (1#64).setWidth 8 = 1#8 := by decide
  rw [BitVec.setWidth_xor, BitVec.setWidth_xor, low_byte, one, one']

/-- `memequal` compares two byte strings of the same length. -/
theorem BlockLibrary.texts (lib : BlockLibrary G) (x y : List UInt8)
    (ready : Ready G S r m [] [] G.deep 0) (size : r 1 = BitVec.ofNat 64 x.length)
    (small : x.length < 2 ^ 32) (one : Text G.base S (r 0) x) (two : Text G.base S (r 3) y)
    (same : y.length = x.length) :
    Leads G.p G.lib ⟨0x4037a0#64, r, f, m, fs⟩
      (Returned G ⟨0x4037a0#64, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 = if x = y then 1#8 else 0#8) := by
  have still := ready.world.still
  have own' : Within S.I (r 3, x.length) := by rw [← same]; exact two.own
  have shown' : Shown (reads G.p) 1 (r 3, x.length) := by rw [← same]; exact two.shown
  have eq : (∀ i < x.length, m (r 0 + BitVec.ofNat 64 i) = m (r 3 + BitVec.ofNat 64 i)) ↔
      x = y := by
    have left i (lt : i < x.length) : m (r 0 + BitVec.ofNat 64 i) = x[i].toBitVec :=
      (still _ (one.own _ (hits_offset (by omega)))).trans (one.value i lt)
    have right i (lt : i < y.length) : m (r 3 + BitVec.ofNat 64 i) = y[i].toBitVec :=
      (still _ (two.own _ (hits_offset (by omega)))).trans (two.value i lt)
    refine ⟨fun h => List.ext_getElem same.symm fun i a b => ?_, fun h i lt => ?_⟩
    · exact UInt8.toBitVec_inj.mp ((left i a).symm.trans ((h i a).trans (right i b)))
    · subst h
      exact (left i lt).trans (right i lt).symm
  simp only [← eq]
  refine lib.memequal S r f m fs x.length (ready.inputs ?_) size small one.shown shown'
  rintro s (_ | ⟨_, _ | ⟨_, mem⟩⟩)
  · exact one.own
  · exact own'
  · cases mem

end BtcLean.Impl.ISA.X86.Go
