import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The copies of a digest in the hash opcodes on x86-64

  Go copies an array of 32 bytes with two vector moves, and an array of 20 bytes
  with two vector moves that overlap. A hash opcode copies its digest from the
  result slots of the hash function to the new array, and some opcodes copy it
  through their frame first.

  Checked claims:
  * Both moves together copy the whole array and write nothing else.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An array of `wide` bytes at `src` can be copied to `dst`. The frame of the
routine keeps its known words during the copy. -/
structure ArrayCopy (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost : Nat) (src dst : Word)
    (wide : Nat) (m : Memory) : Prop where
  /-- The source can be read. -/
  read : UserSpan p.readable src wide
  /-- The destination can be written. -/
  write : UserSpan p.writable dst wide
  /-- The two arrays are apart. -/
  apart : DisjointRead dst wide src wide
  /-- The frame does not depend on the destination. -/
  keeps : ∀ heap, Changes [(dst, wide)] m heap → Kept p H L sp g depth I start first l cost heap
  /-- The copy frees nothing. -/
  grown : ∀ heap, Changes [(dst, wide)] m heap → H.Grown 0 m heap

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g src dst pc base fs o : Word}
  {s8 d8 s0 d0 : Word} {depth cost wide gap a b : Nat} {I : Word → Prop} {start first m q : Memory}
  {l : Fields} {r : Nat → Word} {f : Flags} {code : Array (BitVec 8)} {post : State → Prop}

/-- A copy within the frame. -/
theorem ArrayCopy.inner (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : src = sp + word a) (from_ : a + wide ≤ L.top) (to_ : L.Fits b wide)
    (order : a + wide ≤ b ∨ b + wide ≤ a)
    (avoid : Avoid l [(b, wide)] L.top) :
    ArrayCopy p H L sp g depth I start first l cost src (sp + word b) wide m := by
  subst at_
  have inside : b + wide ≤ L.top := to_.inside
  have own heap (writes : Changes [(sp + word b, wide)] m heap) :=
    h.frame.own (C := writerAssert) (rs := [(sp + word b, wide)]) inside ⟨_, .head _, .refl _⟩
      writes
  refine ⟨h.get user a wide from_, h.grant user b wide inside, ?_, fun heap writes => ?_,
    fun heap writes => (own heap writes).grown⟩
  · have small := (h.frame.held.base h.frame.held.write).1
    dsimp only at small
    intro i hi
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact h.step (rs := [(b, wide)]) (own heap writes) avoid (by simpa using to_)

/-- A copy from the frame to a new object. -/
theorem ArrayCopy.outer (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : src = sp + word a) (from_ : a + wide ≤ L.top)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o wide m)
    (free : ∀ i, i < wide → ¬H.live first (o + word i)) :
    ArrayCopy p H L sp g depth I start first l cost src o wide m := by
  subst at_
  exact ⟨h.get user a wide from_, user.write own.write, (own.frame h.frame from_).flip,
    fun _ writes => h.object own free writes,
    fun _ writes => (own.own (C := writerAssert) (List.mem_singleton_self _) writes).grown⟩

/-- The first vector move. -/
theorem ArrayCopy.begins (c : ArrayCopy p H L sp g depth I start first l cost src dst wide m)
    (text : Linked p I start (base, code)) (size : gap + 16 = wide) (small : gap ≤ 16)
    (at0 : s0 = src) (at1 : d0 = dst) (at2 : s8 = src + word 8) (at3 : d8 = dst + word 8)
    (run : ∀ q, PieceCopy m q dst src wide (· < 16) → Mapped base code q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.readable s0 16 ∧ UserSpan p.writable d0 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 m d0 (readLE m s0 8)) d8 (readLE m s8 8),
        fs⟩ post := by
  subst size at0 at1 at2 at3
  have one := (PieceCopy.start (m := m) (dst := d0) (src := s0) (n := gap + 16)).move (w := 8)
    (o := 0) c.apart (by decide) (by omega) (by omega)
  have two := one.move (w := 8) (o := 8) c.apart (by decide) (by omega) (by omega)
  have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
  have aside : readLE (storeLE 8 m d0 (readLE m s0 8)) (s0 + word 8) 8 =
      readLE m (s0 + word 8) 8 := by
    have := ((c.apart.storeField 0 8 (by omega)).field 8 8 (by omega)).read_store m (readLE m s0 8)
    rwa [show d0 + BitVec.ofNat 64 0 = d0 from zero _] at this
  rw [zero, zero, aside] at two
  have r0 := c.read.field 0 16 (by omega)
  have w0 := c.write.field 0 16 (by omega)
  rw [zero] at r0 w0
  refine ⟨r0, w0, run _ ⟨two.changes, fun j lt low => two.bytes j lt (by omega)⟩ ?_⟩
  exact text.now (c.keeps _ two.changes).frame

/-- The second vector move. -/
theorem ArrayCopy.ends (c : ArrayCopy p H L sp g depth I start first l cost src dst wide m)
    (text : Linked p I start (base, code)) (size : gap + 16 = wide) (small : gap ≤ 16)
    (half : PieceCopy m q dst src wide (· < 16)) (at0 : s0 = src + word gap)
    (at1 : d0 = dst + word gap) (at2 : s8 = src + word (gap + 8)) (at3 : d8 = dst + word (gap + 8))
    (run : ∀ q', Kept p H L sp g depth I start first l cost q' → H.Grown 0 m q' →
      (∀ i < wide, q' (dst + word i) = m (src + word i)) → Mapped base code q' →
      CheckedArrives p ⟨pc, r, f, q', fs⟩ post) :
    UserSpan p.readable s0 16 ∧ UserSpan p.writable d0 16 ∧
      CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 q d0 (readLE q s0 8)) d8 (readLE q s8 8),
        fs⟩ post := by
  subst size at0 at1 at2 at3
  have one := half.move (w := 8) (o := gap) c.apart (by decide) (by omega) (by omega)
  have two := one.move (w := 8) (o := gap + 8) c.apart (by decide) (by omega) (by omega)
  have aside : readLE (storeLE 8 q (dst + word gap) (readLE q (src + word gap) 8))
      (src + word (gap + 8)) 8 = readLE q (src + word (gap + 8)) 8 :=
    ((c.apart.storeField gap 8 (by omega)).field (gap + 8) 8 (by omega)).read_store _ _
  rw [aside] at two
  refine ⟨c.read.field gap 16 (by omega), c.write.field gap 16 (by omega), ?_⟩
  have kept := c.keeps _ two.changes
  exact run _ kept (c.grown _ two.changes) (fun i lt => two.bytes i lt (by omega))
    (text.now kept.frame)

end BtcLean.Impl.ISA.X86
