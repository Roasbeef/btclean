import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.GoMove

/-!
  # The copy of a 20-byte array on x86-64

  Go copies an array of 20 bytes with two moves of 16 bytes that overlap.

  Checked claims:
  * Both moves together copy all 20 bytes and write nothing else.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp o base : Word} {depth top : Nat} {I : Word → Prop}
  {m : Memory} {code : Array (BitVec 8)}

/-- The memory after the second move. -/
def lastMoved (m : Memory) (src dst : Word) : Memory :=
  storeLE 8 (storeLE 8 m (dst + 4) (readLE m (src + 4) 8)) (dst + (4 + 8))
    (readLE m (src + (4 + 8)) 8)

/-- A read of the source is the same after a store to the object. -/
private theorem aside (apart : DisjointRead o 20 sp 20) (m : Memory) (a b : Nat) (v : Word)
    (one : a + 8 ≤ 20) (two : b + 8 ≤ 20) :
    readLE (storeLE 8 m (o + BitVec.ofNat 64 a) v) (sp + BitVec.ofNat 64 b) 8 =
      readLE m (sp + BitVec.ofNat 64 b) 8 :=
  ((apart.storeField a 8 one).field b 8 two).read_store _ _

/-- The two moves copy the array. -/
theorem copied (apart : DisjointRead o 20 sp 20) (m : Memory) :
    Changes [(o, 20)] m (lastMoved (halfMoved m sp o) sp o) ∧
      ∀ i, i < 20 → lastMoved (halfMoved m sp o) sp o (o + word i) = m (sp + word i) := by
  have zero (x : Word) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x
  have a := (PieceCopy.start (m := m) (dst := o) (src := sp) (n := 20)).moveTop (w := 8) apart
    (by decide) (by decide) (by decide)
  have b := a.moveAt apart (w := 8) (by decide) (by decide) 8 (by decide)
  have s1 := aside apart m 0 8 (readLE m sp 8) (by decide) (by decide)
  rw [zero] at s1
  rw [show sp + (8 : Word) = sp + BitVec.ofNat 64 8 from rfl, s1] at b
  change PieceCopy m (halfMoved m sp o) o sp 20 _ at b
  have c := b.moveAt apart (w := 8) (by decide) (by decide) 4 (by decide)
  have d := c.moveAt apart (w := 8) (by decide) (by decide) (4 + 8) (by decide)
  have s2 := aside apart (halfMoved m sp o) 4 12 (readLE (halfMoved m sp o) (sp + 4) 8)
    (by decide) (by decide)
  rw [show sp + ((4 : Word) + 8) = sp + BitVec.ofNat 64 12 from rfl,
    show o + (4 : Word) = o + BitVec.ofNat 64 4 from rfl, s2] at d
  change PieceCopy m (lastMoved (halfMoved m sp o) sp o) o sp 20 _ at d
  refine ⟨d.changes, fun i lt => d.bytes i lt ?_⟩
  simp only [BitVec.reduceToNat, BitVec.reduceAdd]
  omega

/-- The accesses of both moves are permitted. -/
theorem copy_access {g : Word} {start : Memory} (user : Canonical p)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o 20 m) (fits : 20 ≤ top) :
    (UserSpan p.readable sp 16 ∧ UserSpan p.writable o 16) ∧
      UserSpan p.readable (sp + 4) 16 ∧ UserSpan p.writable (o + 4) 16 := by
  have write := user.write own.write
  have get (off : Nat) (le : off + 16 ≤ 20) : UserSpan p.readable (sp + word off) 16 :=
    user.read (f.held.high f.held.read (by dsimp only; omega))
  refine ⟨⟨?_, by simpa using write.field 0 16 (by decide)⟩, get 4 (by decide),
    write.field 4 16 (by decide)⟩
  simpa [word] using get 0 (by decide)

/-- The copy does not touch code. -/
theorem copied_code (user : Canonical p) (own : GoOwned p H ⟨sp, depth, top⟩ I o 20 m)
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size) :
    Mapped base code (halfMoved m sp o) ∧ Mapped base code (lastMoved (halfMoved m sp o) sp o) := by
  have write (off : Nat) (small : off + 8 ≤ 20) : UserSpan p.writable (o + word off) 8 :=
    user.write (own.write.field off 8 small)
  have w0 := write 0 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero o] at w0
  have half : Mapped base code (halfMoved m sp o) :=
    (mapped.afterStore 8 _ (Execute.missesText w0 ex)).afterStore 8 _
      (Execute.missesText (write 8 (by decide)) ex)
  refine ⟨half, ?_⟩
  generalize halfMoved m sp o = q at half
  exact (half.afterStore 8 _ (Execute.missesText (write 4 (by decide)) ex)).afterStore 8 _
    (Execute.missesText (write 12 (by decide)) ex)

end BtcLean.Impl.ISA.X86.PayToHash
