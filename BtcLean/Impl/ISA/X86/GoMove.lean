import BtcLean.Impl.ISA.X86.HashDriverRun

/-!
  # A move of 32 bytes from the frame to an object on x86-64

  The compiled Go code copies a hash with two pairs of vector moves. The first
  store does not change the source of the second load, because the object lies
  outside the frame.

  Checked claims:
  * The two stores leave the 32 bytes of the source in the object.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (copyFields copyFields_span)

variable {p : Permissions} {H : GoHeap} {sp g o base : Word} {depth top : Nat} {I : Word → Prop}
  {start m : Memory} {code : Array (BitVec 8)}

/-- The memory after the first move. -/
def halfMoved (m : Memory) (src dst : Word) : Memory :=
  storeLE 8 (storeLE 8 m dst (readLE m src 8)) (dst + 8) (readLE m (src + 8) 8)

/-- The memory after both moves. -/
def moved (m : Memory) (src dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (halfMoved m src dst) (dst + 16) (readLE m (src + 16) 8)) (dst + (16 + 8))
    (readLE m (src + (16 + 8)) 8)

private theorem zero (x : Word) : x + word 0 = x := BitVec.add_zero x

/-- Both moves write only the object, and it holds the bytes of the source. -/
theorem moved_bytes (m : Memory) (src dst : Word) : Changes [(dst, 32)] m (moved m src dst) ∧
    ShaReply.argument (moved m src dst) dst 32 = ShaReply.argument m src 32 := by
  have same : moved m src dst = copyFields m src dst 4 := by
    simp only [moved, halfMoved, copyFields, Nat.mul_zero, zero]
    rfl
  rw [same]
  exact ⟨.framed (copyFields_span _ _ _ 4 4 (by decide) (by decide)) (List.mem_singleton_self _),
    HashDriver.copied _ _ _⟩

/-- The four accesses are permitted. -/
theorem move_access (user : Canonical p) (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o 32 m) (fits : 32 ≤ top) :
    UserSpan p.readable sp 16 ∧ UserSpan p.writable o 16 ∧ UserSpan p.readable (sp + 16) 16 ∧
      UserSpan p.writable (o + 16) 16 := by
  have read (off : Nat) (small : off + 16 ≤ 32) : UserSpan p.readable (sp + word off) 16 :=
    user.read (f.held.high f.held.read (by dsimp only; omega))
  have write (off : Nat) (small : off + 16 ≤ 32) : UserSpan p.writable (o + word off) 16 :=
    user.write (own.write.field off 16 small)
  have r0 := read 0 (by decide)
  have w0 := write 0 (by decide)
  rw [zero] at r0 w0
  exact ⟨r0, w0, read 16 (by decide), write 16 (by decide)⟩

/-- The first move keeps the second half of the source. -/
theorem halfMoved_read (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (own : GoOwned p H ⟨sp, depth, top⟩ I o 32 m) (fits : 32 ≤ top) :
    readLE (halfMoved m sp o) (sp + 16) 8 = readLE m (sp + 16) 8 ∧
      readLE (halfMoved m sp o) (sp + (16 + 8)) 8 = readLE m (sp + (16 + 8)) 8 := by
  have far (a b : Nat) (fits : a + 8 ≤ 32) (fits' : b + 8 ≤ 32) (m : Memory) (w : Word) :
      readLE (storeLE 8 m (o + word a) w) (sp + word b) 8 = readLE m (sp + word b) 8 :=
    ((own.frame f (off := b) (l := 8) (by dsimp only; omega)).field a 8 fits).flip.read_store m w
  have next (b : Nat) (small : b + 8 ≤ 32) :
      readLE (halfMoved m sp o) (sp + word b) 8 = readLE m (sp + word b) 8 := by
    refine (far 8 b (by decide) small _ _).trans ?_
    have a := far 0 b (by decide) small m (readLE m sp 8)
    rwa [zero] at a
  exact ⟨next 16 (by decide), next 24 (by decide)⟩

/-- The first move keeps the code. -/
theorem halfMoved_code (user : Canonical p) (own : GoOwned p H ⟨sp, depth, top⟩ I o 32 m)
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size) :
    Mapped base code (halfMoved m sp o) := by
  have write (off : Nat) (small : off + 8 ≤ 32) : UserSpan p.writable (o + word off) 8 :=
    user.write (own.write.field off 8 small)
  have w0 := write 0 (by decide)
  rw [zero] at w0
  exact (mapped.afterStore 8 _ (Execute.missesText w0 ex)).afterStore 8 _
    (Execute.missesText (write 8 (by decide)) ex)

/-- Both moves keep the linked code. -/
theorem moved_code (user : Canonical p) (own : GoOwned p H ⟨sp, depth, top⟩ I o 32 m)
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size) :
    Mapped base code (moved m sp o) := by
  have write (off : Nat) (small : off + 8 ≤ 32) : UserSpan p.writable (o + word off) 8 :=
    user.write (own.write.field off 8 small)
  exact ((halfMoved_code user own mapped ex).afterStore 8 _
    (Execute.missesText (write 16 (by decide)) ex)).afterStore 8 _
    (Execute.missesText (write 24 (by decide)) ex)

end BtcLean.Impl.ISA.X86
