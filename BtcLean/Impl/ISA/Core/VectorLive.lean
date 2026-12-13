import BtcLean.Impl.ISA.Core.HeapImage
import BtcLean.Impl.ISA.Core.VectorFrame

/-!
  # Live caller ranges across vector growth

  A caller chooses which bytes its allocator must preserve. Code,
  input, the output references and the reader's local frame must all
  be live. The old buffer may be released. The new allocation must
  avoid all live bytes.

  Checked claims:
  * A fresh buffer avoids the scratch area and both reference writes.
  * A range outside every output retains its mapping through the
    prologue and parsing.
  * The saved caller words are live and lie outside the call slots.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The caller protects its frame, references and script and reserves
the machine-specific slots needed across the two heap calls. -/
structure Live (live : Word → Prop) (w : Area) (size : Nat) (bottom : Word) (slots : Nat)
    (vec p : Word) (len : Nat) : Prop where
  /-- The saved registers and the two spills are live. -/
  stack : Span live w.sp size
  /-- The cursor reference is live. -/
  cursor : Span live w.iter 8
  /-- The opcode reference is live. -/
  opcode : Span live w.dst 4
  /-- The caller's three vector pointers are live. -/
  header : Span live vec 24
  /-- The source bytes are live. -/
  script : Span live p len
  /-- Caller spills and return PC avoid the cursor reference. -/
  cursorSafe : DisjointRead bottom slots w.iter 8
  /-- Caller spills and return PC avoid the opcode reference. -/
  opcodeSafe : DisjointRead bottom slots w.dst 4
  /-- Caller spills and return PC avoid the vector header. -/
  headerSafe : DisjointRead bottom slots vec 24
  /-- Caller spills and return PC avoid the input. -/
  scriptSafe : DisjointRead bottom slots p len
  /-- Caller spills and return PC avoid the saved guard and registers. -/
  saves : DisjointRead bottom slots (w.sp + 24) (size - 24)

/-- Each caller read is protected if it is live, avoids all call slots
and lies outside the entire frame, references, header and old buffer. -/
def Protected (live : Word → Prop) (w : Area) (size : Nat) (bottom : Word) (slots : Nat)
    (vec old : Word) (cap : Nat) (a : Word) (j : Nat) : Prop :=
  Span live a j ∧ DisjointRead bottom slots a j ∧ Outside w size vec old cap a j

/-- This is the memory preserved across the linked reader and both helpers. -/
def Retained (live : Word → Prop) (w : Area) (size : Nat) (bottom : Word) (slots : Nat)
    (vec old : Word) (cap : Nat) (m out : Memory) : Prop :=
  ∀ a j, Protected live w size bottom slots vec old cap a j → readLE out a j = readLE m a j

variable {live readable writable : Word → Prop} {w : Area} {size slots len cap n : Nat}
  {bottom vec p old ptr base off stop : Word} {code : Array (BitVec 8)}
  {m saved heap out : Memory} {bytes : List UInt8}

/-- A fresh allocation lies outside every remaining parser store. -/
theorem Live.away (safe : Live live w size bottom slots vec p len) (room : 24 ≤ size)
    (fresh : Heap.Fresh live readable writable old cap ptr n) : w.Away ptr n :=
  ⟨narrow (fresh.apart safe.stack).flip room, (fresh.apart safe.cursor).flip,
    (fresh.apart safe.opcode).flip⟩

/-- A symbol separate from all outputs keeps every original byte when
the caller registers are saved and the token is parsed. -/
theorem Space.image (space : Space w size vec old cap base code p bytes)
    (frame : Framed m saved w.sp size) (keep : Frame w saved heap vec old cap)
    {pc : Word} {image : Array (BitVec 8)}
    (prior : Heap.Image live bottom slots m pc image)
    (safe : Outside w size vec old cap pc image.size) :
    Heap.Image live bottom slots heap pc image := by
  refine ⟨prior.span, prior.apart, ?_⟩
  intro i hi
  have h := safe.1
  have field : w.Clear size (pc + word i) 1 :=
    ⟨h.1.field i 1 (by omega), h.2.1.field i 1 (by omega), h.2.2.field i 1 (by omega)⟩
  have eq := space.preserved frame keep _ _ ⟨field, safe.2.1.field i 1 (by omega),
    safe.2.2.field i 1 (by omega)⟩
  rw [readByte, readByte] at eq
  exact (show heap (pc + word i) = m (pc + word i) by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq).trans
      (prior.mapped i hi)

/-- The live bytes above the scratch area include the guard and each
saved register. They do not overlap the call slots. -/
theorem Live.slot (safe : Live live w size bottom slots vec p len)
    (above : 24 ≤ off.toNat) (fit : off.toNat + 8 ≤ size) :
    Span live (w.sp + off) 8 ∧ DisjointRead bottom slots (w.sp + off) 8 := by
  have keep := safe.stack.field off.toNat 8 fit
  have sep := safe.saves.field (off.toNat - 24) 8 (by omega)
  have offset : (24 : Word) + word (off.toNat - 24) = off := by
    change word 24 + word (off.toNat - 24) = off
    rw [word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le above]
    simp
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at keep
  rw [BitVec.add_assoc, offset] at sep
  exact ⟨keep, sep⟩

/-- A body that only writes the original buffer preserves every protected read. -/
theorem of_preserved (keep : Preserved w size vec old cap m out) :
    Retained live w size bottom slots vec old cap m out :=
  fun a j safe => keep a j safe.2.2

end BtcLean.Impl.ISA.Core.Output
