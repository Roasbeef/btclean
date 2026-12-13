import BtcLean.Impl.ISA.Core.VectorLive
import BtcLean.Impl.ISA.Core.Install

/-!
  # The reader frame when a runtime call changes the allocation

  The ordinary parser, allocation and header stores and final reference
  writes each preserve the subset of reads needed at the guard check.

  Checked claims:
  * The returned buffer represents the decoded payload.
  * The reader image and input retain their contents.
  * The caller can recover the saved words and every live disjoint read.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Reads outside the scratch and output writes that also survive both
heap calls. -/
def Kept (live : Word → Prop) (w : Area) (bottom : Word) (slots : Nat)
    (vec old : Word) (cap : Nat) (m out : Memory) : Prop :=
  ∀ a j, Span live a j → DisjointRead bottom slots a j → w.Away a j →
    DisjointRead vec 24 a j → DisjointRead old cap a j → readLE out a j = readLE m a j

variable {live readable writable : Word → Prop} {w : Area} {size slots len cap n k : Nat}
  {bottom vec p old ptr base off stop : Word} {code : Array (BitVec 8)}
  {m saved heap out : Memory} {bytes tail : List UInt8} {op : UInt8}

/-- The ordinary parser, protected call sequence and final header stores
preserve every live disjoint read. -/
theorem installed (parsed : Frame w saved heap vec old cap)
    (runtime : Heap.Preserved live bottom slots heap out) (ptr : Word) (n : Nat) :
    Kept live w bottom slots vec old cap saved (install out vec ptr n) := by
  intro a j span sep safe hdr data
  exact (install_frame out vec ptr n a j hdr).trans <|
    (runtime a j span sep).trans (parsed a j safe hdr data)

/-- Publishing the iterator and opcode leaves the same reads intact. -/
theorem Kept.after (keep : Kept live w bottom slots vec old cap saved heap)
    (final : w.Kept heap out) : Kept live w bottom slots vec old cap saved out :=
  fun a j span sep safe hdr data =>
    (final a j safe).trans (keep a j span sep safe hdr data)

/-- A live symbol and input range retain all their bytes. -/
theorem Kept.layout (keep : Kept live w bottom slots vec old cap saved out)
    (space : Space w size vec old cap base code p bytes)
    (safe : Live live w size bottom slots vec p bytes.length)
    (image : Heap.Image live bottom slots saved base code)
    (before : w.Layout base code saved p stop bytes) :
    w.Layout base code out p stop bytes := by
  have same {a : Word} {j i : Nat} (span : Span live a j) (sep : DisjointRead bottom slots a j)
      (away : w.Away a j) (hdr : DisjointRead vec 24 a j) (dst : DisjointRead old cap a j)
      (hi : i < j) : out (a + word i) = saved (a + word i) := by
    have eq := keep _ _ (span.field i 1 (by omega)) (sep.field i 1 (by omega))
      ⟨away.1.field i 1 (by omega), away.2.1.field i 1 (by omega), away.2.2.field i 1 (by omega)⟩
      (hdr.field i 1 (by omega)) (dst.field i 1 (by omega))
    rw [readByte, readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact ⟨before.1, before.2.1, fun i hi =>
    (same image.span image.apart before.2.1 space.headerCode space.bufferCode hi).trans
      (image.mapped i hi), before.2.2.2.1, before.2.2.2.2.after fun _ =>
        same safe.script safe.scriptSafe before.2.2.2.1 space.headerScript space.bufferScript⟩

/-- The two final stores see the original iterator and invalid opcode
after the copy and the three header stores. -/
theorem Live.fields (safe : Live live w size bottom slots vec p len)
    (header : w.Away vec 24) (runtime : Heap.Preserved live bottom slots heap out)
    (fields : w.Fields saved heap base 0xff) (ptr : Word) (n : Nat) :
    w.Fields (install out vec ptr n) (install out vec ptr n) base 0xff := by
  have frame := install_frame out vec ptr n
  exact ⟨fun _ _ _ => rfl, (frame _ _ header.2.1.flip).trans <|
    (runtime _ _ safe.cursor safe.cursorSafe).trans fields.2.1,
    (frame _ _ header.2.2.flip).trans <|
      (runtime _ _ safe.opcode safe.opcodeSafe).trans fields.2.2⟩

/-- With the checked source span, the new vector exposes precisely the
bytes returned by the token parser. -/
theorem grown_data (view : ScriptRange heap (p + word (1 + k)) stop (tail.drop k))
    (push : Payload op tail k n) (fit : n ≤ (tail.drop k).length)
    (apart : DisjointRead vec 24 ptr n)
    (content : ∀ i, i < n → out (ptr + word i) = heap (p + word (1 + k) + word i)) :
    Holds (install out vec ptr n) vec ptr (ptr + word n) (payload (op :: tail)) := by
  have chosen : payload (op :: tail) = (tail.drop k).take n := by
    rw [payload, Scan.read, push.2.2.2, ite_eq_left fit]
  rw [chosen]
  have lenEq : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fit]
  have present := install_holds (m := out) (data := (tail.drop k).take n)
    (by rw [lenEq]; exact apart : DisjointRead vec 24 ptr ((tail.drop k).take n).length)
    (by
      intro i hi
      rw [content i (by omega), view.contents i (by omega), List.getElem_take])
  rwa [lenEq] at present

/-- Every saved word above the scratch region survives allocation and
the new vector stores. -/
theorem Kept.slot (keep : Kept live w bottom slots vec old cap saved out)
    (entry : w.Entry size base code m p stop bytes)
    (space : Space w size vec old cap base code p bytes)
    (safe : Live live w size bottom slots vec p bytes.length)
    (above : 24 ≤ off.toNat) (fit : off.toNat + 8 ≤ size) :
    readLE out (w.sp + off) 8 = readLE saved (w.sp + off) 8 := by
  obtain ⟨span, sep⟩ := safe.slot above fit
  have hdr := space.header.1.flip.field off.toNat 8 fit
  have data := space.storage.1.flip.field off.toNat 8 fit
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hdr data
  exact keep _ _ span sep (entry.above above fit) hdr data

/-- The prologue and entire body preserve the caller's protected reads. -/
theorem Kept.retained (keep : Kept live w bottom slots vec old cap saved out)
    (frame : Framed m saved w.sp size) (room : 24 ≤ size) :
    Retained live w size bottom slots vec old cap m out :=
  fun a j h => (keep _ _ h.1 h.2.1 (h.2.2.1.away room) h.2.2.2.1 h.2.2.2.2).trans
    (frame a j h.2.2.1.1)

end BtcLean.Impl.ISA.Core.Output
