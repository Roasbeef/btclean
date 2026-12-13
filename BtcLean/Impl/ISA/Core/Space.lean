import BtcLean.Impl.ISA.Core.Filled

/-!
  # Separating the reader's outputs from its inputs

  The caller gives the reader an independent vector header and a buffer.
  The scratch area, cursor and opcode stores cannot change their contents.
  The reader may fill a prefix of the allocation and update its finish.

  Checked claims:
  * A complete push supplies a bounded length and a readable input span.
  * Failure and ordinary opcodes request zero bytes.
  * The reset, copy and finish stores preserve reads disjoint from the
    outputs. In particular the code and script retain their contents.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

/-- The caller's vector and allocation are separate from each other,
the reader frame, both references, the script and the linked image. -/
structure Space (w : Area) (size : Nat) (vec buf : Word) (cap : Nat)
    (base : Word) (code : Array (BitVec 8)) (p : Word) (bytes : List UInt8) : Prop where
  /-- The frame has room for the scratch area. -/
  room : 24 ≤ size
  /-- The vector is present. -/
  nonnull : vec ≠ 0
  /-- Capacity is representable as a byte count. -/
  small : cap < 2 ^ 64
  /-- The three pointer fields lie outside the reader's other outputs. -/
  header : w.Clear size vec 24
  /-- The backing allocation lies outside those outputs too. -/
  storage : w.Clear size buf cap
  /-- The allocation cannot contain the vector header. -/
  separate : DisjointRead buf cap vec 24
  /-- Header stores preserve the reader. -/
  headerCode : DisjointRead vec 24 base code.size
  /-- Header stores preserve the script. -/
  headerScript : DisjointRead vec 24 p bytes.length
  /-- Payload stores preserve the reader. -/
  bufferCode : DisjointRead buf cap base code.size
  /-- Payload stores preserve the script. -/
  bufferScript : DisjointRead buf cap p bytes.length

/-- A read outside the three parser outputs, vector header and backing
allocation has its original value. -/
def Frame (w : Area) (m out : Memory) (vec buf : Word) (cap : Nat) : Prop :=
  ∀ addr width, w.Away addr width → DisjointRead vec 24 addr width →
    DisjointRead buf cap addr width → readLE out addr width = readLE m addr width

variable {w : Area} {m out heap : Memory} {base p stop vec buf src limit : Word}
  {size cap n k : Nat} {bytes tail : List UInt8} {op : UInt8} {code : Array (BitVec 8)}

/-- A prefix of the writable buffer cannot affect a disjoint read. -/
theorem narrow {a : Word} {j : Nat} (h : DisjointRead buf cap a j) (fit : n ≤ cap) :
    DisjointRead buf n a j := fun i hi => le_trans fit (h i hi)

/-- A shorter destination still avoids the reader's other writes. -/
theorem Space.away (space : Space w size vec buf cap base code p bytes) (fit : n ≤ cap) :
    w.Away buf n := by
  obtain ⟨a, b, c⟩ := space.storage.away space.room
  exact ⟨fun i hi => a i (by omega), fun i hi => b i (by omega), fun i hi => c i (by omega)⟩

/-- A complete push in a represented range fits the signed register
width, and its entire payload comes from the checked script. -/
theorem span (view : ScriptRange m p stop (op :: tail)) (push : Payload op tail k n)
    (fit : n ≤ (tail.drop k).length) :
    n < 2 ^ 31 ∧ ScriptRange m (p + word (1 + k)) stop (tail.drop k) ∧
    1 + k + n ≤ (op :: tail).length ∧ (payload (op :: tail)).length = n := by
  have valid := push.2.1
  have len := view.bound
  rw [List.length_drop] at fit
  have total : 1 + k + n ≤ (op :: tail).length := by simp; omega
  have enough : n ≤ (tail.drop k).length := by rw [List.length_drop]; omega
  refine ⟨by omega, ?_, total, ?_⟩
  · simpa only [Nat.add_comm 1, List.drop_succ_cons] using
      view.drop (show 1 + k ≤ (op :: tail).length by omega)
  · rw [payload, Scan.read, push.2.2.2, ite_eq_left enough]
    exact (List.length_take ..).trans (Nat.min_eq_left enough)

/-- An unsuccessful read or an opcode above PUSHDATA4 returns no bytes. -/
theorem noData {cursor opcode value : Word} (result : ReadResult bytes p cursor opcode value)
    (reason : value = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat) :
    payload bytes = [] := by
  rcases reason with zero | ⟨b, bs, rfl, large⟩
  · cases read : Scan.read bytes with
    | none => rw [payload, read]
    | some pair =>
      rw [ReadResult, read] at result
      exact False.elim (by have eq := zero.symm.trans result.1; contradiction)
  · have ne (x : UInt8) (small : x.toNat ≤ 78) : b ≠ x := by
      intro eq
      rw [eq] at large
      omega
    have width : OpcodeTable.width b = 1 := by
      simp [OpcodeTable.width, Token.directPushLength, Token.lengthFieldSize,
        show ¬ b.toNat ≤ 75 by omega, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
    rw [payload, Scan.read, OpcodeTable.read_of_width_one b bs width]

/-- Resetting and parsing preserve disjoint reads. -/
theorem afterParse (keep : w.Kept (reset w m vec) heap) : Frame w m heap vec buf cap := by
  intro a j safe hdr _
  exact (keep a j safe).trans (((clear_frame (mark w m) vec) a j hdr).trans
    (safe.2.2.read_store _ _))

/-- Copying into an existing buffer preserves the same disjoint reads
as the earlier stores. -/
theorem Frame.afterFill (frame : Frame w m heap vec buf cap)
    (fill : Filled heap out vec buf limit src n) (fit : n ≤ cap) :
    Frame w m out vec buf cap :=
  fun a j safe hdr dst => (fill.read hdr (narrow dst fit)).trans (frame a j safe hdr dst)

/-- The final reference writes preserve disjoint reads. -/
theorem Frame.after (frame : Frame w m heap vec buf cap) (keep : w.Kept heap out) :
    Frame w m out vec buf cap :=
  fun a j safe hdr dst => (keep a j safe).trans (frame a j safe hdr dst)

/-- The reader and the input range retain all of their original bytes. -/
theorem Space.layout (space : Space w size vec buf cap base code p bytes)
    (layout : w.Layout base code m p stop bytes) (frame : Frame w m out vec buf cap) :
    w.Layout base code out p stop bytes := by
  have same {a : Word} {j i : Nat} (safe : w.Away a j) (hdr : DisjointRead vec 24 a j)
      (dst : DisjointRead buf cap a j) (hi : i < j) : out (a + word i) = m (a + word i) := by
    have eq := frame (a + word i) 1 ⟨safe.1.field i 1 (by omega), safe.2.1.field i 1 (by omega),
      safe.2.2.field i 1 (by omega)⟩ (hdr.field i 1 (by omega)) (dst.field i 1 (by omega))
    rw [readByte, readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  exact ⟨layout.1, layout.2.1, fun i hi =>
    (same layout.2.1 space.headerCode space.bufferCode hi).trans (layout.2.2.1 i hi),
    layout.2.2.2.1, layout.2.2.2.2.after fun _ =>
      same layout.2.2.2.1 space.headerScript space.bufferScript⟩

end BtcLean.Impl.ISA.Core.Output
