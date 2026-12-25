import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Runs of RV64 code with many stores to one frame

  Go code spills many words to its frame between two calls. The tactic here
  runs through such stores and through the loads of known words. A long
  routine is split into regions, because a small literal decodes faster.

  Checked claims:
  * A run in a region of a routine is a run of the routine.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {post : State → Prop}

/-- A run that starts at a region may use the small literal of that region.
The start address stays a variable, so that the simplifier does not add it to
the offsets. -/
theorem region_enter {base : Word} {code data : Array (BitVec 8)} {start len : Nat}
    (is : data = region code start len) (whole : Mapped base code m)
    (run : TextAccess p base code.size) (fits : start + len ≤ code.size) (even : start % 2 = 0)
    (go : ∀ site, base + BitVec.ofNat 64 start = site → Mapped site data m →
      TextAccess p site data.size → CheckedArrives p ⟨site + 0, r, m⟩ post) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 start, r, m⟩ post := by
  subst is
  have access : TextAccess p (base + BitVec.ofNat 64 start) (region code start len).size := by
    refine ⟨?_, region_span run.2 fits⟩
    have := run.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h := go _ rfl (region_mapped whole start len) access
  rwa [show base + BitVec.ofNat 64 start + 0 = base + BitVec.ofNat 64 start from
    BitVec.add_zero _] at h

/-- Continue after a block through the stores to a frame and the loads from
it. The facts give the stack pointer and the known words. -/
macro "frame_run " mapped:ident ex:ident read:ident write:ident align:ident
    "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  repeat (
    try simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.reduceNeg, store64, $facts,*]
    first
    | refine ⟨trivial, ?_⟩
    | refine ⟨Spend.rvSlot $read $align (by decide) (by decide) (by decide), ?_⟩
    | (refine putCode $mapped $ex (Spend.rvSlot $write $align (by decide) (by decide)
        (by decide)) fun next => ?_
       clear $mapped
       rename' next => $mapped
       rv_block $mapped))
  try simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.reduceNeg, store64, $facts,*]))

/-- A store to one range leaves a field of a disjoint range alone. -/
theorem _root_.BtcLean.Impl.Btcd.RiscV.DisjointRead.skip {sp b off x v : Word} {size len n k : Nat}
    {m : Memory} (h : DisjointRead sp size b len) (one : off.toNat + n ≤ size)
    (two : x.toNat + k ≤ len) :
    readLE (storeLE n m (sp + off) v) (b + x) k = readLE m (b + x) k := by
  have inner := h.storeField off.toNat n one
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at inner
  have part := inner.field x.toNat k two
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at part
  exact part.read_store m v

/-- The same for a read at the start of the other range. -/
theorem _root_.BtcLean.Impl.Btcd.RiscV.DisjointRead.skip_base {sp b off v : Word}
    {size len n k : Nat} {m : Memory} (h : DisjointRead sp size b len) (one : off.toNat + n ≤ size)
    (two : k ≤ len) : readLE (storeLE n m (sp + off) v) b k = readLE m b k := by
  have eq := h.skip (x := 0) (k := k) (v := v) (m := m) one (by simpa using two)
  simpa using eq

/-- An aligned access at the start of a range. -/
theorem slot_first {allow : Word → Prop} {b : Word} {size : Nat} (n : Nat)
    (span : Span allow b size) (align : b.toNat % 8 = 0) (fits : n ≤ size)
    (width : n = 1 ∨ n = 4 ∨ n = 8) : DataAccess allow b n := by
  have eq := Spend.rvSlot (off := 0) (n := n) span align (by simpa using fits) width
    (Nat.zero_mod _)
  simpa using eq

/-- A single byte is always aligned. -/
theorem byte_access {allow : Word → Prop} {a : Word} (h : allow a) : DataAccess allow a 1 :=
  ⟨Nat.mod_one _, a.isLt, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

set_option hygiene false in
/-- One store to a range outside the frame. -/
macro "row_store " write:term:max align:term:max : tactic => `(tactic| (
  refine putCode mapped ex (Spend.rvSlot $write $align (by decide) (by decide) (by decide))
    fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped))

end BtcLean.Impl.ISA.RV64
