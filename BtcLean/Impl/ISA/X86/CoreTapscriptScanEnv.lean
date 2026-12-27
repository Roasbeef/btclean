import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CoreIsOpSuccess
import BtcLean.Impl.ISA.X86.CoreTapscriptScanRoom
import BtcLean.Impl.ISA.X86.ScriptHashObject
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # What the OP_SUCCESS scan keeps on x86-64

  The scan writes only the iterator, the opcode and the stack below the
  frame. So the code, the stack guard, the script and the other variables
  of ExecuteWitnessScript do not change.

  Checked claims:
  * These facts survive every run that writes only to those slots.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (ScriptAt)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {fs sp guard obj data err w first last : Word} {code : List UInt8}

/-- The slots that the scan writes, relative to the frame. -/
def scanSlots : List (Word × Nat) := [(18446744073709551520#64, 96), (56#64, 8), (52#64, 4)]

/-- The variables of ExecuteWitnessScript that the scan reads. -/
def scanCells (err w first last : Word) : List (Word × Nat × Word) :=
  [(24#64, 8, err), (32#64, 4, w), (64#64, 8, first), (72#64, 8, last)]

/-- What does not change while the scan runs. -/
structure ScanEnv (p : Permissions) (fs guard sp obj data err w first last : Word)
    (code : List UInt8) (m : Memory) : Prop where
  /-- The witness functions are mapped. -/
  linked : Witness.Linked p m
  /-- The reader is mapped. -/
  reader : CheckSig.Linked p m
  /-- The test for OP_SUCCESS is mapped. -/
  test : TestLinked p m
  /-- The guard has its value. -/
  canary : readLE m (fs + 40#64) 8 = guard
  /-- The script. -/
  script : ScriptAt p m obj data code 4000000
  /-- The variables. -/
  cells : Cells m sp (scanCells err w first last)

/-- A slot of the frame at offset `o`, which lies `k` bytes above the bottom. -/
private theorem slot_part {o : Word} (k n : Nat) (at_ : o = BitVec.ofNat 64 k - 67632#64)
    (fit : k + n ≤ 67808) : Part (sp + o, n) (sp - BitVec.ofNat 64 67632, 67808) := by
  have eq : sp + o = sp - BitVec.ofNat 64 67632 + BitVec.ofNat 64 k := by
    rw [at_, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm
      (BitVec.ofNat 64 k)]
  rw [eq]
  exact Part.at_ (s := (sp - BitVec.ofNat 64 67632, 67808)) _ n (by
    dsimp only
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fit)

/-- The written slots are in the frame. -/
theorem scanSlots_part : ∀ q ∈ spots sp scanSlots,
    Part q (sp - BitVec.ofNat 64 67632, 67808) := by
  intro q mem
  simp only [scanSlots, spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact slot_part 67536 96 (by decide) (by decide)
  · exact slot_part 67688 8 (by decide) (by decide)
  · exact slot_part 67684 4 (by decide) (by decide)

/-- The scan's own stores keep these facts. -/
theorem ScanEnv.keep {s t : State} (h : ScanEnv p fs guard sp obj data err w first last code s.mem)
    (fixed : ScanRoom p fs sp obj data err code.length) (path : CheckedTrace p s t)
    (same : Changes (spots sp scanSlots) s.mem t.mem) :
    ScanEnv p fs guard sp obj data err w first last code t.mem := by
  refine ⟨fun k => ⟨fun i lt => (path.frame (p.protectedCode _ ((h.linked k).2.2 i lt).2)).trans
      ((h.linked k).1 i lt), (h.linked k).2⟩, h.reader.trace path,
    ⟨fun i lt => (path.frame (p.protectedCode _ (h.test.2.2 i lt).2)).trans (h.test.1 i lt),
      h.test.2⟩, ?_, h.script.keep same (fun q mem => fixed.object.mono (scanSlots_part q mem))
      fun q mem => fixed.bytes.mono (scanSlots_part q mem), ?_⟩
  · exact (same.read (Clear.apart (r := (fs + 40#64, 8)) fun q mem =>
      fixed.away.mono (scanSlots_part q mem))).trans h.canary
  · refine h.cells.changes same (spots_apart ?_)
    simp only [scanSlots, scanCells, cellSlots, List.map_cons, List.map_nil]
    decide

end BtcLean.Impl.ISA.X86.CoreTapscript
