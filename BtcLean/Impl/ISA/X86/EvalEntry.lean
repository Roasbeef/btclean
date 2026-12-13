import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.Spend.Entry
import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.EvalImages

/-!
  # The x86-64 EvalScript frame

  The first six interpreter arguments arrive in registers. The error
  output is the seventh argument, immediately above the return address.
  The caller also provides a readable thread-local stack canary.

  Checked claims:
  * The six callee-saved registers and the canary are saved.
  * The interpreter loads the stack argument and spills its arguments
    inside the allocated frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {base fs sp err canary : Word}

private def entry := isa_region coreAMD64EvalScript 0 166

/-- The prefix covers the prologue and the four initialized guard tests. -/
def part := entry.val

/-- The executable prefix is a range of the loaded image. -/
theorem part_eq : part = region coreAMD64EvalScript 0 166 :=
  entry.property

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Mapped base part m) (safe : DisjointRead sp 1848 base part.size)
    (frame : Framed m heap sp 1848)
    (run : Mapped base part heap →
      Framed m heap sp 1848 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "normalizeSp " stack:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$stack:term, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd])

local macro "save " image:ident safe:ident stack:ident write:ident : tactic =>
  `(tactic|
    (normalizeSp $stack
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

/-- Six caller saves, the TLS canary and the interpreter argument spills. -/
def Saved (m : Memory) (sp err canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 1840#64) 8 = r 5 ∧ readLE m (sp + 1832#64) 8 = r 15 ∧
  readLE m (sp + 1824#64) 8 = r 14 ∧ readLE m (sp + 1816#64) 8 = r 13 ∧
  readLE m (sp + 1808#64) 8 = r 12 ∧ readLE m (sp + 1800#64) 8 = r 3 ∧
  readLE m (sp + 1784#64) 8 = canary ∧ readLE m (sp + 160#64) 8 = r 7 ∧
  (readLE m (sp + 104#64) 4).truncate 32 = (r 2).truncate 32 ∧
  readLE m (sp + 72#64) 8 = r 1 ∧
  (readLE m (sp + 172#64) 4).truncate 32 = (r 8).truncate 32 ∧
  readLE m (sp + 80#64) 8 = r 9 ∧ readLE m (sp + 152#64) 8 = err

set_option maxHeartbeats 2000000 in
-- Check all thirteen spill sites against the linked prologue.
/-- The interpreter creates the frame, saves the callee registers,
imports the seventh argument and reads the caller's TLS canary. -/
theorem start (mapped : Mapped base part m)
    (safe : DisjointRead sp 1848 base part.size) (write : UserSpan p.writable sp 1848)
    (stack : r 4 = sp + 1848)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (tls : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 1848 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 85 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧
      t.regs 12 = r 6 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1848 ∧
      Saved t.mem sp err canary r) := by
  have boundary : 85 < part.size := by decide +kernel
  have initial : Framed m m sp 1848 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 6 save mapped safe stack write
  rename_i after pushes
  normalizeSp stack
  refine ⟨arg, ?_⟩
  have argSafe : DisjointRead sp 1848 (sp + 1856#64) 8 := by
    have h : DisjointRead (sp + 0#64) 1848 (sp + 1856#64) 8 :=
      DisjointRead.atOffsets sp (by decide)
    simpa using h
  rw [pushes _ _ argSafe, slot]
  iterate 6 save mapped safe stack write
  rename_i current filled
  normalizeSp stack
  refine ⟨tls, ?_⟩
  erw [filled _ _ apart, value]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  refine ⟨(ex.2 85 boundary).1, _, .refl, rfl, ?_, rfl, rfl, rfl,
    Framed.write (by decide) filled, ?_⟩
  · dsimp only
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
  · dsimp only
    simp (disch := decide) only [Saved, DisjointRead.read_field, Scan.read_eight,
      readLE_store32, true_and]

end BtcLean.Impl.ISA.X86.Eval
